#!/usr/bin/env python3
"""Native Relay conformance. The reference evaluates closures, not indices."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import argparse
import random
import re
import resource
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tmetta"))
from check import bag
from check_adaptive import adaptive
from check_queens_partial import check_queens_partial
from check_reports import reports
from check_study_revision import revisions as study_revisions
from check_ambient import ambient
from check_trinity import trinity_readings
from check_layers import layers
from check_catalogue import occurrences
from check_sketches import sketches
from check_sessions import sessions
from check_reply_rank import ranks
from check_waves import waves
from check_consultation import consultation


def sexp(tree):
    return "(" + " ".join(map(sexp, tree)) + ")" if isinstance(tree, tuple) else str(tree)


def reference(term, env):
    if isinstance(term, int):
        return [term]
    if isinstance(term, str):
        return [env[term]]
    op, *args = term
    if op == "fn":
        name, body = args
        return [lambda x: reference(body, dict(env, **{name: x}))]
    if op == "amb":
        return [v for a in args for v in reference(a, env)]
    if op in ("+", "-", "*"):
        f = {"+": int.__add__, "-": int.__sub__, "*": int.__mul__}[op]
        return [f(a, b) for a, b in product(*(reference(t, env) for t in args))]
    return [v for f in reference(op, env) for a in reference(args[0], env) for v in f(a)]


def generated(seed, n):
    rng = random.Random(seed)

    def arithmetic(depth, names):
        if not depth:
            return rng.choice(list(names) + [rng.randrange(6)])
        if rng.randrange(3) == 0:
            x = rng.choice(("x", "y", "z"))
            f = ("fn", x, arithmetic(depth - 1, names + (x,)))
            return (f, arithmetic(depth - 1, names))
        return (rng.choice(("+", "-", "*", "amb")), arithmetic(depth - 1, names),
                arithmetic(depth - 1, names))

    for _ in range(n):
        yield (("fn", "f", ("f", ("f", arithmetic(2, ())))),
               ("fn", "x", arithmetic(3, ("x",))))


class Relay:
    def __init__(self, binary):
        self.binary = str(Path(binary).resolve())
        self.count = 0

    def execute(self, source, *args, timeout=20, cwd=None):
        return subprocess.run([self.binary, "--lang", "relay", *args, "-e", source],
                              text=True, capture_output=True, timeout=timeout, cwd=cwd)

    def preamble(self, source):
        """Retain declarations, equations, imports and bindings for additional questions."""
        # The checked MeTTa writer gives one complete form per line.
        written = self.execute(source, "--print-syntax", "metta")
        written.check_returncode()
        setup = ("!(import! ", "!(import-as! ", "!(bind! ")
        return "".join(line for line in written.stdout.splitlines(keepends=True)
                       if not line.startswith("!") or line.startswith(setup))

    def check(self, source, *expected, args=(), status=0):
        result = self.execute(source, *args)
        if result.returncode != status:
            raise AssertionError((source, status, result.returncode, result.stderr, result.stdout))
        actual = [bag(line) for line in result.stdout.splitlines() if line.strip()]
        want = [Counter([item] if isinstance(item, str) else map(str, item)) for item in expected]
        if actual != want:
            mismatch = next((i for i, (a, b) in enumerate(zip(actual, want)) if a != b),
                            min(len(actual), len(want)))
            raise AssertionError((source, mismatch, actual[mismatch:mismatch+1],
                                  want[mismatch:mismatch+1], result.stderr))
        self.count += len(want)


def functions(r):
    r.check("(= (double $x) (+ $x $x)) !(double 21) !(unknown 7) !(amb blue blue)",
            "42", "(unknown 7)", ["blue", "blue"])
    r.check("(= (twice $f $x) ($f ($f $x))) !(twice (fn x (* x 2)) 4)", "16")
    r.check("(= (make $n) (fn x (+ $n x))) !((make 3) 2) "
            "!(((fn x (fn y (+ x y))) 3) 2) !((fn f (f 7)) (fn x (+ 1 x)))",
            "5", "5", "8")
    r.check("!((amb (fn x (+ x 1)) (fn x (* x 2))) 3) !((if True + *) 2 3)",
            ["4", "6"], "5")
    r.check("!(App (App (fn x (fn y (Pair x y))) y) 4) !(Pi a (Sort 0) (Pi x a (Id a x x)))",
            "(Pair y 4)", "(Pi (Sort 0) (Pi (idx 0) (Id (idx 1) (idx 0) (idx 0))))")
    r.check("!(== (fn x (fn x x)) (fn y (fn z z))) "
            "!(== (fn x (fn y x)) (fn y (fn z z)))", "True", "False")
    # Notation built at run time is read before it is compared.
    built = "(cons-atom ABTBind (quote (Lam (Binders {}) {})))".format
    r.check(f"!(== {built('x', 'x')} {built('y', 'y')}) !(== {built('x', 'y')} {built('y', 'y')})",
            "True", "False")
    r.check("!(idx 0)", "(Error (idx 0) IllScopedTerm)")
    # A part that was read with its whole is known wherever it stands. An
    # index, or notation beside other notation that has no reading, is not.
    r.check("""
        (= (note $head $body)
           (cons-atom ABTBind (cons-atom $head (cons-atom (Binders x) (cons-atom $body ())))))
        (= (both $c) (cons-atom $c (cons-atom $c ())))
        !(let $c (quote (Lam (f (idx 0)))) (let ($h $t) (decons-atom (both $c)) (got $h $t)))
        !(let $c (quote (Lam (f (idx 0)))) (let ($h $t) (decons-atom (both $c)) (let $r (cons-atom $t $h) (got $r))))
        !(let $l (quote (Lam (f (idx 0)))) (let $t (cdr-atom $l) (got $t)))
        !(let $l (quote (Lam (f (idx 0)))) (case $l (((Lam $b) (inner $b)) ($x (outer $x)))))
        !(let $l (cons-atom (note Lam (p x a)) (cons-atom (note other b) ())) (let $h (car-atom $l) (read $h)))
        """, "(got (Lam (f (idx 0))) ((Lam (f (idx 0)))))", "(outer (Lam (f (idx 0))))", "(read (Lam (p (idx 0) a)))")
    # Joining lists works on their atoms as they are, open or not.
    r.check("""
        !(union-atom (a (b c)) (1 "s")) !(union-atom () (a)) !(union-atom (a) ())
        !(let $l (union-atom (a $z) (b $z)) (unify $z 5 $l no))
        !(let $x (unify $y 1 (union-atom (a $y) (b)) no) (got $x))
        !(union-atom (superpose ((a) (b))) (c))
        !(count (reify (union-atom (superpose ((a) (b))) (c))))
        !(union-atom a (b)) !(union-atom (a) b)
        """, '(a (b c) 1 "s")', "(a)", "(a)", "(a 5 b 5)", "(got (a 1 b))", ["(a c)", "(b c)"], "2",
            "(union-atom a (b))", "(union-atom (a) b)")
    r.check("!((fn x (Pair x x)) (quote (amb a b)))", "(Pair (amb a b) (amb a b))")
    for decl in ("", "(: op (-> Atom Atom)) "):
        r.check(decl + "(= (op $x) $x) !(op (+ 1 1)) !(op (quote (+ 1 1)))",
                "2", "(+ 1 1)")
    shared = ["(Pair heads heads)", "(Pair tails tails)"]
    independent = shared + ["(Pair heads tails)", "(Pair tails heads)"]
    r.check("(= (coin) (amb heads tails)) (= (dup $x) (Pair $x $x)) "
            "!(dup (coin)) !(delay $c (coin) (Pair (force $c) (force $c))) "
            "!(Pair (coin) (coin)) !(let $q (quote (coin)) (Pair (run $q) (run $q)))",
            shared, shared, independent, independent)
    r.check("!(let $q (quote (add-atom &self bad)) ((fn ignored $q) ())) "
            "!(count (reify (match &self bad yes)))",
            "(add-atom &self bad)", "0")
    r.check("!(((fn x (fn y x)) (quote (+ 1 1))) 3) "
            "!(let $v 22 ((fn x (let $v 3 $v)) 7))", "(+ 1 1)", "3")
    r.check("!(let $q (quote (add-atom &self bad)) (delay $s $q (force $s))) "
            "!(count (reify (match &self bad yes)))",
            "(add-atom &self bad)", "0")
    for mode in ("work:live", "search"):
        r.check(f"!(let $q (quote (add-atom &self bad)) (let $s ({mode} $q) (take $s 1))) "
                "!(count (reify (match &self bad yes)))",
                "(Page ((add-atom &self bad)) complete)", "0")
    r.check("!(let $q (quote (+ 1 1)) ((fn y (quote (Pair $q y))) 6)) "
            "!(let $q (quote (+ 1 1)) ((fn y (run $q)) 6))", "(Pair (+ 1 1) 6)", "2")
    terms = list(generated(713, 128))
    for start in range(0, len(terms), 16):
        block = terms[start:start + 16]
        r.check("\n".join("!" + sexp(t) for t in block), *(reference(t, {}) for t in block))


def work(r):
    r.check("!(let* (($h (search (amb a (amb b c)))) ($a (take $h 1)) ($b (take $h 2))) (Both $a $b))",
            "(Both (Page (a) more) (Page (b c) complete))")
    r.check("(= (loop) (loop)) !(let $s (search (amb (loop) finite)) (take $s 1 200))",
            "(Page (finite) more)")
    r.check("(= (loop) (loop)) !(let* (($s (search (amb (loop) finite))) ($_ (work:schedule $s dfs)) ($x (take $s 1 100)) ($_ (work:schedule $s fifo)) ($y (take $s 1 100))) (Both $x $y))",
            "(Both (Page () paused) (Page (finite) more))")
    r.check("(= (ints $n) (amb $n (ints (+ $n 1)))) !(let* (($h (search (ints 10))) ($x (take $h 4 200)) ($y (take $h 2 200))) (Both $x $y (work:view $h)))",
            "(Both (Page (10 11 12 13) more) (Page (14 15) more) (Frontier 6 1 0 fifo 68))")
    r.check("!(bind! &h (search (amb 1 (amb 2 3)))) !(take &h 1) !(take &h 3) !(take &h 1) !(work:cancel &h) !(take &h 1)",
            "()", "(Page (1) more)", "(Page (2 3) complete)", "(Page () complete)", "cancelled", "cancelled")
    r.check("!(let $h (search (amb 1 2)) (take (work:view $h) 1))",
            "(Error (take (Frontier 0 1 0 fifo 0) 1) ExpectedWorkOwner)")
    r.check("!(let $h (search (add-atom &self bad)) (take $h 1))",
            "(Page () (fault (Error (add-atom &self bad) ReadOnlyCollection)))")
    r.check("!(let $h (search (+ $x 2)) (take $h 1))",
            "(Page () waiting)")
    r.check("(= (tag) red) "
            "!(bind! &s (work:live (amb (tag) (tag)))) !(work:schedule &s dfs) !(take &s 1) "
            "!(remove-atom &self (= (tag) red)) !(add-atom &self (= (tag) blue)) !(take &s 1)",
            "()", "dfs", "(Page (red) more)", "()", "()", "(Page (blue) complete)")
    r.check("!(bind! &s (work:live (amb (add-atom &self one) (add-atom &self two)))) !(take &s 1) !(count (reify (match &self one yes))) !(take &s 2) !(count (reify (match &self two yes)))",
            "()", "(Page (()) more)", "1", "(Page (()) complete)", "1")
    r.check("!(bind! &s (search (amb a a))) !(work:view &s) !(take &s 1 0) !(take &s 1) !(take &s 1)",
            "()", "(Frontier 0 1 0 fifo 0)", "(Page () paused)", "(Page (a) more)", "(Page (a) complete)")
    r.check("!(bind! &s (search (amb 1 2))) !(take (NativeHandle relay-work 1) 1)",
            "()", "(Error (take (NativeHandle relay-work 1) 1) ExpectedWorkOwner)")
    r.check("!(let $s (search (quote (+ 1 2))) (take $s 1))",
            "(Page ((+ 1 2)) complete)")
    r.check("!(let $s (search (amb (fail) (fail))) (take $s 1 100))",
            "(Page () complete)")



def activation(r):
    """Distinguish a missing event, a missing grant, and a different owner."""
    root = Path(__file__).resolve().parents[2] / "examples/relay/observations"
    wait = "(Page () waiting)"
    done = "(Page () complete)"
    refused = "(Page (unauthorized) complete)"
    revoked = "(Page () (interrupted revoked))"
    args = ("--quiet",)
    handler = "(whenever (n. (clauses (take (print n)) (make (printed n)))))"
    r.check((root / "print_queue.metta").read_text(),
            wait, wait, "(Committed ((print 7)))", wait, "(Committed ((open)))",
            "(Page ((Committed (Observed (printed 7)))) complete)", wait,
            "(Committed ((print 9)))", "revoked", revoked,
            f"((gate) (printed 7) {handler} (print 9))",
            "(Page ((Committed (Observed (printed 7) (printed 9)))) complete)",
            revoked, "cancelled", f"((gate) (printed 7) (printed 9) {handler})", args=args)

    r.check((root / "reading_a_request.metta").read_text(),
            "0", "(East 40)", "(West 44)", "(Still (scale 4) (stamp))",
            "(Accepted (scale 4))", "0", "0", "1", args=args)

    # Only the theory changes after the miss. Two simultaneous notices
    # can also wake the same worker but must not cause two publications.
    watching = (root / "watching_a_request.metta").read_text()
    answer = "(Page ((Received (scale 4) (stamp))) complete)"
    stored = "(Used (scale 4) (stamp))"
    r.check(watching, wait, wait, "(Unspent (scale 4) (stamp))", "Work:Current",
            answer, done, "0", "0", stored, args=args)
    wake = watching.split("!(take &job 1 8000)")[0] + """
!(take &job 1 8000)
!(add-atom &events (quote (ping (scale 4) (stamp))))
!(add-atom &events (quote (ping (scale 4) later)))
!(remove-atom &desk (quote (= (scale $x) (* $x 11))))
!(add-atom &desk (= (scale $x) (* $x 10)))
!(take &job 1 (Dispatches tree 10))
!(bind! &moved (work:transfer &job))
!(take &moved 1 8000)
!(take &moved 1 8000)
!(get-atoms &events)
!(get-atoms &done)"""
    r.check(wake, wait, "(Page () paused)", answer, done, "(ping (scale 4) later)", stored,
            args=args)

    # A fork can spend its own copy. A second grant on the original
    # world cannot. A shared policy read and separate credits allow both orders.
    r.check((root / "shared_credit.metta").read_text(),
            "((Sent east))", "((Sent west))", "(Committed ((Sent east)))", "stale", "no-match",
            "((Policy) (Request west) (Sent east))", "unauthorized",
            "(Committed ((Sent west)))", "((Policy) (Request east) (Sent west))",
            "(Orders ((Policy) (Sent east) (Sent west)) ((Policy) (Sent west) (Sent east)))",
            "(SameBag True)", "(Committed ((Sent)))", "(Committed ((Lock)))",
            "(Committed ((Lock)))", "no-match", args=args)

    # Equal contents do not let an observer of A publish in B, even
    # when B is ready. Refuse before creating a proposal in B's history.
    ping = "(whenever (n. (clauses (take (ping n)) (make (pong n)))))"
    received = "(Page ((Committed (Observed (pong 7)))) complete)"
    r.check("""!(import! &self port)
!(bind! &a (world:recorded (quote ((go) (whenever (n. (clauses (take (ping n)) (make (pong n)))))))))
!(bind! &b (world:recorded (world:facts &a)))
!(bind! &fire (world:grant &b (quote (Transform ((step one)) (observe pong)))))
!(bind! &send (world:grant &b (quote (Rule (read (go)) (ping 7)))))
!(bind! &job (work:live (port:await &a &fire)))
!(bind! &mark (world:history &b))
!(take &job 1)
!(world:propose &a &send)
!(world:propose (Joint 2 &send) &send)
!(world:propose &a &fire)
!(== &mark (world:history &b))
!(commit &send (world:propose &b &send))
!(bind! &wrong (work:live (port:await &a &fire)))
!(take &wrong 1)
!(bind! &valid (work:live (port:await &b &fire)))
!(take &valid 1)
!(take &job 1)
!(world:facts &a)
!(world:facts &b)
""", refused, "unauthorized", "unauthorized", "unauthorized", "True",
            "(Committed ((ping 7)))", refused, received, done,
            f"((go) {ping})", f"((go) (pong 7) {ping})", args=args)

    # Revocation wakes only the guarded waiter. The unguarded source
    # still has the same epoch. The condition follows an owner transfer.
    r.check("""!(import! &self port)
!(bind! &hall (world:new (quote ((go)))))
!(bind! &fire (world:grant &hall (quote (Transform ((step one))))))
!(bind! &worker (work:live (port:await &hall &fire)))
!(bind! &base (work:source-epoch &hall))
!(bind! &stays (work:live (work:after-change &hall &base)))
!(take &worker 1)
!(take &stays 1)
!(bind! &next (work:transfer &worker))
!(world:revoke &hall &fire)
!(work:source-status &hall &base)
!(take &next 1)
!(take &stays 1)
!(work:cancel &stays)
!(take &next 1)
!(world:facts &hall)
""", wait, wait, "revoked", "Work:Current", "(Page (revoked) complete)", wait,
            "cancelled", done, "((go))", args=args)

    # A repeated variable imposes an equality. A standing receiver
    # and direct readers all have to leave the red/blue pair alone.
    r.check("""!(bind! &events (new-space))
!(add-atom &events (pair red blue))
!(add-atom &events (pair green green))
!(count (reify (match &events (pair $x $y) both)))
!(match &events (pair $x $x) (Same $x))
!(transform &events (read (pair $x $x)) (Equal $x))
!(bind! &p (world:new (quote ((whenever (x. (clauses (take (pair x x)) (make (same x))))) (pair red blue) (pair green green)))))
!(bind! &f (world:grant &p (quote (Transform ((step one)) (observe same)))))
!(let (Offers $t) (propose &f) (commit &f $t))
!(world:facts &p)
!(propose &f)
""", "2", "(Same green)", "(Equal green)", "(Committed (Observed (same green)))",
            "((pair red blue) (same green) (whenever (x. (clauses (take (pair x x)) (make (same x))))))",
            "no-match", args=args)

    # A premise can lose a transitive dependency while the facts in
    # the watched world stand still. An unrelated equation is harmless.
    r.check("""!(import! &self port)
(: scale (-> Nat Nat))
(= (scale $n) (+ $n $n))
(: twice (-> Nat Nat))
(= (twice $n) (scale $n))
!(bind! &hall (world:recorded (quote ((gate)))))
!(bind! &pass (world:grant &hall (quote (Requires (Has (Refl zero) (Id Nat (twice zero) zero)) (Rule (read (Active)) (Granted))))))
!(bind! &before (work:source-epoch &hall))
!(bind! &job (work:live (port:proposal &hall &pass)))
!(take &job 1)
!(add-atom &self (= (unrelated 4) 1))
!(take &job 1)
!(remove-atom &self (quote (= (scale $n) (+ $n $n))))
!(work:source-status &hall &before)
!(take &job 1)
!(take &job 1)
!(world:facts &hall)
""", wait, wait, "Work:Current", "(Page (changed-theory) complete)", done,
            "((gate))", args=args)

    # A finite pull enters the guest. The second pull cannot replay it.
    r.check("""!(import! &self port)
!(bind! &hall (world:new (quote ((go) (ping 7) (whenever (n. (clauses (take (ping n)) (make (pong n)))))))))
!(bind! &fire (world:grant &hall (quote (Transform ((step one)) (observe pong)))))
!(bind! &worker (work:live (port:await &hall &fire)))
!(bind! &base (work:source-epoch &hall))
!(take &worker 1 1000000)
!(take &worker 1 1000000)
!(work:source-status &hall &base)
!(take &worker 1 (Dispatches tree 512))
!(take &worker 1)
!(work:source-status &hall &base)
""", received, done, "Work:Changed", done, done, "Work:Changed", args=args)


def successor_visits(r):
    """Cross every cut of a guarded join, including the space between commit and delivery."""
    handler = "(whenever (x. (y. (clauses (take (L x) (R y)) (check (< (+ x y) 1)) (make (Pair x y))))))"
    initial = f"({handler} (L 0) (R 0) (L 1) (R 1))"
    final = f"((L 1) (Pair 0 0) (R 1) {handler})"
    edited = f"({handler} (R 0) (L 1) (R 1) (L 2))"
    start = f"""!(import! &self port)
!(bind! &a (world:recorded (quote {initial})))
!(bind! &g (world:grant &a (quote (Transform ((step one)) (observe Pair)))))
!(bind! &edit (world:grant &a (quote (Rule (take (L 0)) (L 2)))))
!(bind! &j (work:live (port:await &a &g)))
"""
    received = "(Page ((Committed (Observed (Pair 0 0)))) complete)"
    paused, done, waiting = "(Page () paused)", "(Page () complete)", "(Page () waiting)"
    flags = ("--quiet",)
    # First proposal at 68, commit at 79, receipt at 80. The history
    # includes Initial and two grants. No failed probe publishes an offer.
    for cut in range(81):
        sent, stored, delivered = cut >= 68, cut >= 79, cut == 80
        before = start + f"""!(take &j 1 {cut})
!(work:view &j)
!(size-atom (world:history &a))
!(bind! &k (work:transfer &j))
!(take &j 1 8000)
"""
        prefix = [received if delivered else paused,
                  f"(Frontier {int(delivered)} {int(not delivered)} 0 fifo {cut})",
                  str(4 + sent + stored), "moved"]
        rest = "!(take &k 1 8000) !(take &k 1 8000) !(world:facts &a)"
        next_page = done if delivered else received
        r.check(before + rest + " !(work:view &k) !(size-atom (world:history &a))",
                *prefix, next_page, done, final, "(Frontier 1 0 0 fifo 80)", "6", args=flags)
        r.check(before + "!(world:revoke &a &g) " + rest, *prefix, "revoked",
                next_page if stored else "(Page (revoked) complete)", done,
                final if stored else initial, args=flags)
        # An edit before offering forces a fresh miss. After offering,
        # the ticket is stale. After commit the old input is gone.
        r.check(before +
                "!(case (propose &edit) ((no-match gone) ($p (commit &edit $p)))) " + rest,
                *prefix, "gone" if stored else "(Committed ((L 2)))",
                next_page if stored else "(Page (stale) complete)" if sent else waiting,
                done if sent else waiting, final if stored else edited, args=flags)
    r.check(start + "!(take &j 1 42) !(work:cancel &j) !(take &j 1) !(world:facts &a)",
            paused, "cancelled", "cancelled", initial, args=flags)
    r.check(start + "!(take &j 1 0) " + "!(take &j 1 1) " * 80 + "!(world:facts &a)",
            *([paused] * 80), received, final, args=flags)

    # A direct step has the same ordered successors in one or many visits.
    # Equal inputs have distinct occurrences but yield one successor bag.
    state = "((await (x. (clauses (take (L x)) (make (P x))))) (L 2) (L 1) (L 2))"
    for budget in ("", " (budget 1)", " (budget 0)"):
        call = f'(transform:step (quote ((step one){budget})) "" (quote {state}))'
        r.check(f"""!(bind! &j (search {call}))
!(take &j 1 2)
!(let (Page ($x) complete) (take &j 1 500) (== $x {call}))""",
                paused, "True", args=flags)
    r.check(f"""!(bind! &j (search (transform:step (quote ((step one))) "" (quote {state}))))
!(let (Page (($_ $a $b $end)) complete) (take &j 1 500) (Both $a $b $end))""",
            "(Both (successor (L 2) (L 2) (P 1)) (successor (L 1) (L 2) (P 2)) "
            "(stepped (successors 2) (finished true)))", args=flags)
    # Revocation of the proof basis while the receiver is inside
    # its second posting must stop the scan before an offer is issued.
    r.check(f"""!(import! &self port)
(: scale (-> Nat Nat))
(= (scale $n) (+ $n $n))
(: twice (-> Nat Nat))
(= (twice $n) (scale $n))
!(bind! &a (world:recorded (quote {initial})))
!(bind! &g (world:grant &a (quote (Requires (Has (Refl zero) (Id Nat (twice zero) zero))
    (Transform ((step one)) (observe Pair))))))
!(bind! &j (work:live (port:await &a &g)))
!(take &j 1 43)
!(remove-atom &self (quote (= (scale $n) (+ $n $n))))
!(take &j 1 8000)
!(size-atom (world:history &a))
!(world:facts &a)""", paused, "(Page (changed-theory) complete)", "4", initial, args=flags)

    # The request is already evaluated. Changing to an unrestricted
    # pull must neither start a second scan nor run its operands again.
    r.check(f"""!(bind! &s (new-space))
(= (facts-once) (let $_ (add-atom &s seen) (quote {state})))
!(bind! &j (work:live (transform:step (quote ((step one))) "" (facts-once))))
!(take &j 1 24)
!(let (Page (($_ $a $b $end)) complete) (take &j 1) $end)
!(count (reify (get-atoms &s)))""", paused, "(stepped (successors 2) (finished true))", "1",
            args=flags)
    r.check(start + """!(bind! &rival (work:live (port:await &a &g)))
!(take &j 1 43)
!(take &rival 1 500)
!(take &j 1 500)
!(work:cancel &j)
!(world:facts &a)""", paused, received, waiting, "cancelled", final, args=flags)
    print("PASS: 81 Transform cuts with transfer, revocation and edit, one-unit visits and ordered offers")


def model_pages(r):
    root = Path(__file__).resolve().parents[2]
    obs = root / "examples/relay/observations"
    flags = ("--quiet",)
    r.check((obs / "model_pages.metta").read_text(),
            "((gate Accepted) (both-tests Accepted) (join-pages Accepted) (screen Accepted) "
            "(gate-join Accepted) (screen-join Accepted) (screen-gate Accepted) "
            "(refine-page Accepted) (resume-refined Accepted))", "Checked",
            "(Resumed (row 2 (row 2 (row 4 done-page))) (SameOrder True))",
            "(Withdraw (row 2 (row 2 done-page)) (row 2 (row 3 (row 2 done-page))))",
            args=flags)

    def at(e, w):
        paths = ([f"(via-east {w})"] if e else []) + ([f"(via-west {e})"] if w else [])
        return f"(At {e} {w} {e or w} ({' '.join(paths) if paths else 'off'}))"

    def models(name, test):
        evidence = [at(e, w) for w, e in product([True, False], repeat=2) if test(e, w)]
        return f"({name} (Models ({' '.join(evidence)}) (SameBagAsFresh True)))"

    source = (obs / "resuming_models.metta").read_text().replace(
        '"model_pages.metta"', f'"{obs / "model_pages.metta"}"')
    r.check(source, "dfs", "(Page () paused)", f"(First ({at(True, True)}))",
            "(Rejected not-convertible (type:equal (Wiring True True True) (via-east True) (via-west True)))",
            models("East", lambda e, w: e), models("West", lambda e, w: w),
            "(Rejected type-mismatch (type:check (via-east True) (Wiring False True True)))",
            models("NoEast", lambda e, w: not e),
            "(Pending budget)", "(Absent (Sizes 1 1) 8)", "(Rejected stale)",
            "(Absent (Sizes 1 1) 8)", models("Withdrawn", lambda e, w: True),
            "(Rejected stale)", "(Rejected coverage)", f"(Counterexample {at(False, False)} (Found 1 4))",
            args=flags)
    # Check every valuation, including the four that fail the wiring law.
    prefix = source.split("!(bind! &base")[0]
    requests, expected = [], []
    for rank in range(8):
        e, w, l = (bool(rank & bit) for bit in (1, 2, 4))
        requests.append(f"!(let $t (fm:table &sig 1 {rank}) "
                        "(Result (car-atom (fm:check &sig &laws $t)) (explain $t)))")
        expected.append(f"(Result Satisfies {at(e,w)})" if l == (e or w)
                        else f"(Result Falsified (At {e} {w} {l} ()))")
    r.check(prefix + "\n".join(requests), *expected, args=flags)

    book = (obs / "phone_book.metta").read_text()
    r.check(book, "(Empty NotFound nil)",
            '(Two (entry alice "555-0101" (entry bob "555-0102" nil)) '
            '(Found "555-0101") (Found "555-0102") NotFound)',
            '(ReplacedFirst (entry alice "555-0199" (entry bob "555-0102" nil)) '
            '(Found "555-0199") (Found "555-0102") (BobUnchanged True))',
            "(MissingReplace True NotFound)", args=flags)

    directory = (obs / "directory_laws.metta").read_text()
    declared = "((choose Accepted) (next Accepted) (lookup Accepted) (change Accepted) (amend Accepted))"
    r.check(directory, declared, "Checked", "Checked",
            "(Updated (line bob 2 (line alice 3 (line alice 0 none))) (found 3))",
            "(Other (found 2) (found 2))", "(Missing absent)", "Checked", "Rejected",
            "(Overlap (found 1) (found 3))", args=flags)
    # Changing a missed entry need not affect the selected lookup.
    # It violates the independent law about disjoint selectors.
    changed = directory.replace("(line $k $v $after)", "(line $k $new $after)")
    r.check(changed.split("; A concrete inhabitant")[0], declared,
            "InvalidSignature", "InvalidSignature",
            "(Updated (line bob 3 (line alice 3 (line alice 0 none))) (found 3))",
            "(Other (found 2) (found 3))", "(Missing absent)", args=flags)

    # Work counts may vary with planning. Check both residual branches
    # directly, including the second binder in the south reply.
    result = r.execute((obs / "channel_workers.metta").read_text(), *flags, "--relay-text",
                       "channels", str(root / "examples/oslf/channels.tcalc"))
    lines = result.stdout.splitlines()
    if result.returncode or result.stderr or len(lines) != 4:
        raise AssertionError(result)
    for name, line in zip(["Reference", "OneWorker", "ThreeWorkers"], lines):
        if not (line.startswith(f"[({name} (Exploration ") and "(Finished true)" in line and
                "(Cycle false)" in line and (name == "Reference" or "(Same True)" in line)):
            raise AssertionError(line)
    outcomes = [f"(outcome (allowed) (reply east (delivered a)) (reply north (deliver {taken})) "
                f"(reply south (inner. (pair c inner))) (reply west (deliver d)) (send north {left}))"
                for taken, left in [("another", "b"), ("b", "another")]]
    if lines[-1] != "[(" + " ".join(outcomes) + ")]":
        raise AssertionError(lines[-1])
    r.count += 4
    print("PASS: model refinement proof, all eight valuations, withdrawal, phone book and channel workers")


def worlds(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "communication.metta").read_text(),
            "()", "()", "()", "((Value 42))", "(Committed ((Value 42)))", "((Value 42))")
    grants = (root / "permission.metta").read_text()
    before = "((Request sample) (Offer blue 4) (Offer green 2))"
    blue = "(Committed ((Seen sample blue 4)))"
    r.check(grants, "()", "()", "()", "()", "((Seen sample blue 4))", before,
            "revoked", "revoked", "unauthorized", "()", "(Committed ((Seen sample green 2)))",
            "spent", "((Offer blue 4) (Offer green 2) (Seen sample green 2))", "no-match")
    start = grants.split("!(preview")[0]
    r.check(start + """
        !(bind! &competing (propose &green))
        !(commit &blue &plan)
        !(commit &green &competing)
        !(preview &competing)
        !(world:facts &hall)""",
            "()", "()", "()", "()", "()", blue, "stale", "((Seen sample green 2))",
            "((Offer blue 4) (Offer green 2) (Seen sample blue 4))")
    r.check(start + """
        !(bind! &copy (world:fork &hall))
        !(world:revoke &copy &blue)
        !(commit &blue (preview &plan))
        !(commit &blue &plan)
        !(world:facts &copy)""",
            "()", "()", "()", "()", "()", "unauthorized", "unauthorized", blue, before)
    r.check(start + """
        !(bind! &again (world:grant &hall (quote
             (Rule (, (take (Request $r)) (read (Offer blue $n))) (Seen $r blue $n)))))
        !(world:revoke &hall &blue)
        !(commit &again &plan)
        !(commit &again (propose &again))""",
            "()", "()", "()", "()", "()", "revoked", "unauthorized", blue)
    r.check("""
        !(bind! &cell (world:new (quote ((Waiting now)))))
        !(bind! &read (world:grant &cell
             (quote (Rule (, (take (Waiting $t)) (absent (Block $t))) (OK $t)))))
        !(bind! &add (world:grant &cell (quote (Rule () (Block now)))))
        !(bind! &proposal (propose &read))
        !(preview &proposal)
        !(commit &add (propose &add))
        !(commit &read &proposal)
        !(propose &read)
        !(world:facts &cell)""",
            "()", "()", "()", "()", "((OK now))", "(Committed ((Block now)))",
            "stale", "no-match", "((Waiting now) (Block now))")
    refused = r.execute(start + """
        !(bind! &leak (world:grant &hall (quote (Rule (take &self secret) leaked))))
        !(propose &leak)""")
    if refused.returncode or "ForeignSpace" not in refused.stdout:
        raise AssertionError(refused)
    r.count += 1


def replay(r):
    source = (Path(__file__).resolve().parents[2] / "examples/relay/replay.metta").read_text()
    digest = "2648c6448242a85d71146e5bf2edad9d456f84b28137d776b73cd34b8ffa5202"
    r.check(source, *(f'(Replay {v} DTT "prime.dtt.calibration" "1" "{digest}" 1)'
                      for v in ("accepted", "rejected", "malformed")),
            '(Replay unsupported other "" "" "" 0)', "0")


def observed_functions(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    keyed_answers(r, root)
    source = (root / "observed_functions.metta").read_text()
    expected = [
        "(Rejected not-convertible (type:equal (Code (Pi Nat Nat)) (quote (Ref copy)) (quote (Ref plain))))",
        "(Rejected not-convertible (type:equal (Pi Nat Nat) (Ref copy) (Ref plain)))",
        "Checked",
        "(Reading True True (Checked (Sigma Nat Nat)) (Pair (succ zero) zero) True True)",
        "(Invalid Rejected (Fault type-mismatch))",
        "(Evidence False Rejected Equal Checked Replayed ChangedQuestion)",
        "(Readouts Checked Rejected Replayed ChangedQuestion ChangedAnswer NotAnAgreement)",
        "(Equal Nat)",
        "(Rejected not-convertible (type:equal Nat (Snd (Ref early zero)) (Snd (Ref late zero)) (Levels 0 0 0)))",
        "Rejected",
        "(Edited ChangedSignature Rejected (Answers ((Pair zero (succ zero)))) "
        "(Answers ((Pair (succ zero) (succ zero)))))",
    ]
    r.check(source, *expected, args=("--quiet",))
    # Neither a renamed binder nor the label of the local equation
    # changes the scoped program.
    renamed = source.replace("(fn n (Pair (Ref copy n) zero))", "(fn q (Pair (Ref copy q) zero))")
    r.check(renamed, *expected, args=("--quiet",))
    declarations = source.split("!(type:equal (Code", 1)[0]
    r.check(declarations + """
       !(let $test (quote (Observe Nat (fn i Nat (Sigma el Nat Nat)) (fn i Nat Nat)
                              (fn n (fn ignored n))))
           (let* (($id (quote (fn n (Refl n))))
                  ($wrong (quote (fn n (Pair n Nat))))
                  ($good (math:agreement &m $test &left &right $id &bounds))
                  ($bad (math:agreement &m $test &left $wrong $id &bounds)))
             (Ignored (verdict $good) (verdict $bad)
                (math:replay-agreement &m $test &left $wrong $good))))
       !(math:agreement &m (quote (Read Nat)) &left &right &proof &bounds)
       !(math:agreement &m &score &left &right $unknown &bounds)
       !(let $ok (math:agreement &m &score &left &right &proof &bounds)
           (math:replay-agreement &m &score $unknown &right $ok))
       !(verdict (math:agreement &m &score &left &right (quote (fn n (Refl n))) &bounds))
       !(let* (($a (body-of direct)) ($b (body-of through))
               ($family (quote (fn n Nat (Id Nat n (succ n)))))
               ($test (quote (Observe Nat $family $family (fn n (fn p p))))))
          (verdict (math:agreement &m $test $a $b (quote (fn n (Refl (Refl n)))) &bounds)))
    """, "(Ignored Checked Rejected ChangedQuestion)", "(Outside observation)",
       "OpenQuery", "OpenQuery", "Rejected", "Rejected", args=("--quiet",))

    # These are operational controls, independent of the universal
    # proof. Compare the readout for each field with ordinary naturals.
    program = [declarations]
    answers = []
    for n in (0, 1, 2, 3, 5, 8, 13, 21, 33):
        x = "(succ " * n + "zero" + ")" * n
        for name, tag in (("early", "zero"), ("late", "(succ zero)")):
            program.append(f"""!(let* (($body (body-of {name}))
                       ($term (quote (App $body {x})))
                       ((Judged $key $query (Normal $T $value)) (math:review &m (quote (type:normal $term)))))
                 (ObserveValue (run $term) (== $value (run $term)) (== $value (Ref {name} {x}))))""")
            answers.append(f"(ObserveValue (Pair {x} {tag}) True True)")
    r.check("\n".join(program), *answers, args=("--quiet",))


def keyed_answers(r, root):
    def run(file, expected, *args):
        cmd = [r.binary, "--quiet", "--lang", "relay", *args, str(file)]
        got = subprocess.run(cmd, text=True, capture_output=True, timeout=30, check=True)
        if got.stdout.splitlines() != [f"[{x}]" for x in expected] or got.stderr:
            raise AssertionError((file.name, got.stdout, got.stderr))
        r.count += len(expected)

    def report(mode, tags, values):
        rows = " ".join(f"(Result {tag} {value} Checked)" for tag, value in zip(tags, values, strict=True))
        return f"(Report {mode} ({rows}))"

    direct = ["Computed"] * 5
    widths = [4, 4, 0, 4, 0]
    lists = ["(1 2)", "(2 1)", "()", "(1 2)", "()"]
    run(root / "observations/keyed_answers.indent.metta", [
        report("(Direct NoProof)", direct, widths),
        report("Shared", ["Computed", "Reused", "Computed", "Reused", "Reused"], widths),
        report("(Direct ChangedQuestion)", direct, lists),
        report("Shared", ["Computed"] * 3 + ["Reused"] * 2, lists),
    ], "--syntax", "indent")
    cold = "(Computed Computed Computed Computed)"
    run(Path(__file__).with_name("keyed_answers.metta"), [
        "((plus Accepted) (join Accepted) (len Accepted) (twice Accepted) (width Accepted) (put-back Accepted))",
        "(succ (succ (succ (succ zero))))", "Checked", "Checked",
        "(Route Shared ())", "(Route Shared (Computed Invalid Computed Reused))",
        "(CheckedRows (Pending 1) (Refused 2) (Refused 3))", "OpenQuery",
        f"(Route (Direct ChangedQuestion) {cold})",
        f"(Controls (Route (Direct ChangedAnswer) {cold}) (Route (Direct ChangedSignature) {cold}))",
        "Rejected", "(Claims Checked Rejected)",
        "(Edited (Direct ChangedSignature) ((Computed zero) (Computed zero) (Computed zero) (Computed zero)))",
        "(Route Shared (Computed Reused Computed Reused))",
        "(Fresh (Route Shared (Computed Reused Computed Reused)) "
        "(Route Shared (Computed Reused Computed Reused)))",
        "Replayed", "Replayed", "(Refused batch)", "Replayed",
        "(Mutations (Refused batch) (Refused 0) (Refused 0) (Refused 0) "
        "(Refused 1) (Refused 1) (Refused 1) (Refused 1))",
        "Replayed", "Replayed", "(Withheld Residual)", "(Withheld Rejected)",
        "(succ zero)", "Replayed", "Replayed", "(Withheld Residual)", "0",
    ])
    hit = "(Computed Reused Computed Reused)"
    run(Path(__file__).with_name("priced_answers.metta"), [
        "(Inspect 40 22 4)", "(Skip 40 40)", "Unpriced", "Unpriced",
        "(Defer 0 4 (Prices 4 1 10 1 1))", "(Defer 40 49 (Prices 5 0 10 1 12))",
        "(Defer 40 40 (Prices 0 1 10 1 1))", "(Inspect 20 14 2)",
        "(Defer 40000000000000000000 60000000000000000000 (Prices 20000000000000000000 0 10000000000000000000 0 0))",
        "Unpriced",
        "(Seen (Skip 0 4) (Direct Price) () Replayed)",
        "(Seen (Skip 10 16) (Direct Price) (Computed) Replayed)",
        f"(Seen (Skip 40 40) (Direct Price) {cold} Replayed)",
        f"(Seen (Skip 40 44) (Direct Price) {cold} Replayed)",
        f"(Seen (Inspected 2 4 40 40) (Direct Price) {cold} Replayed)",
        f"(Seen (Inspected 2 4 40 38) Shared {hit} Replayed)",
        f"(Seen (Inspected 2 4 40 28) Shared {hit} Replayed)",
        "(Seen (Inspected 3 4 40 38) Shared (Computed Computed Computed Reused) Replayed)",
        "(Seen (Inspected 2 2 20 26) (Direct Price) (Computed Computed) Replayed)",
        "(Seen (UnknownKey 3) (Direct Price) (Computed Unresolved Computed) (Pending 1))",
        f"(Seen NoLaw (Direct Price) {cold} Replayed)",
        f"(Seen (Inspected 2 4 40 28) (Direct ChangedQuestion) {cold} Replayed)",
        f"(Claims (Seen (Inspected 2 4 40 28) (Direct ChangedAnswer) {cold} Replayed) "
        f"(Seen (Inspected 2 4 40 28) (Direct ChangedSignature) {cold} Replayed))",
        "(Refused 1)",
        f"(Seen (Inspected 2 0 40000000000000000000 20000000000000000000) Shared {hit} Replayed)",
        *[f"(Seen Unpriced (Direct Price) {cold} Replayed)"] * 3,
        "OpenQuery", "OpenQuery",
        "(Tried True (Direct Price) Replayed)", "(Tried True (Direct Price) Replayed)",
        "(Tried Rejected (Direct NoProof) Replayed)", "(Tried Residual (Direct NoProof) Replayed)",
        "(Tried Checked Shared Replayed)",
        f"(Seen (Inspected 2 4 40 28) Shared {hit} Replayed)",
        "(Outside bounds)", "(Outside bounds)",
    ])
    # Compare against all possible class counts, including the empty
    # batch. Keep a single price across the whole sequence of requests.
    cases, expected = ["!(import-as! &self mathematics math)"], []
    for setup, key, body, keep, hit in ((28, 1, 8, 2, 1), (12, 0, 3, 0, 7),
                                       (0, 0, 5, 0, 0), (71, 2, 6, 1, 2)):
        sizes = (0, 1, 3, 2, 0, 4, 8, 4, 11, 12, 5, 1)
        fees = f"{key} {body} {keep} {hit}"
        initial = f"(Defer 0 0 (Prices {setup} {fees}))"
        total, answer = 0, initial
        for i, size in enumerate(sizes, 1):
            classes = range(1, size + 1) if size else [0]
            floor = size * key + min(d * (body + keep) + (size - d) * hit for d in classes)
            direct = size * body
            best = setup - total + floor
            total += max(0, direct - floor)
            if total > setup:
                answer = f"(Inspect {direct} {best} {size * key})"
            else:
                answer = f"(Defer {direct} {best} (Prices {setup - total} {fees}))"
            ns = " ".join(map(str, sizes[:i]))
            cases.append(f"!(foldl-atom ({ns}) {initial} $s $n "
                         "(case $s (((Defer $d $b $p) (math:break-even $n $p)) ($_ $s))))")
            expected.append(answer)
            if total > setup:
                break
    r.check("\n".join(cases), *expected, args=("--quiet",))


def elimination_levels(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "elimination_levels.metta").read_text(),
            "(Requires (Levels 1 2 1) (Has (Ref Copy) (Sort 0)))",
            "(Residual (Requires (Levels 1 2 1)) (type:check (Ref Copy) (Sort 0) (Levels 1 1 1)))",
            "(Equal (Sort 0))",
            "(Rejected not-convertible (type:equal (Sort 0) (Ref Hidden) Nat (Levels 1 2 1)))",
            "(Residual identity-inclusion (type:levels (Ref Implicit (Refl Nat)) (Id (Sort 1) Nat Nat)))",
            "(Requires (Levels 0 1 2) (Has (App (Ref Transport) (Refl Nat)) (Id (Sort 1) Nat Nat)))",
            "(Equal (Id (Sort 1) Nat Nat))", "(Review Written SourceRefused)", "(Pending search)",
            "(Sides Written Residual (Pending replay) (Rejected article) Written (Rejected article))",
            "Rejected", "Residual",
            "(Requires (Levels 1 0 0) (Has (Ref first-branch) Tree))", "(Equal Nat)",
            "(Rejected not-convertible (type:equal Nat (Ref path-size (Ref first-branch)) "
            "(succ (succ zero)) (Levels 1 0 0)))",
            "(Rejected type-mismatch (type:check (Ref first-branch) (Ref shape off) (Levels 1 0 0)))",
            "(Rejected endpoints (type:check (Refl leaf) (Id Tree leaf (fork leaf leaf)) (Levels 1 0 0)))",
            "(Checked (Pi Tree (Id Tree (idx 0) (idx 0))))",
            "(Requires (Levels 1 0 0) (Has blank Journal))",
            "(Residual (Requires (Levels 1 0 0)) (type:check blank Journal (Levels 0 2 2)))",
            "(Requires (Levels 1 0 0) (Has (Ref latest) (Pi Journal Bit)))",
            "(Equal Bit)",
            "(Rejected not-convertible (type:equal Bit (Ref latest (record (stamp on leaf) blank)) off (Levels 1 0 0)))",
            "(Rejected type-mismatch (type:check (record (stamp on zero) blank) Journal (Levels 1 0 0)))",
            args=("--quiet",))

    # A type in exactly the requested universe, with a value at that type.
    def sample(i):
        return ("Nat", "zero") if i == 0 else (f"(Sort {i - 1})", "Nat")

    # The body discards the result of an opaque computation. The computation
    # still has to exist. An unrelated higher declaration is never referenced.
    for i, j, k in product(range(3), repeat=3):
        a, x = sample(i)
        b, y = sample(j)
        d, z = sample(k)
        block = f"""
          (: high (Definition (Sort 6)
             (J (Sort 7) Nat (fn u (fn p (Sort 6))) Nat Nat (Refl Nat))))
          (: first (Opaque {a} (IndG Nat (Params) (fn n {a})
              (Cases (Case succ (fn m (fn t t))) (Case zero {x})) (Indices) zero)))
          (: second (Definition {d}
            (J {b} {y} (fn u (fn p {d}))
               (App (fn ignored {a} {z}) (Ref first)) {y} (Refl {y}))))
          !(type:levels (Ref second) {d})
        """
        need = f"(Levels {i} {j} {k})"
        expected = [f"(Requires {need} (Has (Ref second) {d}))"]
        for u, v, w in product(range(3), repeat=3):
            fits = i <= u and j <= v and k <= w
            offer = f"(Levels {u} {v} {w})"
            for cmd, reply in [(f"type:check (Ref second) {d}", "Checked"),
                               (f"type:equal {d} {z} (Ref second)", "Equal")]:
                call = f"({cmd} {offer})"
                block += f"!{call}\n"
                expected.append(f"({reply} {d})" if fits else f"(Residual (Requires {need}) {call})")
        r.check(block, *expected)

    r.check("""
      (: Ignore (Opaque Nat (App (fn b Bool zero) True)))
      (: Side (Inductive 0 (Sort 0) (Constructors (left Side) (right (Pi n Nat Side)))))
      !(type:levels (Ref Ignore) Nat)
      !(type:equal Bool True False (Levels 0 0 0))
      !(type:check left Side (Levels 9 9 9))
      !(type:levels (Unquote (quote zero)) Nat)
      !(type:levels (fn x x) (Pi T (Sort 9) (Sort 10)))
      !(type:check (Refl 2) (Id Nat 2 3) (Levels 0 0 0))
      !(type:check zero Nat (Levels 0 -1 0))
      !(type:check zero Nat (Levels 0 0))
      !(type:equal Nat (+ 18446744073709551616 7) 7 (Levels 0 0 0))
      !(type:equal Nat (+ 2 1) 3 (Levels 0 0 0))
      !(let (Residual (Equations $eq (Has $k Nat) (Has $k Nat)) $q)
           (type:check (Refl 6) (Id Nat 6 (+ $n $n)) (Levels 2 3 4))
         (let $_ (unify $k 3)
           (Retry (index-atom $eq 4) (index-atom $q 3) (run $eq) (run $q))))
    """, "(Residual ground-type (type:levels (Ref Ignore) Nat))",
            "(Residual ground-type (type:equal Bool True False (Levels 0 0 0)))",
            "(Checked Side)",
            "(Residual staging (type:levels (Unquote (quote zero)) Nat))",
            "(Requires (Levels 0 0 0) (Has (Lam (idx 0)) (Pi (Sort 9) (Sort 10))))",
            "(Rejected endpoints (type:check (Refl 2) (Id Nat 2 3) (Levels 0 0 0)))",
            "(Residual levels (type:check zero Nat (Levels 0 -1 0)))",
            "(Residual levels (type:check zero Nat (Levels 0 0)))",
            "(Rejected not-convertible (type:equal Nat (+ 18446744073709551616 7) 7 (Levels 0 0 0)))",
            "(Equal Nat)",
            "(Retry (Levels 2 3 4) (Levels 2 3 4) (Equal Nat) (Checked (Id Nat "
            + " ".join(["(succ " * 6 + "zero" + ")" * 6] * 2) + ")))")

    # Check an actual motive variable, and check its method in the
    # context of both the variable and the predecessor.
    motive = "(Pi n Nat (Sort 4))"
    proof = (f"(Pi P {motive} (Pi z (App P zero) "
             "(Pi s (Pi n Nat (Pi r (App P n) (App P (succ n)))) (App P zero))))")
    term = ("(fn P (fn z (fn s (IndG Nat (Params) P (Cases (Case zero z) (Case succ s)) "
            "(Indices) zero))))")
    r.check(f"!(let (Requires $levels $has) (type:levels {term} {proof}) $levels) "
            f"!(car-atom (type:check {term} {proof} (Levels 3 6 6))) "
            f"!(car-atom (type:check {term.replace('succ s', 'succ z')} {proof} (Levels 4 6 6)))",
            "(Levels 4 0 0)", "Residual", "Rejected")

    # Try every recursive result position. The induction hypotheses
    # follow all fields in declared order, including repeated subtrees.
    for width in (1, 2, 3, 5, 8):
        def bind(head, prefix, body, domain=""):
            for pos in reversed(range(width)):
                body = f"({head} {prefix}{pos} {domain}{body})"
            return body

        family = f"(: T (Inductive 0 (Sort 0) (Constructors (tip T) (node {bind('Pi', 'x', 'T', 'T ')}))))"
        empty = "(node " + " ".join(["tip"] * width) + ")"
        for chosen in range(width):
            def elimination(subject, result):
                method = bind("fn", "a", bind("fn", "h", result))
                return (f"(IndG T (Params) (fn _ Nat) (Cases (Case node {method}) "
                        f"(Case tip zero)) (Indices) {subject})")

            cases, answers = [family], []
            for tall in range(width):
                node = "(node " + " ".join(empty if j == tall else "tip" for j in range(width)) + ")"
                term = elimination(node, f"(succ h{chosen})")
                for expected in [1, 2]:
                    right = (expected == 2) == (chosen == tall)
                    cases.append(f"!(car-atom (type:equal Nat {term} {expected} (Levels 0 0 0)))")
                    answers.append("Equal" if right else "Rejected")
            bad = elimination("tip", f"a{chosen}")
            cases.append(f"!(car-atom (type:check {bad} Nat (Levels 0 0 0)))")
            answers.append("Rejected")
            r.check("\n".join(cases), *answers)

    r.check("""
      (: Void (Inductive 0 (Sort 0) (Constructors)))
      (: B (Inductive 0 (Sort 0) (Constructors (one B) (two B))))
      (: Deep (Inductive 0 (Sort 0) (Constructors (node (Pi kids (Pi n Nat Deep) Deep)))))
      !(type:levels (fn v (IndG Void (Params) (fn x Nat) (Cases) (Indices) v)) (Pi v Void Nat))
      !(type:levels (fn v v) (Pi v Deep Deep))
      !(type:levels (IndG B (Params) (fn x Nat) (Cases (Case one zero) (Case one zero)) (Indices) one) Nat)
      !(let (Requires $levels $has)
           (type:levels (fn x (IndG B (Params) (fn y (Sort 3))
             (Cases (Case one B) (Case two Nat)) (Indices) x)) (Pi x B (Sort 3))) $levels)
    """, "(Requires (Levels 0 0 0) (Has (Lam (IndG Void (Params) (Lam Nat) (Cases) (Indices) (idx 0))) "
            "(Pi Void Nat)))",
            "(Residual inductive-family (type:levels (Lam (idx 0)) (Pi Deep Deep)))",
            "(Rejected coverage (type:levels (IndG B (Params) (Lam Nat) (Cases (Case one zero) "
            "(Case one zero)) (Indices) one) Nat))", "(Levels 4 0 0)")


def written_equations(r):
    source = """!(import! &self judgment)
        !(import-as! &self mathematics math)
        !(bind! &m (math:freeze))
        (= (read-twice $q)
           (case (judgment:written &m $q (Levels 100000 2 2 2))
             (((Written $key $goal $sides $proof)
               (case (judgment:replay-written &m $q $proof 100000)
                 (((Written $sig $again $written $p)
                    (Reviewed (== $q $goal) (== $again $q) (== $key $sig)
                              (== $written $sides) (== $p $proof)))
                  ($bad $bad))))
              ($bad $bad))))
    """
    cases = [
        "(Agrees Nat (App (fn x Nat x) 2) 2)",
        "(Agrees Nat (Fst (Pair zero (Refl zero))) zero)",
        "(Agrees (Id Nat 2 2) (Refl 2) (Refl (+ 1 1)))",
        "(Agrees (Pi n Nat Nat) (fn n (succ n)) (fn k (succ k)))",
        "(Agrees (Pi f (Pi n Nat Nat) (Pi n Nat Nat)) "
        "(fn f (Pi n Nat Nat) f) (fn f (Pi n Nat Nat) (fn n Nat (App f n))))",
        "(Agrees (Pi n Nat (Id Nat n n)) (fn n Nat (Refl n)) (fn k Nat (Refl k)))",
        "(Agrees (Sort 1) Nat Nat)",
    ]
    cases += [f"(Agrees Nat {i + j} (+ {i} {j}))" for i, j in product(range(3), repeat=2)]
    for q in cases:
        r.check(source + f"!(read-twice (quote {q}))", "(Reviewed True True True True True)",
                args=("--quiet",))


def family_changes(r):
    source = (Path(__file__).resolve().parents[2] / "examples/relay/family_changes.metta").read_text()
    stable = "(SameBasis (Mark Hue Paint))"
    hue = "(Changes (Revised (Hue)) (Added ()) (Dropped ()))"
    shaved = "(Changes (Revised (Hue)) (Added ()) (Dropped (Mark)))"
    paint = "(Changes (Revised (Paint)) (Added ()) (Dropped ()))"
    choice = "(Changes (Revised (choice)) (Added ()) (Dropped ()))"
    r.check(source,
            "(Annotation (Mark Hue Paint Memo) (Answers ((Residual unknown (type:check "
            "(App (Lam (Pi Memo Nat) zero) (Lam zero)) Nat (Levels 0 0 0))))) (Answers ((Checked Nat))))",
            "(Review (Changes (Revised ()) (Added ()) (Dropped (Mark Hue Paint Memo))) Pending Residual)",
            f"(Review {stable} SameAnswer Checked)", f"(Review {stable} SameAnswer Rejected)",
            "ChangedSignature", f"(Review {stable} SameAnswer Checked)",
            f"(Review {stable} SameAnswer Rejected)", "(Review (SameBasis (Mark)) SameAnswer Rejected)",
            f"(Review {hue} ChangedAnswer Rejected)", f"(Review {shaved} ChangedAnswer Checked)",
            f"(Review {shaved} SameAnswer Checked)", "(SourceRefused ChangedSignature)",
            "(SourceRefused ChangedAnswer)", f"(Review {paint} SameAnswer Checked)",
            f"(Review {paint} ChangedAnswer Rejected)",
            "(Restored (Mark Hue Paint) (Answers ((Checked Paint))) (Answers ((Residual unknown (type:infer clear)))))",
            "(Closed () (Answers ((Checked (Pi Nat Nat)))))",
            f"(Review {stable} Pending Residual)", "OpenQuery",
            "(NotSelected (Mark Hue Paint missing) (Mark Hue Paint))",
            "(Review (Changes (Revised ()) (Added ()) (Dropped ((Levels lists::List)))) ChangedAnswer Rejected)",
            f"(Review {choice} ChangedAnswer Rejected)", f"(Review {choice} SameAnswer Checked)",
            "(Read (Mark Hue choice reason) (Answers ((Checked (Id Mark (Ref choice) (Ref choice))))) "
            "(Answers ((Rejected type-mismatch (type:check (Ref reason) "
            "(Id Mark (Ref choice) red) (Levels 0 0 0))))))",
            "(NotRecorded not-installed)",
            args=("--quiet",))

    # Interleave extra declarations with a chain of type aliases. One
    # name is shadowed by a local binder. A projection must be sufficient
    # before it is treated as an independent input to the receiving module.
    for depth in (1, 2, 5, 12):
        rows = ["(Record (: Token (Inductive 0 (Sort 0) (Constructors (ready Token)))))"]
        value = "Token"
        for i in range(depth):
            rows.append(f"(Record (: noise{i} (Definition Nat zero)))")
            rows.append(f"(Record (: Step{i} (Definition (Sort 0) {value})))")
            value = f"(Ref Step{i})"
        rows.append(f"(Record (: Store (Inductive 0 (Sort 0) (Constructors (save (Pi a {value} Store))))))")
        code = ["!(import! &self family)",
                f"!(bind! &m (module:install (quote (Source {' '.join(rows)}))))"]
        names = "(Token " + " ".join(f"Step{i}" for i in range(depth)) + " Store)"
        expected = []
        for term, result in (("ready", "Checked"), ("zero", "Rejected"), ("unknown", "Residual")):
            code.append(f"""!(let* (($q (quote (type:check (fn noise0 (save {term}))
                          (Pi x Nat Store) (Levels 0 0 0))))
                          ((Basis $keys $source) (family:basis &m $q))
                          ($n (module:install $source))
                          ((Answers ($before)) (module:query &m $q))
                          ((Answers ($after)) (module:query $n $q)))
                        (Read $keys (car-atom $before) (== $before $after)))""")
            expected.append(f"(Read {names} {result} True)")
        r.check("\n".join(code), *expected, args=("--quiet",))


def earlier_fields(r):
    # The same names can coexist in two frozen signatures. A forward
    # reference, a reused constructor and a changed result are separate
    # reasons to refuse an installation.
    r.check("""
      !(module:install (quote (Source
          (Record (: Crate (Inductive 0 (Sort 0) (Constructors (use (Pi y Mark Crate))))))
          (Record (: Mark (Inductive 0 (Sort 0) (Constructors (tag Mark))))))))
      !(module:install (quote (Source
          (Record (: Crate (Inductive 0 (Sort 0) (Constructors (use (Pi y (Pi v Crate Nat) Crate)))))))))
      !(module:install (quote (Source
          (Record (: Crate (Inductive 0 (Sort 0) (Constructors (use (Pi y (Sort 0) Crate)))))))))
      !(module:install (quote (Source
          (Record (: Mark (Inductive 0 (Sort 0) (Constructors (tag Mark)))))
          (Record (: Crate (Inductive 0 (Sort 0) (Constructors (tag (Pi y Mark Crate)))))))))
      !(module:install (quote (Source
          (Record (: Mark (Inductive 0 (Sort 0) (Constructors (tag Mark)))))
          (Record (: Crate (Inductive 0 (Sort 0) (Constructors (tagged (Pi y Mark Mark)))))))))
      !(bind! &a (module:install (quote (Source
          (Record (: Mark (Inductive 0 (Sort 0) (Constructors (tag Mark)))))
          (Record (: Crate (Inductive 0 (Sort 0) (Constructors (use (Pi y Mark Crate))))))))))
      !(bind! &b (module:install (quote (Source
          (Record (: Mark (Inductive 0 (Sort 0) (Constructors (tag Mark)))))
          (Record (: Crate (Inductive 0 (Sort 0) (Constructors (use (Pi y Nat Crate))))))))))
      !(module:query &a (quote (type:check (use tag) Crate (Levels 0 0 0))))
      !(module:query &b (quote (type:check (use tag) Crate (Levels 0 0 0))))
      !(module:query &b (quote (type:check (use zero) Crate (Levels 0 0 0))))
      !(module:query &a (quote (type:check (use zero) Crate (Levels 0 0 0))))
      !(module:query &a (quote (type:check (use tag) Crate (Levels 0 0 0))))
      !(module:install (quote (Source
        (Record (: Mark (Inductive 0 (Sort 0)
           (Constructors (use (Pi y (App (Ann (Pi n Nat (Sort 0)) (fn x (Sort 0) Nat)) zero) Mark)))))))))
      !(module:install (quote (Source
        (Record (: Mark (Inductive 0 (Sort 0)
           (Constructors (use (Pi y (App (fn x Nat Mark) zero) Mark)))))))))
      !(bind! &c (module:install (quote (Source
        (Record (: Mark (Inductive 0 (Sort 0)
           (Constructors (use (Pi y (App (Ann (Pi n Nat (Sort 0)) (fn x Nat Nat)) zero) Mark))))))))))
      !(module:query &c (quote (type:check (use zero) Mark (Levels 0 0 0))))
    """, "(Unadmitted unknown)", "(Unadmitted negative-occurrence)", "(Unadmitted large-field)",
            "(Unadmitted constructor-name)", "(Unadmitted constructor-result)",
            "(Answers ((Checked Crate)))",
            "(Answers ((Rejected type-mismatch (type:check (use tag) Crate (Levels 0 0 0)))))",
            "(Answers ((Checked Crate)))",
            "(Answers ((Rejected type-mismatch (type:check (use zero) Crate (Levels 0 0 0)))))",
            "(Answers ((Checked Crate)))", "(Unadmitted domain)", "(Unadmitted nested-recursion)",
            "(Answers ((Checked Mark)))", args=("--quiet",))

    # A field's internal binder and a prior argument can both be used.
    # Admitting the field type does not establish that it has a value.
    r.check("""
      (: Big (Inductive 0 (Sort 0) (Constructors
        (hidden (Pi x (J (Sort 3) Nat (fn y (fn p (Sort 0))) Nat Nat (Refl Nat)) Big)))))
      (: Nested (Inductive 0 (Sort 0) (Constructors (quiet Nested)
          (nest (Pi field Big (Pi next Nested Nested))))))
      (: Prior (Opaque Nested quiet))
      (: Small (Inductive 0 (Sort 0) (Constructors (sample (Pi n Nat Small)))))
      (: Paired (Inductive 0 (Sort 0)
        (Constructors (tag (Pi n Nat (Pi f (Pi k Nat (Id Nat k k)) Paired))))))
      (: Dep (Inductive 0 (Sort 0)
        (Constructors (site (Pi n Nat (Pi f (Pi k Nat (Id Nat n k)) Dep))))))
      (: HiddenDep (Inductive 0 (Sort 0)
        (Constructors (layer (Pi field Dep HiddenDep)) (plain HiddenDep))))
      (: Ground (Inductive 0 (Sort 0) (Constructors (host (Pi f Bool Ground)))))
      !(type:levels quiet Nested)
      !(type:check (Ref Prior) Nested (Levels 99 3 99))
      !(type:check (nest (hidden zero) quiet) Nested (Levels 0 4 1))
      !(type:levels (sample zero) Small)
      !(type:check (tag zero (fn k (Refl k))) Paired (Levels 0 0 0))
      !(type:levels (fn x x) (Pi s Dep Dep))
      !(type:levels plain HiddenDep)
      !(type:levels (host True) Ground)
      !(type:check (host True) Ground)
      !(type:infer (site zero (fn k (Refl k))))
      !(type:levels (fn x (IndG Nested (Params) (fn _ (Sort 3))
          (Cases (Case quiet Nat) (Case nest (fn field (fn y (fn ih ih)))))
          (Indices) x)) (Pi x Nested (Sort 3)))
    """, "(Requires (Levels 0 4 1) (Has quiet Nested))",
            "(Residual (Requires (Levels 0 4 1)) (type:check (Ref Prior) Nested (Levels 99 3 99)))",
            "(Checked Nested)", "(Requires (Levels 0 0 0) (Has (sample zero) Small))", "(Checked Paired)",
            "(Requires (Levels 0 0 0) (Has (Lam (idx 0)) (Pi Dep Dep)))",
            "(Requires (Levels 0 0 0) (Has plain HiddenDep))",
            "(Residual ground-type (type:levels (host True) Ground))", "(Checked Ground)",
            "(Rejected endpoints (type:infer (site zero (Lam (Refl (idx 0))))))",
            "(Requires (Levels 4 4 1) (Has (Lam (IndG Nested (Params) (Lam (Sort 3)) "
            "(Cases (Case quiet Nat) (Case nest (Lam (Lam (Lam (idx 0)))))) (Indices) (idx 0))) (Pi Nested (Sort 3))))")

    # A path carrier is used only by the oldest field. A later constructor
    # stores the previous family alongside any number of direct children.
    for level in (0, 1, 3, 10):
        source = [f"""(: Box0 (Inductive 0 (Sort 0) (Constructors
                    (base (Pi x (J (Sort {level}) Nat (fn y (fn p (Sort 0))) Nat Nat (Refl Nat)) Box0)))))"""]
        answers = []
        prior = "(base zero)"
        for i in range(1, 7):
            name, older = f"Box{i}", f"Box{i-1}"
            width = i % 4
            tip = f"tip{i}"
            fields = [(f"a{j}", name) for j in range(width)]
            fields.insert(i % (width + 1), ("v", older))
            telescope, value = name, []
            for var, ty in reversed(fields):
                telescope = f"(Pi {var} {ty} {telescope})"
                value.insert(0, prior if var == "v" else tip)
            source.append(f"(: {name} (Inductive 0 (Sort 0) (Constructors "
                          f"({tip} {name}) (more{i} {telescope}))))")
            bounds = f"(Levels 0 {level+1} 1)"
            prior = f"(more{i} {' '.join(value)})"
            source.append(f"!(type:levels {tip} {name})")
            answers.append(f"(Requires {bounds} (Has {tip} {name}))")
            for term, bound, response in (
                    (prior, bounds, "Checked"), (prior, f"(Levels 0 {level} 1)", "Residual"),
                    (prior, f"(Levels 0 {level+1} 0)", "Residual"),
                    (prior.replace("(base zero)", "(base Nat)"), bounds, "Rejected")):
                source.append(f"!(car-atom (type:check {term} {name} {bound}))")
                answers.append(response)
        r.check("\n".join(source), *answers)


def result_types(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    pair = "(Sigma Nat (Id Nat (idx 0) (idx 0)))"
    r.check((root / "result_types.metta").read_text(),
            f"(Elaborated {pair} (Ann {pair} (App (Ann (Pi Nat {pair}) "
            "(Lam (Pair (idx 0) (Refl (idx 0))))) zero)))",
            f"(Equal {pair})",
            "(Rejected type-mismatch (type:check (App (Lam Nat (Pair (idx 0) (Refl (succ (idx 0))))) "
            f"zero) {pair} (Levels 0 0 0)))",
            "(Requires (Levels 0 0 0) (Has (App (App (Ann (Pi (Sort 0) (Pi (idx 0) "
            "(Sigma (idx 1) (Id (idx 2) (idx 0) (idx 0))))) (Lam (Sort 0) (Lam (idx 0) "
            f"(Pair (idx 0) (Refl (idx 0)))))) Nat) zero) {pair}))",
            "(Rejected endpoints (type:check (App (App (Lam Nat (Lam (Id Nat (idx 0) (idx 0)) "
            f"(Pair (idx 1) (idx 0)))) 1) (Refl 2)) {pair} (Levels 0 0 0)))",
            "(Requires (Levels 0 0 0) (Has (Lam (App (Ann (Pi Nat (Pi Nat (Id Nat (idx 1) "
            "(idx 1)))) (Lam Nat (Lam (Refl (idx 1))))) (succ (idx 0)))) "
            "(Pi Nat (Pi Nat (Id Nat (succ (idx 1)) (succ (idx 1)))))))",
            "(Residual domain-required (type:check (Lam (App (Lam Nat (Lam (Refl (idx 1)))) "
            "(succ (idx 0)))) (Pi Nat (Pi Nat (Id Nat (succ (idx 0)) (succ (idx 0))))) (Levels 0 0 0)))",
            "(Requires (Levels 0 0 0) (Has (App (Ann (Pi (Sort 0) (Id (Sort 1) (idx 0) (idx 0))) "
            "(Lam (Refl (idx 0)))) Nat) (Id (Sort 1) Nat Nat)))",
            "(Residual identity-inclusion (type:check (Lam (App (Lam (idx 1)) zero)) "
            "(Pi (Id (Sort 0) Nat Nat) (Id (Sort 1) Nat Nat)) (Levels 0 0 0)))",
            "(Review Written Pending (Rejected article) Written)", "Checked", "Rejected",
            args=("--quiet",))

    # Compute the expected family independently from binder positions.
    # A local y can have the same raw index as an outer variable x.
    def bind(kind, names, final, typed=True):
        for name in reversed(names):
            final = f"({kind} {name}{' Nat' if typed else ''} {final})"
        return final

    for depth in (1, 2, 4):
        outer = [f"x{i}" for i in range(depth)]
        for inner in (1, 2, 4):
            later = [f"y{i}" for i in range(inner)]
            asks, answers = [], []
            for name in outer:
                for point in (name, f"(succ {name})", f"(succ (succ {name}))"):
                    for domain in ("", " Nat"):
                        body = bind("fn", later, "(Refl a)", False)
                        call = bind("fn", outer, f"(App (fn a{domain} {body}) {point})", False)
                        for slot in (point, later[-1]):
                            target = bind("Pi", outer + later, f"(Id Nat {slot} {slot})")
                            asks.append(f"!(car-atom (type:check {call} {target} (Levels 0 0 0)))")
                            answers.append("Checked" if slot == point else "Residual")
            r.check("\n".join(asks), *answers)

    # Each dependent input is checked at the earlier inputs. Switch
    # one endpoint at a time, keeping the same expected result.
    sig = "(Sigma n Nat (Id Nat n n))"
    for width in (1, 2, 4, 8):
        names = [f"n{i}" for i in range(width)]
        asks, answers = [], []
        for pos, chosen in enumerate(names):
            body = f"(fn p (Id Nat {chosen} {chosen}) (Pair {chosen} p))"
            call = bind("fn", names, body)
            for i in range(width):
                call = f"(App {call} {i})"
            for j in range(width + 1):
                asks.append(f"!(car-atom (type:check (App {call} (Refl {j})) {sig} (Levels 0 0 0)))")
                answers.append("Checked" if pos == j else "Rejected")
        r.check("\n".join(asks), *answers)

    # Preserve ordinary synthesis and successful dependent synthesis.
    r.check(f"""
      !(type:infer (App (fn x (Pair x (Refl x))) 2))
      !(type:check (App (fn x (Pair x (Refl x))) (+ 1 2)) {sig} (Levels 0 0 0))
      !(type:check (App (fn x Nat (Refl x)) 1) (Id Nat 1 1) (Levels 0 0 0))
      !(type:normal (Ann {sig} (App (fn x (Pair x (Refl x))) 3)))
      !(car-atom (type:check (App (fn x (Sort 0) (Pair zero (Refl zero))) zero) {sig} (Levels 0 0 0)))
      !(car-atom (type:check (App (fn f (Pi n Nat Nat) (Pair zero (Refl zero))) (fn n n)) {sig}))
      !(car-atom (type:check (App (fn f (Pi n Nat Nat) (Pair zero (Refl zero))) (fn n Nat (succ Nat))) {sig}))
    """, "(Typed (Sigma Number (Id Number 2 2)))", f"(Checked {pair})",
            "(Checked (Id Nat (succ zero) (succ zero)))",
            f"(Normal {pair} (Pair (succ (succ (succ zero))) (Refl (succ (succ (succ zero))))))",
            "Rejected", "Checked", "Rejected")


def linked_fields(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    four = "(succ (succ (succ (succ zero))))"
    r.check((root / "linked_fields.metta").read_text(),
            "(Requires (Levels 0 0 0) (Has (Ref book) Marked))",
            "(Requires (Levels 1 0 0) (Has (Ref reason) (Pi Marked (App (Ref Claim) (idx 0)))))",
            f"(Equal (Id Nat {four} {four}))", "(Equal Nat)",
            "(Rejected endpoints (type:check (mark 0 2 (Refl 2) blank) Marked (Levels 0 0 0)))",
            "(Rejected endpoints (type:check (mark 0 1 (Refl 0) blank) Marked (Levels 0 0 0)))",
            "(Rejected type-mismatch (type:check (Ref reason (Ref book)) (Id Nat 3 3) (Levels 1 0 0)))",
            "(Residual (Requires (Levels 1 0 0)) (type:check (Ref reason (Ref book)) "
            "(Id Nat 4 4) (Levels 0 0 0)))",
            "(Checked (Pi Nat (Pi Marked Marked)))", "(Checked Box)",
            "(Rejected endpoints (type:check (seal Nat zero (Refl 1)) Box (Levels 0 0 0)))",
            "(Checked Box)", "(Rejected type-mismatch (type:check (seal Marked zero "
            "(Refl zero)) Box (Levels 0 0 0)))", "(Equal Marked)",
            "(Rejected endpoints (type:check (Ref line 2 4 (Refl 4) blank) Marked (Levels 0 0 0)))",
            "(Elaborated (Pi Nat (Pi Marked Marked)) (Ann (Pi Nat (Pi Marked Marked)) "
            "(Lam (Lam (mark (idx 1) (succ (idx 1)) (Refl (succ (idx 1))) (idx 0))))))",
            "(Equal (Pi Marked Marked))", "(Checked Late)",
            "(Residual inductive-family (type:check (late zero ready (Refl zero)) Late (Levels 0 0 0)))",
            "(Typed (Box seal) True)",
            "(Equation (Marked mark) True (Rejected interface) WrittenInterface Pending)",
            "WrittenInterface", "InterfaceRefused", "SourceRefused",
            "(Both (Marked blank nought) True)",
            "(Changes (Rejected interface) (Rejected article) (Rejected packet))",
            "(Outside open)",
            args=("--quiet",))

    # Mutate each argument separately. A proof field chooses a particular
    # earlier argument, including occurrences under a local function binder.
    def bind(kind, args, rest):
        for arg in reversed(args):
            rest = f"({kind} {arg} {rest})"
        return rest

    for width in (1, 2, 3, 5, 8, 12):
        names = [f"n{i}" for i in range(width)]
        values = list(map(str, range(width)))
        for j, slot in enumerate(names):
            last = f"(Pi p (Pi local Nat (Id Nat {slot} {slot})) (Pi l T (Pi r T T)))"
            ctype = bind("Pi", [name+" Nat" for name in names], last)
            case = bind("fn", [*names, "p", "l", "r", "hl", "hr"], slot)
            source = [f"(: T (Inductive 0 (Sort 0) (Constructors (tip T) (fork {ctype}))))",
                      f"!(car-atom (type:check fork {ctype} (Levels 0 0 0)))"]
            expected = ["Checked"]
            for i in range(width + 1):
                args = " ".join(values)
                subject = f"(fork {args} (fn x (Refl {i})) tip tip)"
                source.append(f"!(car-atom (type:check {subject} T (Levels 0 0 0)))")
                expected.append("Checked" if i == j else "Rejected")
            subject = f"(fork {' '.join(values)} (fn x (Refl {j})) tip tip)"
            call = f"(IndG T (Params) (fn _ Nat) (Cases (Case tip zero) (Case fork {case})) (Indices) {subject})"
            for target in (j, j+1):
                source.append(f"!(car-atom (type:equal Nat {call} {target} (Levels 0 0 0)))")
                expected.append("Equal" if target == j else "Rejected")
            r.check("\n".join(source), *expected)

    # A path bound can enter through a domain that depends on a local
    # argument, even when the particular value has no stored fields.
    for i in (0, 1, 3, 8):
        r.check(f"""(: U (Inductive 0 (Sort 0) (Constructors (unit U)
              (store (Pi n Nat (Pi p (J (Sort {i}) Nat (fn y (fn h (Sort 0)))
                     (Id Nat n n) Nat (Refl Nat)) U))))))
            !(type:levels unit U)
            !(car-atom (type:check (store 3 (Refl 3)) U (Levels 0 {i+1} 1)))
            !(car-atom (type:check (store 3 (Refl 4)) U (Levels 0 {i+1} 1)))
            !(car-atom (type:check unit U (Levels 0 {i} 1)))
            !(car-atom (type:check unit U (Levels 0 {i+1} 0)))""",
                f"(Requires (Levels 0 {i+1} 1) (Has unit U))", "Checked", "Rejected", "Residual", "Residual")


def dependent(r):
    source = (Path(__file__).resolve().parents[2] / "examples/relay/identity.metta").read_text()
    r.check(source,
            "(Typed (Pi (Sort 0) (Pi (idx 0) (idx 1))))",
            "(Typed Nat)", "(Normal Nat (succ zero))", "(Typed (Sort 0))",
            "(Rejected endpoints (type:check (Refl zero) (Id Nat zero (succ zero))))",
            "(Checked (Sigma Nat (Id Nat (idx 0) (idx 0))))",
            "(Normal Nat zero)", "(Normal (Id Nat zero zero) (Refl zero))",
            "(Rejected motive (type:infer (J Nat zero (Lam Nat (Lam (Id Nat (idx 0) zero) Nat))"
            " zero zero (Refl zero))))",
            "(Rejected endpoints (type:infer (J Nat zero (Lam Nat (Lam (Id Nat zero (idx 0)) Nat))"
            " zero (succ zero) (Refl zero))))",
            "(Equal (Pi (Pi Nat Nat) (Pi Nat Nat)))",
            "(Rejected not-convertible (type:equal (Code Nat) "
            "(quote (App (Lam Nat (idx 0)) zero)) (quote zero)))",
            "(Checked (Sort 1))", "(Rejected type-mismatch (type:check (Sort 0) (Sort 0)))",
            "(Residual unknown (type:infer (unfamiliar thing)))")
    r.check("!(count (reify (get-atoms &self)))", "0")
    r.check("!(type:infer (add-atom &self bad)) !(count (reify (get-atoms &self)))",
            "(Residual unknown (type:infer (add-atom &self bad)))", "0")
    r.check("!(type:check (fn x x) (Pi y Nat Nat)) "
            "!(type:check (fn x (Refl x)) (Pi y Nat (Id Nat y y)))",
            "(Checked (Pi Nat Nat))", "(Checked (Pi Nat (Id Nat (idx 0) (idx 0))))")
    r.check("!(type:normal (Snd (Pair zero (Refl zero))))",
            "(Normal (Id Nat zero zero) (Refl zero))")
    r.check("!(type:check (fn x x) (Pi y Nat Bool))",
            "(Rejected type-mismatch (type:check (Lam (idx 0)) (Pi Nat Bool)))")
    r.check("!(type:normal (App (fn x Nat x) True))",
            "(Rejected type-mismatch (type:normal (App (Lam Nat (idx 0)) True)))")
    r.check("!(type:equal (Pi x Nat Nat) (fn a a) (fn b (succ b)))",
            "(Rejected not-convertible (type:equal (Pi Nat Nat) (Lam (idx 0)) (Lam (succ (idx 0)))))")
    # Each elimination depends on the previous answer. The head is a
    # variable, but every argument still has a redex to contract.
    probes, answers = [], []
    routes = list(product(("", "Fst", "Snd"), repeat=4)) + [("",) * 24, ("Fst",) * 24]
    for i, route in enumerate(routes):
        ty, body, result = "Nat", "f", "(idx 0)"
        # Build the required type backwards and the client forwards.
        for field in reversed(route):
            if field:
                ty = f"(Sigma {ty} Nat)" if field == "Fst" else f"(Sigma Nat {ty})"
            ty = f"(Pi Nat {ty})"
        for j, field in enumerate(route):
            op = "" if j and i % 2 and len(route) == 4 else "App "
            body = f"({op}{body} (Snd (Pair True (succ zero))))"
            result = f"(App {result} (succ zero))"
            if field:
                body, result = f"({field} {body})", f"({field} {result})"
        domain = ty.replace("(Pi ", "(Pi a ").replace("(Sigma ", "(Sigma b ")
        probes.append(f"!(let $s (search (type:normal (fn f {domain} {body}))) (take $s 1 4000))")
        answers.append(f"(Page ((Normal (Pi {ty} Nat) (Lam {ty} {result}))) complete)")
    r.check("\n".join(probes), *answers)
    r.check("""
!(type:normal (fn c (Code Nat) (CodeApp (quote (fn n Nat n)) (App (fn k (Code Nat) k) c))))
!(type:normal (fn f (Code (Pi n Nat Nat)) (Unquote (CodeApp (App (fn k (Code (Pi n Nat Nat)) k) f) (quote (App (fn x Nat x) zero))))))
!(type:normal (fn p (Id Nat zero zero) (J Nat zero (fn z (fn e Nat)) (Fst (Pair zero zero)) zero (App (fn k (Id Nat zero zero) k) p))))
!(type:normal (fn x Nat (IndG Nat (Params) (fn i Nat) (Cases (Case zero (Fst (Pair zero zero))) (Case succ (fn n (fn ih ih)))) (Indices) (Snd (Pair True x)))))
!(type:normal (App (fn x Nat zero) True))
    """, "(Normal (Pi (Code Nat) (Code Nat)) (Lam (Code Nat) (CodeApp (quote (Lam Nat (idx 0))) (idx 0))))",
        "(Normal (Pi (Code (Pi Nat Nat)) Nat) (Lam (Code (Pi Nat Nat)) (App (Unquote (idx 0)) zero)))",
        "(Normal (Pi (Id Nat zero zero) Nat) (Lam (Id Nat zero zero) (J Nat zero (Lam (Lam Nat)) zero zero (idx 0))))",
        "(Normal (Pi Nat Nat) (Lam Nat (IndG Nat (Params) (Lam Nat) (Cases (Case zero zero) "
        "(Case succ (Lam (Lam (idx 0))))) (Indices) (idx 0))))",
        "(Rejected type-mismatch (type:normal (App (Lam Nat zero) True)))")


def strategies(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "focus.metta").read_text(),
            "()", "()", "dfs", "(Page () paused)", "selected", "(Page (blue) more)",
            "(Page (red) complete)", "no-work",
            "()", "(Page () paused)", "replaced", "(Page (red 16) complete)",
            "(Both (Page () waiting) 1 (Page (42) complete))")
    r.check("""!(bind! &a (work:live (amb (add-atom &self red) (add-atom &self blue))))
!(work:schedule &a dfs)
!(take &a 1)
!(bind! &b (work:transfer &a))
!(take &a 1)
!(take &b 1)
!(take &b 1)
!(count (reify (match &self $x $x)))""", "()", "dfs", "(Page (()) more)", "()", "moved",
            "(Page (()) complete)", "(Page () complete)", "2")
    r.check("""!(bind! &w (search (amb red blue)))
!(work:schedule &w dfs)
!(take &w 1 1)
!(let ((Open $old red) (Open $ticket blue)) (work:choices &w)
   (let* (($sel (work:select &w $ticket))
          ($retry (work:select &w $ticket))
          ($page (take &w 1))) (Chose $sel $retry $page)))
!(take &w 1)""",
            "()", "dfs", "(Page () paused)", "(Chose selected stale (Page (blue) more))",
            "(Page (red) complete)")
    r.check("!(let* (($h (search (amb a (amb b c)))) ($a (take $h 1 1)) ($f (work:fork $h)) ($r (take $f 4)) ($l (take $h 4))) (Fork $l $r))", "(Fork (Page (a b c) complete) (Page (a b c) complete))")
    r.check("!(let $w (work:live (add-atom &self bad)) (work:fork $w))", "protected")
    r.check("!(let* (($h (search (+ 1 2))) ($_ (take $h 1 1)) (((InFlight $ticket $code)) (work:choices $h))) (work:replace $h $ticket (add-atom &self bad))) !(count (reify (match &self bad yes)))", "protected", "0")
    r.check("""
        !(import! &self relay (evaluate twice))
        !(evaluate need (quote (amb red blue)) twice)
        !(evaluate name (quote (amb red blue)) twice)
        !(evaluate eager (quote (quote (+ 1 1))) twice)
        !(evaluate name (quote (fail)) (fn k ok))
        !(evaluate need (quote (fail)) (fn k ok))
        !(count (reify (evaluate eager (quote (fail)) (fn k ok))))""",
            "()", ["(Pair red red)", "(Pair blue blue)"],
            ["(Pair red red)", "(Pair blue blue)", "(Pair red blue)", "(Pair blue red)"],
            "(Pair (+ 1 1) (+ 1 1))", "ok", "ok", "0")


def staged_work(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    tail = ("(Page ((Checked Nat) (Rejected type-mismatch (type:check zero (Sort 0))) "
            "(Checked (Id Nat zero zero))) complete)")
    r.check((root / "staged_work.metta").read_text(),
            "(Page () paused)", "(1 -1 0 -1)", "(Test duplicate True)", "selected", "stale",
            "(Page ((Checked Nat)) more)", "stale", tail, tail,
            "(Visit protected selected (Page (23 22 21) complete))",
            "(Wake (Page (ready) more) 1 selected (Page (4 3 1) waiting) 1 (Page (42) complete))",
            "(Delivery protected selected 0 (Page (()) more) cancelled 1 0)", args=("--quiet",))
    r.check("""!(import! &self relay (stage-order))
!(let* (($h (search (amb a b c)))
        ($_ (take $h 1 1))
        ($view (work:choices $h))
        (((Open $a a) (Open $b b) (Open $c c)) $view)
        ((Ticket $id $rev $k) $b)
        ($p (Order ($c $a $b)))
        ($e (work:select $h (Order ())))
        ($x (work:select $h (Order ($c $b))))
        ($y (work:select $h (Order ($c $b $k))))
        ($z (work:select $h (Order ($c $b (Ticket $id $rev 3)))))
        ($d (work:select $h (Order ($c $b $c))))
        ($same (== $view (work:choices $h)))
        ($next (work:transfer $h))
        ($gone (work:select $h $p))
        ($old (work:select $next $p))
        ($fresh (stage-order (fn x 0) (work:choices $next)))
        ($_ (work:schedule $next fifo))
        ($new (work:select $next $fresh)))
   (Bad $e $x $y $z $d $same $gone $old $new (take $next 4)))""",
            "(Bad invalid-order invalid-order invalid-ticket absent duplicate True moved stale stale "
            "(Page (a b c) complete))", args=("--quiet",))

    # Visit with too little credit to install a permutation. A second
    # visit must still have the original tickets and publish exactly once.
    jobs = " ".join(map(str, range(48)))
    r.check(f"""!(import! &self relay (stage-order sort))
!(let* (($h (search (amb {jobs})))
        ($_ (take $h 1 1))
        ($view (work:choices $h))
        ($plan (stage-order (fn n (- 0 n)) $view))
        ($visit (work:live (work:select $h $plan)))
        ($a (take $visit 1 24))
        ($same (== $view (work:choices $h)))
        ($b (take $visit 1 512))
        ($m (take $h 3)))
    (Visit $a $same $b $m))
!(let* (($h (search (sequence:sort (quote (23 1 3 -2 0 -99 123 9 2 4 33)))))
        ($a (take $h 1 16))
        ($b (take $h 1 120)))
    (Sort $a $b))""",
            "(Visit (Page () paused) True (Page (selected) complete) (Page (47 46 45) more))",
            "(Sort (Page () paused) (Page ((-99 -2 0 1 2 3 4 9 23 33 123)) complete))",
            args=("--quiet",))

    # All words of length n on n tickets. Duplicates, even in the last
    # position, must leave *every* original ticket and link unchanged.
    for n in range(1, 5):
        original = tuple(range(n))
        jobs = " ".join(f"v{i}" for i in original)
        for policy in ("fifo", "dfs"):
            questions, expected = [], []
            for order in product(original, repeat=n):
                indices = " ".join(map(str, order))
                questions.append(f"""!(let* (($h (search (amb {jobs}))) ($_ (work:schedule $h {policy}))
                      ($_ (take $h 1 1)) ($view (work:choices $h))
                      ($ids (map-atom $view (Open $id $next) $id))
                      ($plan (Order (map-atom (quote ({indices})) $i (index-atom $ids $i))))
                      ($ok (work:select $h $plan))
                      ($same (== $view (work:choices $h))))
                    (Trial $ok $same (take $h {n + 1})))""")
                if len(set(order)) == n:
                    result = " ".join(f"v{i}" for i in order)
                    expected.append(f"(Trial selected False (Page ({result}) complete))")
                else:
                    expected.append(f"(Trial duplicate True (Page ({jobs}) complete))")
                if len(questions) == 32:
                    r.check("\n".join(questions), *expected, args=("--quiet",))
                    questions, expected = [], []
            if questions:
                r.check("\n".join(questions), *expected, args=("--quiet",))

    # Numeric order across signs, repeated keys and multi-digit positions.
    randomizer = random.Random(1179)
    for count in (12, 31, 100, 513):
        ranks = [randomizer.choice((-11, -1, 0, 0, 7, 24)) for _ in range(count)]
        jobs = " ".join(map(str, range(count)))
        keys = " ".join(map(str, ranks))
        ordered = " ".join(map(str, sorted(range(count), key=ranks.__getitem__)))
        r.check(f"""!(import! &self relay (stage-order))
            !(let* (($h (search (amb {jobs}))) ($_ (take $h 1 1))
                    ($keys (quote ({keys})))
                    ($plan (stage-order (fn i (index-atom $keys i)) (work:choices $h)))
                    ($ok (work:select $h $plan)))
                (OrderTest $ok (take $h {count + 1})))""",
                f"(OrderTest selected (Page ({ordered}) complete))", args=("--quiet",))


def ownership(r):
    r.check("""
        !(let* (($h (search (amb a (amb b c)))) ($_ (work:schedule $h dfs))
                ($a (take $h 1)) ($f (work:fork $h))
                ($r (take $f 4)) ($l (take $h 4)))
           (Fork $a $l $r))""",
            "(Fork (Page (a) more) (Page (b c) complete) (Page (b c) complete))")
    r.check("!(let $s (search (println! bad)) (take $s 1))",
            "(Page () (fault (Error (println! bad) ReadOnlyEffect)))")
    r.check("!(reify (println! bad))", "(Error (println! bad) ReadOnlyEffect)")
    r.check("!(let $s (search (+ 21 21)) (take $s 1))", "(Page (42) complete)")
    r.check("""!(let* (($h (search (+ 1 2))) ($_ (take $h 1 1)) (((InFlight $ticket $code)) (work:choices $h))) (work:replace $h $ticket (add-atom &self bad))) !(count (reify (match &self bad yes)))""",
            "protected", "0")
    masked = r.execute("!(let $a (world:new (quote (yes))) "
                       "(let $w (search (world:facts $a)) (work:choices $w)))")
    if masked.returncode or '"relay-world" Opaque' not in masked.stdout:
        raise AssertionError(masked)
    r.count += 1


def presentations(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "laboratory.metta").read_text(),
            "()", "()", ["(Pair red red)", "(Pair red blue)", "(Pair blue red)", "(Pair blue blue)"],
            "Changed", ["(Pair red red)", "(Pair blue blue)"], "()", "(S (S (S Z)))", "True",
            "(add (S Z) (S Z))")
    r.check((root / "live_language.metta").read_text(),
            "()", "()", "()", "dfs", "(Page ((Color 1 red)) more)", "Changed",
            "(Page ((Color 2 blue)) complete)", ["(Color 1 blue)", "(Color 2 blue)"])
    r.check("""!(import-as! &self language lang)
!(bind! &m (lang:compile (quote (Language Colors
       ((Rewrite palette (tag) red)
        (Rewrite paint (paint) (let* (($first (tag)) ($_ (transform:commit-one &self (take (= (tag) red)) (= (tag) blue)))) (Pair $first (tag)))))))))
!(lang:run &m (quote (paint)))
!(lang:run &m (quote (tag)))
!(tag)""", "()", "()", "(Pair red blue)", "blue", "(tag)")
    r.check("""(= (color) root)
!(bind! &left (new-space))
!(bind! &right (new-space))
!(add-atom &left (= (color) red))
!(add-atom &right (= (color) blue))
!(Pair (in &left (color)) (in &right (color)) (color))
!(in &left (Pair (color) (in &right (color)) (color)))
!(in &left (add-atom &self (label local)))
!(in &left (match &self (label $x) $x))
!(count (reify (match &self (label $x) $x)))
!(let* (($h (search (amb (in &left (color)) (in &right (color)))))
        ($a (take $h 1 4)) ($b (take $h 2 120))) (Trace $a $b))""", "()", "()", "()", "()", "(Pair red blue root)",
            "(Pair red blue red)", "()", "local", "0", "(Trace (Page () paused) (Page (red blue) complete))")
    r.check("!(import-as! &self language lang) "
            "!(lang:compile (quote (Language L ((Unknown thing)))))",
            "()", "(Obligation (Unknown thing))")


def families(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "families.metta").read_text(),
            ["(Refl zero)", "(Refl (succ zero))"], "True", "zero", "(Refl zero)",
            "(Error (Refl zero) (TypeMismatch (Id Nat zero (succ zero))))", status=1)
    r.check("""!(J Nat zero (fn y Nat (fn p (Id Nat zero y) Nat)) zero zero (Refl zero))
!(Fst (Pair zero True))
!(Snd (Pair (quote (add-atom &self bad)) (quote (+ 1 1))))
!(count (reify (match &self bad yes)))""", "zero", "zero", "(+ 1 1)", "0")
    # What a program says about binding elsewhere is no part of such a type.
    r.check("""(: terms (AbtSignature Abs (Fields pat body) (BindPattern pat (Scope body))))
        (: next (Pi Nat Nat)) (= (next $n) (succ $n)) !(next zero) !(next True)""",
            "(succ zero)", "(Error True (TypeMismatch Nat))", status=1)
    r.check("(: accept (Pi n Nat (Pi q (Id Nat n n) Nat))) (= (accept $n $q) $n) !(accept zero (Refl zero)) !(accept (succ zero) (Refl zero))", "zero",
            "(Error (Refl zero) (TypeMismatch (Id Nat (succ zero) (succ zero))))", status=1)
    r.check("!(App (App (fn a (Sort 0) (fn x a x)) Nat) True)", "(Error True (TypeMismatch Nat))", status=1)
    r.check((root / "vectors.metta").read_text(),
            "(Typed (Sort 0))", "(Typed (Vec Bool zero))", "(Typed (Vec Bool (succ zero)))",
            "(Rejected type-mismatch (type:infer (Cons Bool (succ zero) True (Nil Bool))))",
            "(Rejected type-mismatch (type:infer (Cons Bool zero zero (Nil Bool))))",
            "(Checked (Vec Bool (succ zero)))", "(Cons Nat zero (succ zero) (Nil Nat))",
            "(succ (succ zero))",
            "(Normal (Vec Nat (succ (succ zero))) (Cons Nat (succ zero) zero (Cons Nat zero zero (Nil Nat))))")
    r.check((root / "forest.metta").read_text(), "(Normal Nat (succ (succ zero)))")
    r.check("""(: Tree (Inductive 1 (Pi A (Sort 0) (Sort 0))
    (Constructors
      (leaf (Pi A (Sort 0) (Pi x A (Tree A))))
      (node (Pi A (Sort 0) (Pi l (Tree A) (Pi r (Tree A) (Tree A))))))))
!(type:infer (node Nat (leaf Nat zero) (leaf Nat (succ zero))))
!(type:infer (node Nat (leaf Nat zero) (leaf Bool True)))""",
            "(Typed (Tree Nat))", "(Rejected type-mismatch (type:infer (node Nat (leaf Nat zero) (leaf Bool True))))")
    r.check("""(: Bad (Inductive 0 (Sort 0) (Constructors (neg (Pi k (Pi x Bad Nat) Bad))))) !(type:infer Bad)""", "(InvalidSignature Bad negative-occurrence)")
    r.check("""(: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
     (Constructors
       (Nil (Pi A (Sort 0) (Vec Bool zero)))
       (Cons (Pi A (Sort 0) (Pi n Nat (Pi x A (Pi xs (Vec A n) (Vec A (succ n)))))))))) !(type:infer (Nil Nat))""", "(InvalidSignature Vec constructor-result)")
    r.check("(: Bad (Inductive 0 (Sort 0) (Constructors (build (Pi A (Sort 0) Bad))))) "
            "!(type:infer Bad)", "(InvalidSignature Bad large-field)")
    decl = """(: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
     (Constructors
       (Nil (Pi A (Sort 0) (Vec A zero)))
       (Cons (Pi A (Sort 0) (Pi n Nat (Pi x A (Pi xs (Vec A n) (Vec A (succ n))))))))))"""
    induction = """(IndG Vec (Params Bool) (fn n Nat (fn xs (Vec Bool n) (Vec Nat n)))
   (Cases (Case Nil (Nil Nat)) (Case Cons (fn n (fn x (fn tail (fn count (Cons Nat n zero count)))))))
   (Indices (succ (succ zero))) (Cons Bool (succ zero) True (Cons Bool zero False (Nil Bool))))"""
    for code, reason in [
            (induction.replace("Case Nil", "Case Cons"), "coverage"),
            (induction.replace("(Case Nil (Nil Nat))", ""), "eliminator-shape"),
            (induction.replace("n zero count", "n zero tail"), "type-mismatch"),
            (induction.replace("(Indices (succ (succ zero)))", "(Indices zero)"), "type-mismatch")]:
        result = r.execute(decl + "\n!(type:infer " + code + ")")
        if result.returncode or not result.stdout.startswith(f"[(Rejected {reason} "):
            raise AssertionError((code, reason, result))
        r.count += 1
    # A question costs the same steps when its types have been read before.
    ask = """!(bind! {0} (search (type:infer (d c))))
        !(take {0} 8 {1}) !(work:view {0}) !(take {0} 8 1000) !(work:view {0})"""
    for budget in range(0, 72, 6):
        result = r.execute("(: T (Inductive 0 (Sort 0) (Constructors (c T) (d (Pi T T)))))"
                           + ask.format("&s", budget) + " (= (more) 1) " + ask.format("&t", budget))
        out = result.stdout.splitlines()
        if result.returncode or len(out) != 10 or out[:5] != out[5:] or "(Typed T)" not in out[1] + out[3]:
            raise AssertionError((budget, result))
        r.count += 1


def scientist(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "scientist.metta").read_text(),
            "()", "(Same (read) ((0) (1)))",
            "(Separates (read read) ((0 0) (0 0) (1 1) (1 1)) ((0 0) (0 1) (1 0) (1 1)))",
            "(Unknown 1)", "()", "(Evidence (read read) (0 0) (Posterior early 2 3))",
            "((Sample first read 0) (Sample second read 0) (State last))",
            "(Unknown no-match)", "(Posterior early 0 1)", "(Anomaly (1 2))")
    r.check("!(import! &self science (revise)) (Edge left start a 0 next) "
            "(Edge right start a 0 next) (Edge right start a 1 next) "
            "!(revise 2 left right (quote (a)) (quote (0)))", "()", "(Unknown (a))")
    # Reference: sum over complete hidden state paths. Neither a Relay
    # interpreter nor a replay of the implementation's search ordering.
    rng = random.Random(159)
    controls = ("press", "sense")
    for _ in range(12):
        facts = ["!(import! &self science (revise synthesize))"]
        rows = {}
        for model, state, action in product(("m", "n"), ("start", "end"), controls):
            tickets = rows[model, state, action] = []
            for _ in range(2):
                out, target = rng.randrange(2), rng.choice(("start", "end"))
                tickets.append((out, target))
                facts.append(f"(Edge {model} {state} {action} {out} {target})")

        def law(model, actions):
            paths = [("start", ())]
            for action in actions:
                paths = [(target, obs + (out,)) for state, obs in paths
                         for out, target in rows[model, state, action]]
            return Counter(obs for _, obs in paths)

        distinguishing = [word for n in range(1, 4)
                            for word in product(controls, repeat=n)
                            if law("m", word) != law("n", word)]
        expected = ["()", f"(Experiment {sexp(distinguishing[0])})"
                    if distinguishing else "(Unknown 3)"]
        facts.append("!(synthesize 2 m n (quote (press sense)) 3)")
        word = ("sense", "press", "sense")
        left, right = law("m", word), law("n", word)
        for obs in product(range(2), repeat=len(word)):
            facts.append(f"!(revise 2 m n (quote {sexp(word)}) (quote {sexp(obs)}))")
            support = left[obs] + right[obs]
            expected.append(f"(Posterior m {left[obs]} {support})"
                            if support else f"(Anomaly {sexp(obs)})")
        r.check("\n".join(facts), *expected)
    for program in ("$owner", "(unify $x red)"):
        result = r.execute("!(let $owner (world:new (quote (yes))) "
                           f"(answers:values (reify {program})))")
        if result.returncode or "ExpectedClosedValues" not in result.stdout:
            raise AssertionError(result)
        r.count += 1


def specialization(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    program = (root / "specialize.metta").read_text()
    expected = []
    for last in ("True", "False"):
        value = f"(Cons Bool (succ (succ zero)) True (Cons Bool (succ zero) False (Cons Bool zero {last} (Nil Bool))))"
        expected.append(f"(pair (Normal (Vec Bool (succ (succ (succ zero)))) {value}) {value})")
    r.check(program, expected)
    inspect = program.split("(let $last")[0] + "$work)"
    result = r.execute(inspect)
    if (result.returncode or not result.stdout.startswith("[(Lam (Vec Bool (succ zero))") or
            result.stdout.count("(IndG Vec") != 1 or "(Indices (succ zero)) (idx 0)" not in result.stdout
            or result.stdout.count("(Ann (Pi Nat") != 2):
        raise AssertionError(result)
    r.count += 1
    r.check("!(type:infer (Ann (Pi x Nat Nat) (fn x x))) !(Ann (Pi x Nat Nat) (fn x x)) "
            "!(type:infer (Ann Nat True)) !(type:specialize (quote (succ zero)))",
            "(Typed (Pi Nat Nat))", "(Ann (Pi Nat Nat) (Lam (idx 0)))",
            "(Rejected type-mismatch (type:infer (Ann Nat True)))",
            "(Specialized (Code Nat) (quote (succ zero)))")


def knowledge(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "evidence.metta").read_text(),
            "()", "((C D) (A B))", "((B D) (A C))", "1", "0", "((A))", "2", "2", "Unknown")
    route = "(Conditional shelter ((Proof (Both (Via {} (Given a)) (Given b)) (a b {}))))"
    r.check((root / "community.metta").read_text(),
            *["()"] * 4, "1", "1", "1", "1", "NoProof", "1", route.format("r1", "r1"),
            "1", "NoProof", "(North passage clear)", "(South source sweet)", "0", "1", "NoProof",
            route.format("r2", "r2"), "1", "NoProof")
    r.check((root / "archive.metta").read_text(),
            "()", "()", *["1"] * 9, "0", "0", ["a", "a", "b"], "Ada",
            "1", "1", "1", "0", "1", "1", "1", "(a a b)", "(a b)", "(b a)",
            "1", "0", "1", ["(Supported telescope frame3)", "(Supported spectrometer sample1)"], "0",
            "1", "1", "1", "1",
            "(Branch (saw meteor) ((Branch (discuss c) ((Branch (saw meteor) ((Frontier d)))))))")


def transforms(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"

    def outcomes(program, reference):
        result = r.execute(program)
        lines = result.stdout.splitlines()
        if result.returncode or len(lines) != len(reference):
            raise AssertionError((program, result))
        for line, want in zip(lines, reference):
            # A dedicated observation: distinct normal stores, never number
            # of histories. Work and order are deliberately not compared.
            if "(finished true)" not in line or "(cycle false)" not in line:
                raise AssertionError(line)
            raw = line.split(" (explored ")[0].split(" (outcome ")[1:]
            got = Counter(v[:-1] for v in raw)
            if got != Counter(want):
                raise AssertionError((got, want, line))
            r.count += 1

    def residuals(kind, items):
        def read(x, rest):
            return sexp(("got", x, (kind, *rest)))

        if kind == "vec":
            return {read(items[0], items[1:])}
        if kind == "bag":
            return {read(x, sorted(items[:i] + items[i + 1:])) for i, x in enumerate(items)}
        # Under idempotence x may also be in the residual set.
        return {read(x, sorted(rest)) for x in set(items)
                for rest in (set(items) - {x}, set(items))}

    outcomes((root / "collections.metta").read_text(),
             [residuals(kind, tuple("aba")) for kind in ("bag", "set", "vec")] +
             [{"(Answer (pair Right Left))"}])
    outcomes((root / "rooms.metta").read_text(), [
        {"(Moved (Room A (bag a a)) (Room B (bag b c)))",
         "(Moved (Room A (bag a b)) (Room B (bag a c)))"},
        {"(Homes (bag (Room B (bag c))))"},
        {"(Par (bag z (Send saved (y. (pair (z. (id z)) y)))))"},
        {"(Par (bag z (Done t) (Done y) (Get red (x. (Done x)))))"},
        {"(Par (bag z (Get red (x. (Done x))) (Send blue y)))"}])
    for kind in ("bag", "set", "vec"):
        samples, expected = [], []
        for n in range(1, 5):
            for xs in product("ab", repeat=n):
                samples.append(f"""!(transform:outcomes (quote (
                    (step one) (native-binder lam)
                    (rewrite pick (nest (box ({kind} $x (@rest $r)))) ~> (got $x $r))
                    (nest (box {sexp((kind, *xs))})))) "")""")
                expected.append(residuals(kind, xs))
        outcomes("\n".join(samples), expected)

    # The scoped step now advances under source fuel. A small cut must
    # preserve the binder and residual bag. A large pull finishes at once.
    step = """(transform:step (quote ((step one) (native-binder lam) (rewrite pick (Par (bag (Send $n $v) (Get $n (x. (@apply $k x))) (@rest $r))) ~> (Par (bag (@apply $k $v) (@rest $r)))) )) "" (quote ((Par (bag (Get red (x. (Done x))) (Send red y) z)))))"""
    prepare = f"!(bind! &h (search {step})) "
    deliver = ("!(let (Page (($_ $s $end)) complete) (take &h 1 200) (Result $s $end)) "
               "!(work:view &h) !(take &h 1)")
    answer = "(Result (successor (Par (bag z (Done y)))) (stepped (successors 1) (finished true)))"
    for cut in range(12):
        r.check(prepare + f"!(take &h 1 {cut}) " + deliver,
                "(Page () paused)", answer, "(Frontier 1 0 0 fifo 12)", "(Page () complete)",
                args=("--quiet",))
    r.check(prepare + deliver, answer, "(Frontier 1 0 0 fifo 12)", "(Page () complete)",
            args=("--quiet",))


def delegated(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    program = (root / "competing.metta").read_text()
    before = "((Par (bag (Get red (x. (Done x))) (Send red y) (Send red t) z)))"
    pre = program.split("!(bind! &both")[0]
    for prefer, other in (("t", "y"), ("y", "t")):
        selected = program.replace("(wants y)", "(wants " + prefer + ")").replace(
            "&rival (choose-transition (wants t)", "&rival (choose-transition (wants " + other + ")")
        state = f"(Par (bag z (Done {prefer}) (Send red {other})))"
        plan = f"(Observed {state})"
        rival = f"(Observed (Par (bag z (Done {other}) (Send red {prefer}))))"
        r.check(selected, *["()"] * 6, rival, plan,
                f"(Committed {plan})", "spent", "stale", f"({state})")
        hostile = selected.split("!(commit")[0]
        r.check(hostile + """
            !(commit &rule (preview &step))
            !(world:revoke &hall &rule)
            !(commit &rule &step)
            !(commit &rule &rival)
            !(world:facts &hall)""", *["()"] * 6, rival, plan, "unauthorized",
                "revoked", "revoked", "revoked", before)
    query = "!(choose-transition (wants y) (propose &rule)) !(world:facts &hall)"
    r.check(pre.replace("(step one)", "(budget 1) (step one)") + query,
            "()", "()", "()", "(Incomplete (stepped (successors 0) (finished false)))", before)
    r.check(pre.replace("Send red", "Send blue") + query,
            "()", "()", "()", "no-match", before.replace("Send red", "Send blue"))
    r.check(pre.replace("(Send red t)", "(Send red y)") + """
        !(let (Offers $p) (propose &rule) (preview $p))
        !(world:facts &hall)""", "()", "()", "()",
            "(Observed (Par (bag z (Done y) (Send red y))))", before.replace("Send red t", "Send red y"))


def rounds(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    program = (root / "rounds.metta").read_text()
    ab = "(Round 4 (Observed (Done a) (Done b)))"
    r.check(program, *["()"] * 5, ab, "(Round 4 (Observed (Done a) (Done c)))",
            "(Round 4 (Observed (Done b) (Done c)))", "edge-budget",
            "(Disabled (After 1 2) (Event 0))", "((Coin) (Coin))", "()", "()", ab, "unauthorized",
            "unauthorized", f"(Committed {ab})", "spent", "((Done a) (Done b))")
    grants = program.split("!(preview")[0]
    for g in ("a", "b", "c"):
        r.check(grants.replace("(Coin) (Coin)", "(Coin) (Coin) (Coin)") +
                f"""!(bind! &trial (propose &joint))
                    !(preview &trial)
                    !(world:revoke &hall &{g})
                    !(commit &joint &trial)
                    !(world:facts &hall)""",
                *["()"] * 6, "(Round 12 (Observed (Done a) (Done b) (Done c)))",
                "revoked", "revoked", "((Coin) (Coin) (Coin))")
    r.check(grants.replace("(Coin) (Coin)", "(Cell start)").replace(
            "(take (Coin)) (make (Done", "(take (Cell $x)) (make (Cell") +
            "!(propose &joint) !(world:facts &hall)",
            *["()"] * 5, "(Disagreement (After 0) (Event 1))", "((Cell start))")
    r.check(grants + """!(propose (Joint 12 &a &a))
        !(bind! &copy (world:fork &hall))
        !(bind! &copy-grant (world:grant &copy (quote (Transform ((step one))))))
        !(propose (Joint 4 &a &copy-grant))""",
            *["()"] * 5, "duplicate-grant", "()", "()", "unauthorized")


def resources(r):
    # Independent reference: execute every concrete order, tracking both
    # stocks. No lower-bound formula or subset recurrence here.
    from itertools import permutations
    rng = random.Random(391)
    for _ in range(44):
        n = rng.randrange(2, 5)
        stock = [rng.randrange(4) for _ in range(2)]
        ops = [([rng.randrange(3), rng.randrange(2)], [rng.randrange(2), rng.randrange(3)])
               for _ in range(n)]
        def material(amounts):
            return " ".join(["(A)"] * amounts[0] + ["(B)"] * amounts[1])

        def run(order):
            state = stock.copy()
            for i in order:
                take, make = ops[i]
                if any(have < need for have, need in zip(state, take)):
                    return None
                state = [x - y + z for x, y, z in zip(state, take, make)]
            return tuple(state)

        results = {run(order) for order in permutations(range(n))}
        lines = [f"!(bind! &hall (world:new (quote ({material(stock)}))))"]
        for i, (take, make) in enumerate(ops):
            lines.append(f"""!(bind! &g{i} (world:grant &hall (quote (Transform (
              (step one) (transform event (take {material(take)}) (make {material(make)} (Seen {i})))) (observe A B Seen)))))""")
        lines.append("""(= (inspect-round $round)
          (let $p (propose $round)
            (case (preview $p) ((not-proposed $p) ($v $v)))))""")
        grants = " ".join(f"&g{i}" for i in range(n))
        edges = n * 2 ** (n - 1)
        for policy in (f"(cover {n})", str(edges)):
            lines.append(f"!(inspect-round (Joint {policy} {grants}))")
        result = r.execute("\n".join(lines))
        got = result.stdout.splitlines()[-2:]
        if result.returncode or len(got) != 2:
            raise AssertionError((lines, result))
        if None in results:
            if not got[0].startswith("[(Shortage ") or not got[1].startswith("[(Disabled "):
                raise AssertionError((lines, results, got))
        else:
            assert len(results) == 1
            rest = material(results.pop())
            recipients = " ".join(f"(Seen {i})" for i in range(n))
            target = " ".join(filter(None, (rest, recipients)))
            if got != [f"[(Round {policy} (Observed {target}))]"
                       for policy in (f"(cover {n})", str(edges))]:
                raise AssertionError((lines, target, got))
        r.count += 2


def boundary(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    program = (root / "borrow.metta").read_text()
    state = "((Instrument) (Job a) (Job b) (Job c))"
    next_state = "(Observed (Instrument) (Report a) (Report b) (Report c))"
    revised = "(Instrument) (Job c) (Report a) (Report b)"
    r.check(program, *["()"] * 8, f"(Round (cover 3) {next_state})",
            f"(Round 12 {next_state})", "revoked", "revoked", "revoked", state, "()",
            f"(Committed (Round (cover 2) (Observed {revised})))", f"({revised})")
    base = program.split("!(bind! &u")[0]
    for replacement in ("(take (Instrument) (Job $x))", "(read (Instrument))",
                        "(absent (Unavailable))", "(take (bag a b))", "(take (x. (Job x)))"):
        r.check(base.replace("(take (Instrument) (Job a))", replacement) +
                "!(propose &short) !(world:facts &lab)", *["()"] * 6, "outside-fragment", state)
    r.check(base + """!(propose (Joint (cover 2) &a &b &c))
        !(bind! &u (propose &short))
        !(bind! &edit (world:grant &lab (quote (Rule () (Extra)))))
        !(commit &edit (propose &edit))
        !(commit &short &u) !(world:facts &lab)""", *["()"] * 6, "edge-budget",
            "()", "()", "(Committed ((Extra)))", "stale", state[:-1] + " (Extra))")
    # Duplicate textual requests are different grant identities. A word-size
    # subset table is not required by the stock certificate.
    many = ["!(bind! &hall (world:new (quote ((Loan)))))"]
    for i in range(70):
        many.append(f"""!(bind! &m{i} (world:grant &hall (quote (Transform (
            (step one) (transform borrow (take (Loan)) (make (Loan)))) (observe Loan)))))""")
    grants = " ".join(f"&m{i}" for i in range(70))
    many.append(f"!(preview (propose (Joint (cover 70) {grants})))")
    r.check("\n".join(many), *["()"] * 71, "(Round (cover 70) (Observed (Loan)))")


def presentations_io(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "roots.spoken").read_text(),
            "49", "42", "5", "(Checked (Pi Nat Nat))", ["blue", "blue"],
            "(blue green)", args=("--syntax", "spoken"))

    def run(text, *args, status=0):
        # Whole examples include compilation and many proof searches.
        # Keep the short per-query deadline for parsing and printing.
        # -e has no source path. Resolve includes beside the example just
        # as a file run would. Two missing-module errors cannot agree.
        result = r.execute(text, *args, cwd=root,
                           timeout=20 if "--print-syntax" in args else None)
        if (result.returncode != status or "module file not found" in result.stdout
                or "ModuleParseFailed" in result.stdout):
            raise AssertionError((text[:100], args, status, result.returncode, result.stderr))
        return result.stdout

    authored = (root / "roots.atoms").read_text()
    for notation, suffix in (("spoken", "spoken"), ("indent", "indent.metta"),
                             ("metta", "metta"), ("sexpr", "metta"), ("atoms", "atoms")):
        source = (root / f"roots.{suffix}").read_text()
        if run(source, "--syntax", notation, "--print-syntax", "atoms") != authored:
            raise AssertionError(("source disagreement", notation))
        r.count += 1
    # Keep the no-grant observation as well. Without their documents,
    # these examples cannot exercise the guest programs themselves.
    documents = {
        "guest_workshop.metta": ("RelayWorkshop.module", "RouteSurvives"),
        "own_programs.metta": ("../../langdef/definitions/Relay.module", "Resumed Wait"),
        "experiment_plans.metta": ("ExperimentPlans.module", "RouteSurvives"),
        "experiments_in_flight.metta": ("ExperimentPlans.module", "AfterEdit"),
    }
    for source in sorted(root.glob("*.metta")):
        code = source.read_text()
        if source.name.endswith(".indent.metta"):
            paired = source.with_name(source.name.removesuffix(".indent.metta") + ".metta")
            if run(code, "--syntax", "indent", "--print-syntax", "atoms") != run(
                    paired.read_text(), "--print-syntax", "atoms"):
                raise AssertionError((source.name, "indented source changed structure"))
            r.count += 1
            continue
        form = run(code, "--print-syntax", "atoms")
        # families deliberately ends with a proof at the wrong index.
        status = 1 if source.name == "families.metta" else 0
        expected = run(code, status=status)
        if source.name in documents:
            document, marker = documents[source.name]
            grant = ("--relay-text", "source", str(root / document))
            with_source = run(code, *grant)
            if with_source == expected or marker not in with_source:
                raise AssertionError((source.name, "guest did not read the granted document"))
        for syntax in ("spoken", "indent", "sexpr", "atoms"):
            translated = run(code, "--print-syntax", syntax)
            if run(translated, "--syntax", syntax, "--print-syntax", "atoms") != form:
                raise AssertionError((source.name, syntax, "changed structure"))
            if run(translated, "--syntax", syntax, status=status) != expected:
                raise AssertionError((source.name, syntax, "changed observation"))
            r.count += 2
            if source.name in documents:
                if run(translated, "--syntax", syntax, *grant) != with_source:
                    raise AssertionError((source.name, syntax, "changed guest observation"))
                r.count += 1

    # The minus sign can be part of a name or the subtraction operator.
    # A quoted symbol beginning with $ still differs from a variable.
    escaped = r'f($`x-1`, $x-1, $`x-1`, $`xy\`x`, $`z\\q`, `$foo`, $foo)'
    canonical = ('(run ((sym "f") (var "x-1" 0) ((sym "-") (var "x" 1) (gnd "1")) '
                 '(var "x-1" 0) (var "xy`x" 2) (var "z\\\\q" 3) (sym "$foo") (var "foo" 4)))\n')
    if run(escaped, "--syntax", "indent", "--print-syntax", "atoms") != canonical:
        raise AssertionError("quoted variable changed the subtraction or aliasing")
    printed = run(canonical, "--syntax", "atoms", "--print-syntax", "indent")
    if run(printed, "--syntax", "indent", "--print-syntax", "atoms") != canonical:
        raise AssertionError(("quoted variable printing", printed))
    r.count += 2
    same_names = '(run ((sym "quote") ((var "x" 0) (var "x" 1))))'
    mixed = '(run ((sym "quote") ((sym "True") (gnd "True") (str "True") (gnd "3/7"))))'
    joint = same_names + "\n" + mixed + "\n"
    if run(joint, "--syntax", "atoms", "--print-syntax", "atoms") != joint:
        raise AssertionError("different variable or literal identities collapsed")
    r.count += 1
    for term in (same_names, mixed, '(run ((sym "quote") (sym "with space")))'):
        result = r.execute(term, "--syntax", "atoms", "--print-syntax", "metta")
        if result.returncode == 0 or result.stdout:
            raise AssertionError(("lossy print accepted", term, result))
        r.count += 1
    for fragment in ('(var "x" 2)', '((var "x" 0) (var "z" 0))', '(sym "!")',
                     '(gnd "oops")', '(var "x" -1)', '(raw "x")',
                     '(run (run (sym "True")))', '(run (sym "ok") (sym "extra"))'):
        result = r.execute('(run ((sym "println!") (str "leak"))) ' + fragment,
                           "--syntax", "atoms")
        if not result.returncode or result.stdout:
            raise AssertionError(("invalid document executed", fragment, result))
        r.count += 1


def interactive(r):
    def session(text, output, *args, refused=False):
        result = subprocess.run([r.binary, "--lang", "relay", "--repl", *args],
                                input=text, capture_output=True, text=True, timeout=15)
        if result.returncode or result.stdout.splitlines() != output or bool(result.stderr) != refused:
            raise AssertionError((text, args, result))
        r.count += len(output)

    session("""(= (f $x)
        (+ 1 $x))
!(f 41)
!(+ 5
:cancel
!(f 9)
!(bind! &frontier (search (amb a b b c)))
!(take &frontier 1)
!(take &frontier 5)
:quit
!(f 5)
""", ["[42]", "[10]", "[()]", "[(Page (a) more)]", "[(Page (b b c) complete)]"])
    session(":begin\ndef triple($x):\n    $x * 3\n:end\ntriple(5)\n:quit\n", ["[15]"],
            "--syntax", "indent")
    session(":begin\nask function x returning x\n:cancel\nask add 7 to 4\n", ["[11]"],
            "--syntax", "spoken")
    session('(var "a" 5)\n(run ((sym "+") (gnd "4") (gnd "7")))\n:quit\n', ["[11]"],
            "--syntax", "atoms", refused=True)
    session("!(import! &self relay (iterate sum))\n!(sum (quote (1 2 3)))\n"
            "!(let $h (search (iterate (fn x (+ x 1)) 0)) (take $h 5))\n",
            ["[()]", "[6]", "[(Page (0 1 2 3 4) more)]"])
    r.check("!(amb x a a b) !(amb 7) !(count (reify (amb))) !(quote Empty)",
            ["x", "a", "a", "b"], "7", "0", "Empty")


def sources(r):
    from concurrent.futures import ThreadPoolExecutor
    import hashlib
    import tempfile

    root = Path(__file__).resolve().parents[2] / "examples/relay"
    body = (root / "roots.atoms").read_bytes().splitlines(keepends=True)[0]
    key = hashlib.sha256(body).hexdigest()
    r.check((root / "versions.metta").read_text(),
            *["()"] * 5, f'"{key}"', "()", "(Answers (49))", '"def square($x):\\n    $x * $x\\n"',
            "missing", "1", "corrupt", "()", "()", "()", "(Answers (14))", "(Answers (49))", "(square 7)")
    r.check("""!(source:read metta "!(add-atom &self bad)")
        !(count (reify (match &self bad yes)))
        !(let (Source (Ask $term)) (source:read spoken "ask apply function x returning x to 20")
           (run $term))
        !(module:install (source:read metta "!(add-atom &self bad)"))
        !(count (reify (match &self bad yes)))
        !(module:install (source:read metta "(: Bad (Inductive 0 (Sort 0) (Constructors (build (Pi A (Sort 0) Bad)))))"))
        !(bind! &secret 42)
        !(bind! &m (module:install (source:read metta "(= (secret) &secret) (= (send) (add-atom &self bad))")))
        !(module:query &m (quote (secret)))
        !(module:query &m (quote (send)))
        !(module:query &m (quote &self))
        !(module:query &m (quote (amb c b b a)))""",
            "(Source (Ask (add-atom &self bad)))", "0", "20", "not-declarative", "0",
            "(Unadmitted large-field)", "()", "()", "(Answers (&secret))", "(Fault ReadOnlyCollection)",
            "not-closed-data", "(Answers (a b b c))")
    # A name made while the program runs, which its text never mentions: each
    # request in a run of its own, as the first use of a name may register it.
    for request, answer in (
            ("(== (again $x) (Source (Record $x)))", "True"),
            ("(== (again (f $x (g $x))) (Source (Record (f $x (g $x)))))", "True"),
            ("(source:write metta (Source (Record (f $x (g $x)))))", '"(f v0 (g v0))\\n"')):
        r.check(f"""!(import! &self theory)
            (= (again $t) (source:read metta (source:write metta (Source (Record $t)))))
            !(let $x (theory:variable 0) {request})""", "()", answer)

    put = """!(import! &self image) !(vault:put &vault (image:pack
        (source:read spoken "define call square with slot x end as multiply slot x by slot x")))"""
    r.check(put, "()", "unauthorized")
    with tempfile.TemporaryDirectory() as vault:
        write = ("--relay-vault", vault)
        read = ("--relay-vault-ro", vault)
        read_request = f'!(vault:get &vault "{key}")'
        r.check(read_request, "missing", args=read)
        with ThreadPoolExecutor(max_workers=3) as executor:
            runs = [executor.submit(r.execute, put, *write) for _ in range(3)]
            for task in runs:
                result = task.result()
                if result.returncode or result.stdout != f'[()]\n[(Stored "{key}")]\n':
                    raise AssertionError(result)
                r.count += 1
        image = Path(vault) / f"{key}.relay"
        assert list(Path(vault).iterdir()) == [image] and image.read_bytes() == body
        r.check(f"""!(import! &self image)
                 !(bind! &m (image:load (vault:get &vault "{key}")))
                 !(module:query &m (quote (square 11)))""", "()", "()", "(Answers (121))", args=read)
        r.check(put, "()", "unauthorized", args=read)
        r.check('!(vault:get &vault "../not-a-key")', "invalid-key", args=write)
        r.check(read_request.replace("&vault", '(quote (NativeHandle "relay-vault" 1))'),
                "unauthorized", args=read)
        r.check('!(reify (vault:get &vault "123"))',
                '(Error (vault:get (NativeHandle "relay-vault" 1) "123") ReadOnlyEffect)', args=read)
        # A noncanonical encoding with a matching digest still cannot be stored.
        junk = hashlib.sha256(b"oops").hexdigest()
        r.check(f'!(vault:put &vault (RelayImage 1 "{junk}" "oops"))', "noncanonical", args=write)
        alias = Path(vault) / f"{junk}.relay"
        assert not alias.exists()
        alias.symlink_to(image)
        r.check(f'!(vault:get &vault "{junk}")', "unreadable", args=read)
        image.write_bytes(b"damaged")
        r.check(read_request, "corrupt", args=read)
        r.check(put, "()", "conflict", args=write)
        assert image.read_bytes() == b"damaged"


def checkpoints(r):
    import re
    import tempfile
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    program = (root / "checkpoint.metta").read_text()
    page = "(Page (13 14 15 16 17) more)"
    r.check(program, "()", "()", "()", "(Page (10 11 12) more)", "()", "()",
            page, page, "(Frontier 5 1 0 fifo 60)", "(Frontier 8 1 0 fifo 92)",
            "different", "()", "protected", "0", "(Page (()) complete)", "1")

    with tempfile.TemporaryDirectory() as vault:
        save = program.split("(= (ints $n) different)")[0] + "!(vault:put &vault &cut)"
        output = r.execute(save, "--relay-vault", vault)
        key = re.search(r'\[\(Stored "([0-9a-f]{64})"\)\]', output.stdout)
        if output.returncode or not key or "(Page (10 11 12) more)" not in output.stdout:
            raise AssertionError(output)
        restart = f"""!(import! &self image)
            (= (ints $n) replaced)
            !(bind! &again (image:restore-work (vault:get &vault "{key[1]}")))
            !(take &again 5 300)
            !(take &again 5 300)"""
        r.check(restart, "()", "()", page, "(Page (18 19 20 21 22) more)",
                args=("--relay-vault-ro", vault))
    bad = '!(work:restore (quote (Residual 1 "" fifo ((Enter (idx 0))))))'
    r.check(bad, f"(Error {bad[1:]} IllScopedTerm)")
    r.check("!(work:restore (car-atom (cdr-atom (car-atom (cdr-atom (source:read metta \"(Residual 1 \\\"\\\" fifo ((Enter (idx 0))))\"))))))", "invalid-residual")
    for block in ("(Enter 3 (Argument 55 (+ 1 ())))", "(Yield (add-atom &self bad) Dispatch)",
                  "(Yield &self Dispatch)", "(Bogus x)",
                  "(Enter 1 (Argument 0 (+ 7 3)))", "(Enter 2 Dispatch)"):
        r.check(f'!(work:restore (quote (Residual 1 "" fifo ({block}))))', "invalid-residual")

    before = program.split("!(bind! &s")[0]
    for entry, steps in [("(ints 10)", 48), ("(amb (ints 10) (ints 20) (ints 30))", 100),
                         ("(if (== (+ 4 2) 6) (ints 15) (ints 35))", 48)]:
        for i in range(steps):
            result = r.execute(before + f"""
                !(bind! &s (module:search &m (quote {entry})))
                !(take &s 50 {i})
                !(bind! &copy (work:restore (work:freeze &s)))
                !(take &copy 5 300)
                !(take &s 5 300)""")
            lines = result.stdout.splitlines()
            if (result.returncode or len(lines) != 7 or lines[-1] != lines[-2] or
                    not lines[-1].startswith("[(Page (") or not lines[-1].endswith(" more)]")):
                raise AssertionError((entry, i, result))
            r.count += 1


def dependent_services(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    z = "(Result (Pair zero (Refl zero)))"
    s = "(Result (Pair (succ zero) (Refl (succ zero))))"
    bad = "(BadReply (succ zero) endpoints)"
    r.check((root / "typed.metta").read_text(),
            "()", "()", s, bad, [z, z],
            "(Waiting zero (Residual unknown (type:check (missing zero) (App (Lam Nat (Id Nat (idx 0) (idx 0))) zero))))",
            "()", "()", "()", z, bad, "()",
            "(Waiting (succ zero) (Residual unknown (type:check (unknown (succ zero)) (App (Lam Nat (Id Nat (idx 0) (idx 0))) (succ zero)))))",
            "()", s, "(Result (succ zero))", bad, ["(Result zero)"] * 2)
    r.check((root / "routes.metta").read_text(),
            "()", "()", ["(Result (North (succ zero)))", "(Result (South (succ zero)))"],
            ["(Result (succ zero))"] * 2,
            "(Rejected not-convertible (type:equal (Route (succ zero)) (North (succ zero)) (South (succ zero))))",
            "(Rejected type-mismatch (type:check (North zero) (Route (succ zero))))")
    # Formation comes before asking. The handler writes a marker when invoked.
    program = """!(import! &self effects (AskFor handle Return))
        (= (trace $q) (let $_ (add-atom &self touched) True))
        !(handle trace (quote (AskFor Nat (fn i Nat Bool) Nat zero
            (fn p (Return Nat (fn i Nat Bool) Nat EXPR)))))
        !(count (reify (match &self touched yes)))"""
    r.check(program.replace("EXPR", "True"), "()",
            "(Rejected type-mismatch (type:normal (effects::AskFor Nat (Lam Nat Bool) Nat zero (Lam (effects::Return Nat (Lam Nat Bool) Nat True)))))", "0")
    r.check(program.replace("EXPR", "zero"), "()", "(Result zero)", "1")
    r.check("!(import! &self effects (Fail handle)) !(count (reify (handle unknown "
            "(quote (Fail Nat (fn i Nat Bool) Nat)))))", "()", "0")


def join_counts(r):
    # Observe a page, not just its cardinality. A second leg may select
    # candidates by a key bound in the first; equal occurrences stay separate.
    left = [("a", 3), ("b", 1), ("c", 3)]
    right = [(3, "x"), (1, "skip"), (3, "y"), (1, "keep"), (3, "x")]
    data = " ".join(f"(A {a} {k})" for a, k in left)
    data += "".join(f" (B {k} {v})" for k, v in right)
    data += "".join(f" (B {10+i} junk{i})" for i in range(44))
    query = "!(take (search (match &self (, (A $a $k) (B $k $x)) (Pair $a $x))) 20)"
    for extra, rows in [("", []), ("(ctx (Contextual 0 (B 1 via-ctx)))", [(1, "via-ctx")]),
                        ("(B $key any)", [(None, "any")])]:
        # A bag need not have insertion order. Use independent single reads
        # for encounter order, checking their contents against the source.
        source = f"{data} {extra} "
        scans = r.execute(source + "!(match &self (A $a $k) $a) " +
                          " ".join(f"!(match &self (B {k} $x) $x)" for k in (1, 3)))
        scans.check_returncode()
        names, ones, threes = [line[1:-1].split(", ") for line in scans.stdout.splitlines()]
        by_key = {1: ones, 3: threes}
        if (sorted(names) != sorted(a for a, _ in left) or
                any(sorted(values) != sorted(v for j, v in right + rows if j is None or j == k)
                    for k, values in by_key.items())):
            raise AssertionError((extra, scans.stdout))
        keys = dict(left)
        answers = [f"(Pair {a} {v})" for a in names for v in by_key[keys[a]]]
        r.check(source + query, f"(Page ({' '.join(answers)}) complete)")

    # The counted and fully enumerated forms must agree. The latter
    # crosses an extra let, so no fused count can answer it.
    rng = random.Random(1027)
    for _ in range(20):
        rows = [[(rng.randrange(4), rng.randrange(3)) for _ in range(10)] for _ in range(3)]
        data = "\n".join(f"({head} {a} {b})" for table, head in zip(rows, "ABC") for a, b in table)
        k = rng.randrange(3)
        count = sum(x == y and v == w and z == k
                    for (_, x), (y, v), (w, z) in product(*rows))
        match = f"(match &self (, (A $a $x) (B $x $v) (C $v {k})) $a)"
        r.check(f"{data}\n!(count (reify {match})) !(let $bag (reify {match}) (count $bag))",
                str(count), str(count))
    r.check("(A a 1) (A a 1) (B 1 b) (B 1 b) "
            "!(count (reify (match &self (, (A a $n) (B $n b)) $n)))", "4")
    r.check("(A a $x) (B 1 b) (B 2 b) "
            "!(count (reify (match &self (, (A a $n) (B $n b)) $n)))", "2")
    r.check("(= (count-a $x) (count (reify (match &self (A $x $y) $y)))) "
            "(A a 1) !(count-a a) !(add-atom &self (A a 2)) !(count-a a)", "1", "()", "2")


def superposition(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "recheck.metta").read_text(), "()", "Accepted", "Rejected", "()", "Rejected")
    r.check((root / "superposition.metta").read_text(),
            "()", "0", "()", "()", "Accepted", "(Second complete Accepted)",
            "(Page () complete)", "()", "Accepted", "()", "Rejected", "()", "Rejected")
    r.check((root / "proof_policy.metta").read_text(),
            "()", "()", "()", "()", "dfs", "(Checked Accepted more)", "1", "(Page () complete)")
    base = """!(import-as! &self superposition sp)
(= (order) (quote ((q 2) (f 1) (g 1) (a 0) (b 0))))
(Equation orient (f $x) (g $x))
(Neg root (q (f a) (f a)))
(Pos finish (q (g a) (g a)))"""
    valid = ("(Close (Start Pos finish (q (g a) (g a))) "
             "(Rewrite (Rewrite (Start Neg root (q (f a) (f a))) orient forward (1) "
             "(f a) (g a) (q (g a) (f a))) orient forward (2) (f a) (g a) (q (g a) (g a))))")
    incorrect = [valid.replace("forward", "backward", 1), valid.replace("(2)", "(1)"),
                 valid.replace("(1)", "()"), valid.replace("(2)", "(1 1)"),
                 valid.replace("(f a) (g a)", "(f a) (g b)", 1), valid.replace("(2)", "(0)"),
                 valid.replace("(2)", "(-1)"), valid.replace("Neg root", "Pos root"),
                 valid.replace("orient", "different", 1), valid.replace("(2)", "2"), "(Close nope nope)"]
    damaged = [valid.replace("finish", "$unknown"), valid.replace("(2)", "$where")]
    docs = [f"!(sp:verify &self (order) (quote {p}))" for p in [valid, *incorrect, *damaged]]
    r.check("\n".join([base, *docs]), "()", "Accepted",
            *["Rejected"] * len(incorrect), *["Malformed"] * len(damaged))
    # Search has no access to the expected position/substitution packet.
    r.check(base + """
        !(let (Derived $next (Rewrite $prior $law $dir $where $from $to $next2))
            (sp:discover &self (order) (Start Neg root (q (f a) (f a))) (q (f a) (f a)))
            (Found $where $dir $from $to $next))
        !(count (reify (sp:positions (quote (q $x)))))
        !(count (reify (sp:discover &self (order) no-parent (q b b))))
        !(count (reify (sp:search &self (order) sp:keep)))""", "()",
            ["(Found (1) forward (f a) (g a) (q (g a) (f a)))",
             "(Found (2) forward (f a) (g a) (q (f a) (g a)))"], "0", "0", "2")


def trinity(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "trinity.metta").read_text(),
            "10", "0", ["b", "b", "c"], "3", "()", "(Page (4 5 6) more)",
            "(Page (7 8 9 10) more)",
            "(Reading (Page ((Cons c (Cons b (Cons a Nil)))) complete) "
            "(Page ((Cons c (Cons b (Cons a Nil)))) complete) "
            "(Frontier 1 0 0 fifo 94) (Frontier 1 0 0 fifo 48))")
    code = (root / "trinity.metta").read_text()
    bits = code.split("!(bits")[0]
    ns = [0, 1, 2, 3, 5, 16, 511, 512, 513, 2**31 - 1, 2**31]
    r.check(bits + "\n".join(f"!(bits {n})" for n in ns), *[str(max(0, n.bit_length()-1)) for n in ns])
    reverse = code[code.index("(= (append "):code.index("!(compare-reversals")]
    examples = []
    for n in range(13):
        def cons(xs):
            t = "Nil"
            for x in xs:
                t = f"(Cons {x} {t})"
            return t
        reverse += f"!(compare-reversals {cons(reversed(range(n)))})\n"
        page = f"(Page ({cons(range(n))}) complete)"
        plain = 13 + 16 * n + 11 * n * (n - 1) // 2
        onto = 15 + 11 * n
        examples.append(f"(Reading {page} {page} (Frontier 1 0 0 fifo {plain}) "
                        f"(Frontier 1 0 0 fifo {onto}))")
    r.check(reverse, *examples)

    expected = "(lists::cons Nat (succ zero) (lists::cons Nat zero (lists::nil Nat)))"
    answer = f"(Normal (lists::List Nat) {expected})"
    r.check((root / "reversal.metta").read_text(), "()", answer, answer,
            f"(Normal (Id (lists::List Nat) {expected} {expected}) (Refl {expected}))",
            "(Intensional not-convertible)")

    res = r.execute((root / "append.metta").read_text())
    lines = res.stdout.splitlines()
    value = "(cons Bool True (cons Bool False (nil Bool)))"
    if (res.returncode or len(lines) != 5 or not lines[0].startswith("[(Typed (Pi (Sort 0)") or
            lines[1] != "[(Normal (List Nat) (cons Nat zero (cons Nat (succ zero) (nil Nat))))]" or
            not lines[2].startswith("[(Checked (Pi (Sort 0) (Pi (List (idx 0)) (Id ") or
            lines[3] != f"[(Normal (Id (List Bool) {value} {value}) (Refl {value}))]" or
            lines[4] != "[(NotByReflexivity endpoints)]"):
        raise AssertionError(res)
    r.count += 5
    power = (root / "powerset.metta").read_text()
    opposite = power.replace("(App (App In (App Power N)) (App U N))",
                             "(App (App In (App U N)) (App Power N))")
    for goal, status in [(power, "[(Checked (Pi (Sort 1)"), (opposite, "[(Rejected type-mismatch")]:
        result = r.execute(goal)
        if result.returncode or not result.stdout.startswith(status):
            raise AssertionError(result)
        r.count += 1
    r.check("(: circular (Definition Nat (Ref circular))) !(type:infer (Ref circular))",
            "(UnresolvedSignature circular unknown-definition)")
    r.check("(: n (Definition Nat True)) !(type:normal (Ref n))",
            "(InvalidSignature n type-mismatch)")
    r.check("(= (n) zero) (: n (Definition Nat (succ zero))) !(n) !(type:normal (Ref n)) "
            "!(type:elaborate (Ref n))", "zero", "(Normal Nat (succ zero))", "(Elaborated Nat (Ann Nat (succ zero)))")
    r.check("(: bad (Definition Nat (add-atom &self bad))) !(type:infer (Ref bad)) "
            "!(count (reify (match &self bad yes)))",
            "(UnresolvedSignature bad unknown)", "0")


def streams(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    def numeral(n):
        return "(succ " * n + "zero" + ")" * n

    def page(first, past):
        return "(Page (" + " ".join(numeral(i) for i in range(first, past)) + ") more)"

    r.check((root / "streams.metta").read_text(),
            "()", "()", "(Typed (stream::Stream Nat))",
            "(Normal (Sigma Nat (stream::Stream Nat)) (Pair zero (stream::Unfold Nat Nat (succ zero) (Lam (Pair (idx 0) (succ (idx 0)))))))",
            "()", page(0, 3), page(3, 5), *["(Page (True True True) more)"] * 2,
            "(Rejected not-convertible (type:equal (stream::Stream Bool) (Ref still) (Ref alternating-state)))",
            "(Open 1)", "(Cycle 0 2)", "(Open 5)", "(Open 1)", "(Different 1 True False)")
    r.check("""!(import! &self stream (Unfold))
        !(type:infer (Unfold Bool Nat zero (fn n (Pair True False))))
        !(count (reify (match &self fabricated yes)))""",
        "()", "(Rejected type-mismatch (type:infer (stream::Unfold Bool Nat zero (Lam (Pair True False)))))", "0")


def coherent(r):
    # Independent reference: sum amplitudes by record, form the doubled
    # real matrix directly, and use all principal minors, not elimination.
    from itertools import combinations, permutations
    from math import prod
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "coherence.metta").read_text(),
            "()", "(Ratio 18 25)", "(Ratio 36 25)", "Admissible", "(Excess 0 -11)",
            "(CoupledZero 0)", "(Excess 2 -14175)", "Admissible", "Admissible",
            "(Ratio 0 25)", "Admissible", "Malformed")

    def minor(m, group):
        total = 0
        for perm in permutations(group):
            inversions = sum(a > b for a, b in combinations(perm, 2))
            total += (-1)**inversions * prod(m[i][j] for i, j in zip(group, perm))
        return total

    def reference(paths, d):
        columns = []
        for column in paths:
            values = Counter()
            for _, output, record, a, b in column:
                values[output, record, 0] += a
                values[output, record, 1] += b
            columns.append(values)
        columns += [Counter({(out, rec, 1 - bit): (-v if bit else v)
                            for (out, rec, bit), v in x.items()}) for x in columns]
        matrix = tuple(tuple(d*d*(i == j) - sum(v*b[k] for k, v in a.items())
                             for j, b in enumerate(columns)) for i, a in enumerate(columns))
        ok = all(minor(matrix, g) >= 0 for s in range(1, len(matrix)+1)
                 for g in combinations(range(len(matrix)), s))
        return sexp(matrix), ("Good" if ok else "Bad")

    rng = random.Random(73041)
    header = """!(import-as! &self coherence qc)
    (= (as-verdict $x) (case $x
      ((Admissible Good) ((Excess $i $v) Bad) ((CoupledZero $j) Bad) ($unknown Unknown))))
    """
    for n in (1, 2, 3):
        for _ in range(10):
            columns = tuple(tuple(("Path", rng.choice(("x", "y")), rng.choice(("a", "b")),
                                   rng.randint(-3, 3), rng.randint(-3, 3))
                                  for _ in range(rng.randint(1, 3))) for _ in range(n))
            d = rng.randint(1, 7)
            args = f"{d} (quote {sexp(columns)})"
            r.check(header + f"!(qc:margin {args}) !(as-verdict (qc:check {args}))",
                    "()", *reference(columns, d))
    r.check(header + """
        !(qc:check 0 (quote (())))
        !(qc:check 3 (quote ()))
        !(qc:check 3 (quote (((Path out a 1/2 0)))))
        !(qc:check 3 (quote (((Path out a $x 0)))))
        !(qc:check 3 (quote (((Path out 2 0 0)))))
        !(qc:check 3 (quote (((Path out a 1)))))
        !(qc:check 9007199254740992 (quote (((Path out a 9007199254740993 0)))))
        """, "()", *["Malformed"] * 6, "(Excess 0 -18014398509481985)")


def charts(r):
    from fractions import Fraction as Q
    from itertools import combinations_with_replacement
    r.check((Path(__file__).resolve().parents[2] / "examples/relay/charts.metta").read_text(),
            "()", "(Inconsistent 0 -1/5)", "(Models 0 1/4)",
            "(Law 1/4 0 0 1/4 0 1/4 1/4 0)",
            "(Law 1/8 1/8 1/8 1/8 1/8 1/8 1/8 1/8)",
            "(Comparison (Observed 1/2) (AssumingScreening 1/2))", "(Screened 1/2)",
            "(Comparison (Observed 4/5) (AssumingScreening 17/25))", "Disagree",
            "InvalidPair", "(Outside 0 1/4)", "ImpossibleCondition")

    # Enumerate four exchangeable tickets directly. For a fixed collection
    # of pair counts, classify every extension by its all-true count.
    worlds = tuple(product((0, 1), repeat=3))
    laws = {}
    for draws in combinations_with_replacement(worlds, 4):
        def prob(*keys):
            return Q(sum(all(w[i] for i in keys) for w in draws), len(draws))
        key = (prob(0), prob(1), prob(2), prob(0, 1), prob(0, 2), prob(1, 2))
        laws.setdefault(key, {})[prob(0, 1, 2)] = tuple(Q(draws.count(w), 4) for w in worlds)
    def expectation(counts):
        def prob(*keys):
            return sum(p for p, world in zip(counts, worlds)
                       if all(world[i] == v for i, v in keys))
        a = prob((0, 1))
        if not a:
            return "ImpossibleCondition"
        screened, predicted = True, 0
        for bit in (0, 1):
            b = (1, bit)
            if prob(b):
                x = prob((0, 1), b)
                rate = prob(b, (2, 1)) / prob(b)
                predicted += (x/a) * rate
                if x and prob((0, 1), b, (2, 1)) / x != rate:
                    screened = False
        actual = prob((0, 1), (2, 1)) / a
        if screened:
            return f"(Screened {actual})"
        return f"(Comparison (Observed {actual}) (AssumingScreening {predicted}))"

    prefix = "!(import-as! &self probability dm)\n"
    source, outputs = prefix, ["()"]
    for (a, b, c, x, y, z), fibre in laws.items():
        arg = f"(Charts (AB {a} {b} {x}) (AC {a} {c} {y}) (BC {b} {c} {z}))"
        source += f"!(dm:join {arg})\n"
        outputs.append(f"(Models {min(fibre)} {max(fibre)})")
        for t, weights in fibre.items():
            source += f"!(dm:law {arg} {t}) !(dm:infer {arg} {t})\n"
            outputs.extend([sexp(("Law", *weights)), expectation(weights)])
        if len(outputs) >= 48:
            r.check(source, *outputs)
            source, outputs = prefix, ["()"]
    if len(outputs) > 1:
        r.check(source, *outputs)


def lotteries(r):
    from fractions import Fraction as Q
    from itertools import accumulate
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "lottery.metta").read_text(),
            "()", "()", "(NeedBits ((Bid blue 2/5) (Bid green 1/5)) 3/8 33/80)",
            "(Chosen 1 green ())", "()", "(Chosen 0 blue (1))", "(Chosen 1 shared (1 0 0))",
            "(Chosen 1 blue ())", "Quiescent", "Invalid", "()", "()", "()", "()",
            "((Seen blue))", "revoked", "revoked", "(Chosen 0 green ())",
            "(Committed ((Seen green)))", "((Seen green))")

    prefix = "!(import! &self race)\n"
    bids = "((Bid x 1) (Bid y 1))"
    r.check(prefix + f"""
        !(race:draw {bids} (quote (2)))
        !(race:draw (quote ((Bid x 0.1))) ())
        !(race:resume (quote (NeedBits {bids} -1 1)) ())
        !(race:resume (quote (NeedBits {bids} 0 3)) ())
        !(race:resume (quote (NeedBits {bids} 1 1)) ())
        !(race:resume (quote (Chosen 1 y ())) ())
        !(race:draw (quote ((Bid x 0) broken)) ())
        !(race:draw (quote ((Bid y 0))) ())
        """, "()", *["Invalid"] * 7, "Quiescent")

    # For every finite bit string, try increasing dyadic resolutions
    # directly against the absolute bin endpoints. Retain unused suffix.
    for weights in ((2, 1), (0, 3, 5, 0), (Q(1, 3), Q(1, 5), Q(1, 7))):
        source, expected = prefix, ["()"]
        edges = tuple(accumulate(weights, initial=0))
        bids = sexp(tuple(("Bid", "x", w) for w in weights))
        for full in product((0, 1), repeat=5):
            k = 0
            for n in range(6):
                lo, hi = (v * Q(edges[-1], 2**n) for v in (k, k+1))
                found = [i for i in range(len(weights)) if edges[i] <= lo and hi <= edges[i+1]]
                if found:
                    answer = sexp(("Chosen", found[0], "x", full[n:]))
                    break
                if n == 5:
                    answer = f"(NeedBits {bids} {lo} {hi})"
                    break
                k = k*2 + full[n]
            source += f"!(race:draw {bids} (quote {sexp(full)}))\n"
            expected.append(answer)
            if not any(edges[i] <= Q(edges[-1], 2)*full[0]
                       and Q(edges[-1], 2)*(full[0]+1) <= edges[i+1]
                       for i in range(len(weights))):
                source += (f"!(race:resume (race:draw {bids} (quote ({full[0]}))) "
                           f"(quote {sexp(full[1:])}))\n")
                expected.append(answer)
        r.check(source, *expected)


def journals(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    ok = ("(Journal ((Saw zero (Refl zero)) direction::Left (Saw (succ zero) (Refl (succ zero)))) "
          "(Result zero))")
    failed = "(Journal ((Saw zero (Refl zero)) direction::Right) Failed)"
    r.check((root / "journal.metta").read_text(), "()", "()", "()", [ok, failed], "(Replayed (Result zero))",
            "(ChangedRequest (succ zero) zero)", "(ChangedOutcome (BadReply (succ zero) endpoints))",
            "(MissingAnswer (succ zero))", "(Replayed Failed)")
    r.check("""!(import! &self effects (AskFor Return))
!(import! &self history)
        (= (same $q) (amb $q $q))
        (= (query) (quote (AskFor Nat (fn i Nat Nat) Nat zero
                           (fn n (Return Nat (fn i Nat Nat) Nat n)))))
        !(history:record same (query))
        !(history:replay (query) (quote (Journal ((Saw zero zero) Left) (Result zero))))
        !(history:replay (query) (quote (Journal ((Saw zero $x)) (Result zero))))
        !(history:replay (query) (quote (Journal ((Saw zero (succ zero))) (Result (succ zero)))))
        !(history:replay (query) (quote (Journal (Right) Failed)))
        !(history:replay (query) (quote (Journal ((Saw zero True)) (Result zero))))
        """, "()", "()", ["(Journal ((Saw zero zero)) (Result zero))"] * 2,
            "TrailingEvents", "Malformed", "(Replayed (Result (succ zero)))",
            "WrongEvent", "(ChangedOutcome (BadReply zero type-mismatch))")


def causal(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"

    def graph(*rows):
        def event(i, parents, tag):
            return ("Event", i, parents, tag)
        return sexp(("History", *(event(i, *row) for i, row in enumerate(rows, 1))))

    start = "(Initial ((Waiting visitor)))"
    before = [((), start), ((1,), "(Granted Rule)"), ((1,), "(Granted Rule)"),
              ((1, 2), "(Proposed ((Saw visitor blue)))"),
              ((1, 3), "(Proposed ((Saw visitor green)))")]
    result = "(Committed ((Saw visitor green)))"
    after = before + [((2,), "Revoked"), ((1, 4, 6), "(Refused revoked)"), ((1, 5), result),
                      ((8,), "(Refused spent)"), ((8, 3), "(NoProposal no-match)")]
    r.check((root / "causes.metta").read_text(), *(["()"]*5), graph(*before),
            "revoked", "revoked", result, "spent", "no-match", graph(*after),
            "((Saw visitor green))", graph(((), "(Initial ((Saw visitor green)))")))
    r.check("!(import! &self history)\n" + (root / "causes.metta").read_text().split(
        "!(world:history &hall)")[0] + """
        !(history:past (world:history &hall) 5)
        !(history:past (world:history &hall) 0)
        !(history:past (world:history &hall) 6)
        !(history:past (quote (History (Event 1 () a) (Event 2 (3) b))) 1)
        !(world:history (world:new ()))
        """, *(["()"]*6), "(1 3 5)", "UnknownEvent", "UnknownEvent", "InvalidParents", "not-recording")

    state = "((Cross lit dark) (Cross dark lit) (Face lit))"
    trace = graph(((), f"(Initial {state})"), ((1,), "(Granted Rule)"),
                  ((1, 2), "(Proposed ((Face dark)))"), ((1, 3), "(Committed ((Face dark)))"),
                  ((4, 2), "(Proposed ((Face lit)))"), ((4, 5), "(Committed ((Face lit)))"))
    r.check((root / "reentry.metta").read_text(), *["()"]*3, "(1)", "(Committed ((Face dark)))",
            "(1 2 3 4)", "(Committed ((Face lit)))", state, trace, "(1 2 3 4 5 6)", state,
            "()", "(Committed ((Face lit)))", "(1 2 3 4 5 6 7 8 9)", "InvalidParents")

    code = (root / "competing.metta").read_text().replace("world:new", "world:recorded")
    t, y = ("(Observed (Par (bag z (Done t) (Send red y))))",
            "(Observed (Par (bag z (Done y) (Send red t))))")
    born = "(Initial ((Par (bag (Get red (x. (Done x))) (Send red y) (Send red t) z))))"
    r.check(code + "\n!(world:history &hall)", *["()"]*6, t, y, f"(Committed {y})",
            "spent", "stale", "((Par (bag z (Done y) (Send red t))))",
            graph(((), born), ((1,), "(Granted Transform)"), ((1, 2), f"(Proposed {t})"),
                  ((1, 2), f"(Proposed {y})"), ((1, 4), f"(Committed {y})"),
                  ((5,), "(Refused spent)"), ((5, 3), "(Refused stale)")))

    r.check("""
      !(bind! &hall (world:recorded (quote ((Coin) (Coin)))))
      !(bind! &a (world:grant &hall (quote (Transform ((step one) (transform mark (take (Coin)) (make (Done a)))) (observe Done)))))
      !(bind! &b (world:grant &hall (quote (Transform ((step one) (transform mark (take (Coin)) (make (Done b)))) (observe Done)))))
      !(bind! &pair (Joint 4 &a &b))
      !(bind! &ticket (propose &pair))
      !(world:revoke &hall &b)
      !(commit &pair &ticket)
      !(world:facts &hall)
      !(world:history &hall)
      """, *["()"]*5, "revoked", "revoked", "((Coin) (Coin))",
            graph(((), "(Initial ((Coin) (Coin)))"), ((1,), "(Granted Transform)"),
                  ((1,), "(Granted Transform)"),
                  ((1, 2, 3), "(Proposed (Round 4 (Observed (Done a) (Done b))))"),
                  ((3,), "Revoked"), ((1, 4, 5), "(Refused revoked)")))


def methods(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "procedure.metta").read_text(),
            "()", "matches", "270", "(Executions 1 0 0 native)",
            "()", "15", "(Executions 2 0 1 native)", "()", "()", "False",
            "38", "(Executions 2 1 2 changed)", "()", "()", "True", "30",
            "(Executions 3 1 3 native)", "()", "False", ["9"] * 4, "(Executions 3 2 4 changed)")
    r.check((root / "method.metta").read_text(),
            "()", "(Closure (Env 7) (Lam (Lam (+ (idx 0) (idx 1)))))",
            "(IntegerMethod (+) (Entry 1 0 (Set 1 + (Slot 0) 7) (Return (Slot 1))))",
            "different", "11", "(Executions 1 0 0 native)", "9223372036854775814",
            "36/5", "(Executions 1 2 0 outside-word)")
    r.check("""
        !(bind! &m (method:prepare (fn x (+ (* x x) 2))))
        !(method:check (method:source &m) (method:plan &m))
        !(App &m 4000000000)
        !(method:stats &m)
        !(bind! + -)
        !(method:valid &m)
        !(&m 7)
        !((fn x (+ (* x x) 2)) 7)
        !(method:stats &m)
        """, "()", "matches", "16000000000000000002", "(Executions 0 1 0 declined)",
            "()", "False", "47", "47", "(Executions 0 2 0 changed)")
    r.check("""
        !(bind! &m (method:prepare (fn x (+ 1 x))))
        !(count (reify (&m 7)))
        !(method:stats &m)
        !(let $j (work:live (&m 9)) (take $j 1 800))
        !(method:stats &m)
        !(add-atom &self (: + (-> Number Number Number)))
        !(method:valid &m)
        !(&m 7)
        !(method:stats &m)
        """, "()", "1", "(Executions 0 0 0 prepared)", "(Page (10) complete)",
            "(Executions 0 1 0 observable-steps)", "()", "False", "8", "(Executions 0 2 1 changed)")
    r.check("""
        (= (inner $x) $x)
        !(bind! &m (method:prepare (fn x (inner (+ x 1)))))
        !(App &m 7)
        !(add-atom &self (: Operand (AbtSignature inner (Fields arg) Bind0)))
        !(add-atom &self (: (Strategy inner) (seq)))
        !(method:valid &m)
        !(&m 7)
        !((fn x (inner (+ x 1))) 7)
        !(method:stats &m)
        """, "()", "8", "()", "()", "False", "(+ 7 1)", "(+ 7 1)", "(Executions 1 1 1 changed)")
    r.check("""
        !(bind! &f (method:prepare (fn x (amb x x))))
        !(method:plan &f)
        !(App &f 8)
        !(method:stats &f)
        """, "()", "outside-fragment", ["8"]*2, "(Executions 0 1 0 general)")

    import operator
    rng = random.Random(949403)
    cmp = {"<": operator.lt, "<=": operator.le, ">": operator.gt,
           ">=": operator.ge, "==": operator.eq}
    ops = {"+": operator.add, "-": operator.sub, "*": operator.mul}

    def term(depth):
        if not depth:
            return rng.choice((rng.randint(-5, 5), "$x", "$y"))
        return rng.choice(list(ops)), term(depth-1), term(depth-1)

    def ev(t, x, y):
        if isinstance(t, tuple):
            op, a, b = t
            return ops[op](ev(a, x, y), ev(b, x, y))
        return x if t == "$x" else y if t == "$y" else t

    for batch in range(5):
        code, expect = [], []
        for i in range(8):
            # Two non-tail calls, nonlinear uses of locals, both branches.
            test = rng.choice(list(cmp))
            positive, other = term(2), term(2)
            offset = rng.randint(-7, 7)
            h, g = f"&m{i}", f"feature-{i}"
            code.append(f"(= ({g} $x $y) (if ({test} $x $y) {sexp(positive)} {sexp(other)}))")
            code.append(f"!(bind! {h} (method:prepare (fn x (+ ({g} x {offset}) ({g} {offset} x)))))")
            expect.append("()")

            def one(x, y):
                return ev(positive if cmp[test](x, y) else other, x, y)

            for n in (offset-1, offset, offset+1, 0, rng.randint(-20, 20)):
                code.extend([f"!({h} {n})", f"!(+ ({g} {n} {offset}) ({g} {offset} {n}))"])
                expect.extend([str(one(n, offset) + one(offset, n))]*2)
            code.append(f"!(method:stats {h})")
            expect.append("(Executions 5 0 0 native)")
        r.check("\n".join(code), *expect)


def learned_map(r):
    source = (Path(__file__).resolve().parents[2] /
              "examples/relay/observations/learned_map.metta").read_text()
    common = (
        "(Pruning (UntypedBuilt 36) (TypedBuilt 5) (UntypedChecked 5) (TypedChecked 5) "
        "(SameAdmitted True) (HeterogeneousAdmitted True))",
        "(Incompatible (CrossType (Rejected type-mismatch)) (ListOp (Rejected type-mismatch)))",
        "(Ambiguous (Recorded 1) (Live (obs-1)) (Count 2) (Survivors ((Map (Then step step)) "
        "(Map (Then twice step)))) (ChosenProbe (Probe (2) ((4) (5)))) "
        "(ShortPool NoDistinguishingProbe))",
    )
    revision = (
        "(Revision (AfterWithdraw (Withdrew 1) (Live (obs-1)) (Withdrawn (obs-2)) "
        "(Count 2) (Prediction Underdetermined) (RestoredAmbiguity True) (ChosenProbe (Probe (2) ((4) (5))))) "
        "(Contradiction (Recorded 1) (Live (obs-1 obs-3)) (Prediction Inconsistent) (Count 0)) "
        "(Recovered (Withdrew 1) (Live (obs-1)) (Withdrawn (obs-2 obs-3)) (Count 2) (RestoredAmbiguity True)))"
    )
    # Keep the vocabulary, probe choices and withheld inputs fixed.
    # One different answer must change the program and its predictions.
    for answer, first, held in ((5, "twice", "(1 7 9)"), (4, "step", "(2 5 6)"),
                                (9, None, "Inconsistent")):
        code = source.replace("(Obs (2) (5))", f"(Obs (2) ({answer}))")
        decision = ("(Distinguished (Recorded 1) (MatchesProbe True) (Live (obs-1 obs-2)) "
                    f"(AfterNarrow NoDistinguishingProbe) (Learned (Map (Then {first} step))) "
                    "(TypeCheck Checked) (FusionLaw Checked))") if first else "(Unresolved 0)"
        empty = "()" if first else "Inconsistent"
        test = f"(HeldOut (TrainingLive (obs-1 obs-2)) (Empty () {empty}) (Three (0 3 4) {held}))"
        r.check(code, *common, decision, test, revision, args=("--quiet",))
        if answer == 5:
            indented = r.execute(code, "--print-syntax", "indent")
            indented.check_returncode()
            r.check(indented.stdout, *common, decision, test, revision, args=("--syntax", "indent", "--quiet"))
            # Compare every admitted map, including the path through Direction.
            # The right fusion proof at a different target must fail.
            r.check(code + """
                !(map-atom &typed-checked $c (run-candidate $c (0 1 2 3)))
                !(choose-probe &obs &ambiguous (quote ((1) (1 1) (0) (2))))
                !(let (VectorPlan $a $b $pipeline $target $proof)
                       (vmap:plan Nat Nat Nat (quote (Ref twice)) (quote (Ref step)))
                   (check-tag (vmap:judge (VectorPlan $a $b $pipeline (car-atom &ambiguous) $proof))))
            """, *common, decision, test, revision,
                    "((0 1 0 1) (2 3 4 5) (1 3 5 7) (2 4 6 8) (0 4 8 12))",
                    "(Probe (0) ((2) (1)))",
                    "(Rejected type-mismatch)", args=("--quiet",))

    # A different initial observation changes which probe can separate
    # the programs. The selected composition goes through Direction.
    parity = source.replace("(Obs (1) (3))", "(Obs (0) (0))").replace("(Obs (2) (5))", "(Obs (1) (1))")
    r.check(parity, *common[:2],
            "(Ambiguous (Recorded 1) (Live (obs-1)) (Count 2) (Survivors ((Map (Then parity bit-nat)) "
            "(Map (Then twice twice)))) (ChosenProbe (Probe (1) ((1) (4)))) (ShortPool (Probe (1) ((1) (4)))))",
            "(Distinguished (Recorded 1) (MatchesProbe True) (Live (obs-1 obs-2)) "
            "(AfterNarrow NoDistinguishingProbe) (Learned (Map (Then parity bit-nat))) "
            "(TypeCheck Checked) (FusionLaw Checked))",
            "(HeldOut (TrainingLive (obs-1 obs-2)) (Empty () ()) (Three (0 3 4) (0 1 0)))",
            revision.replace("(Probe (2) ((4) (5)))", "(Probe (1) ((1) (4)))"), args=("--quiet",))


def learning(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "learner.metta").read_text(),
            *["()"]*5, "(Answers (34))",
            "(Counterexample 8 34 35 (Observations (1 1 2 3 5 8 13 21 35)))",
            "(Candidate (1 1 2 3 5 8 13 21) (Recurrence (1 1) (0 1 1)))",
            "()", "1346269", "(Executions 1 0 0 native)", "(Answers (89))",
            "(Candidate (1 1 2 3 5 8 13 21 34) (Recurrence (1 1) (0 1 1)))",
            "(Personal 8)", "(Answers (34))", "34", "(Refused Different)", "Unresolved",
            "(Recurrence (32) (0 1/2))", "Fits", "Fits", "(1)", "(2)")
    r.check("""
        !(import! &self learn)
        !(learn:discover (quote (1 2.0 3)) 2)
        !(learn:discover (quote (1 2 3)) -1)
        !(learn:fit (quote (1 1 1)) 1)
        !(learn:check (quote (Recurrence (1 1) (0 1))) (quote (1 1 2)))
        !(learn:discover (quote ()) 0)
        !(learn:check (quote (Recurrence (1 2) (0 1 1))) (quote (1 2)))
        """, "()", "Malformed", "Malformed", "RankDeficient", "Malformed", "Unresolved", "Insufficient")

    # Generate independent recurrences, allowing repeated observations and
    # zero coefficients. Reversed registers or variable capture change answers.
    rng = random.Random(51170)
    for k in range(6):
        for _ in range(3):
            xs = [rng.randint(-5, 5) for _ in range(k)]
            cs = [rng.randint(-2, 2) for _ in range(k+1)]
            rule = sexp(("Recurrence", tuple(xs), tuple(cs)))
            for i in range(20-k):
                xs.append(cs[0]+sum(c*x for c, x in zip(cs[1:], xs[i:])))
            prefix = sexp(tuple(xs[:16]))
            r.check(f"""
                !(import! &self learn)
                !(import! &self skill)
                !(bind! &h (skill:admit (quote (Candidate {prefix} {rule}))))
                !(skill:query &h 19)
                !(bind! &proc (skill:prepare &h))
                !(skill:apply &proc 19)
                !(learn:forecast (quote {rule}) (quote {prefix}) 4)
                """, "()", "()", "()", f"(Answers ({xs[19]}))", "()", str(xs[19]), sexp(tuple(xs[16:])))


def consent(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    result = "((At Ari north quiet (rest explore) (cold)) (At Bea south together (reflect talk visit) ()))"
    r.check((root / "consent.metta").read_text(),
            "()", "(Signal True True 2)", "(Signal False True 2)", "(Signal False False 1)",
            "Eligible", "LostSubject", "ChangedValue", *["()"]*7, "NotAuthorized",
            "(Committed ((Agree Ari)))", "NotAuthorized", "(Committed ((Agree Bea)))", "()",
            result, "(Committed ((Decline Bea)))", "stale", "NotAuthorized",
            "((At Bea south together (reflect talk) (loneliness)) "
            "(At Ari north quiet (rest explore) (noise cold)) (Waiting) (Agree Ari) (Decline Bea))",
            "()", "()", "(Committed ((Agree Ari)))", "NoOpportunity", "(Committed ((Agree Bea)))",
            f"(Committed {result})", "NoOpportunity", result, "unauthorized")
    r.check("""
        !(import! &self care)
        (= (old) (quote (At Ari north quiet (rest explore) (noise cold))))
        (= (ok) (quote (At Ari north quiet (rest explore) ())))
        !(care:observe (quote (Page () paused)))
        !(care:assess ((Change (old) (quote (At Ari north quiet (rest) ())))))
        !(care:assess ((Change (old) (quote (At Ari south quiet (rest explore) ())))))
        !(care:assess ((Change (old) (quote (At Ari north quiet (rest explore) (new))))))
        !(care:assess ((Change (old) (old))))
        !(care:assess ((Change (old) (ok)) (Change (old) (ok))))
        !(care:start ((Change (old) Gone)) ())
        !(care:start ((Change (old) (quote (At Ari north quiet (rest explore) ($hole))))) ())
        !(let (Mailbox $k $a) (mail:new) (let $_ (bind! &key $k) (bind! &address $a)))
        !(bind! &trial (care:start ((Change (old) (ok))) ((To Ari &address))))
        !(care:reply &key (care:invite &trial Ari) No ((Change (old) (ok))))
        !(care:reply &key (care:invite &trial Ari) Yes ((Change (old) (ok))))
        !(care:inspect-offer (care:delegate-of &trial))
        """, "()", "Unknown", "LostChoice", "LostSubject", "NewProblem", "NoRepair",
            "DuplicateSubject", "(Refused LostSubject)", "(Refused Malformed)", "()", "()",
            "(Committed ((Decline Ari)))", "NoOpportunity", "NotAuthorized")
    setup = (root / "consent.metta").read_text().split("!(care:inspect-offer")[0]
    r.check(setup + """
        !(let (Session $w $g $cs) &trial (world:grant $w (quote (Rule () (Agree Bea)))))
        !(let (Session $w $g $cs) &trial (let (Card $i $yes $no $back) &b (world:revoke $w $back)))
        !(care:reply &ari-key &b Yes (changes))
        !(care:reply &bea-mail &b Yes (changes))
        !(care:reply &bea-key &b Yes ())
        !(let (Card $i $yes $no $withdraw) &b
           (care:reply &bea-key (Card $i $no $yes $withdraw) No (changes)))
        !(care:reply &ari-key &a Yes (changes))
        !(care:issue &d)
        !(care:reply &bea-key &b Yes (changes))
        !(care:reply &bea-key &b Withdraw (changes))
        !(care:issue &d)
        !(care:start (changes) ((To Bea &ari-mail) (To Ari &ari-mail)))
    """, "()", "(Signal True True 2)", "(Signal False True 2)", "(Signal False False 1)",
            "Eligible", "LostSubject", "ChangedValue", *["()"]*7, "sealed", "sealed",
            *["unauthorized"]*4, "(Committed ((Agree Ari)))", "NoOpportunity",
            "(Committed ((Agree Bea)))", "(Committed ((Decline Bea)))",
            "NoOpportunity", "(Refused InvalidRoster)")


def contextual_closures(r):
    r.check("""
        !(unify (fn x (ctx $p x)) (fn y (g y)) (fn x (ctx $p x)) bad)
        !(unify (fn x (ctx $p x)) (fn y (g y)) (App (fn x (ctx $p x)) 5) bad)
        !(unify (fn x (fn y (ctx $f x y))) (fn a (fn b (pair b a))) (App (App (fn x (fn y (ctx $f x y))) 1) 2) bad)
        """, "(Closure (Env (Contextual 1 (lam (g (idx 0))))) (Lam (Lam (ctx (idx 1) (idx 0)))))",
            "(g 5)", "(pair 2 1)")
    r.check("!(quote (ctx wrong z))", "(Error (ctx wrong z) ContextualArityRefused)")
    bad = r.execute("!(unify (fn x (ctx $p x)) (fn y (g y)) (App (fn x (ctx $p x x)) 5) bad)")
    if bad.returncode or not bad.stdout.strip().endswith(" ContextualArityRefused)]"):
        raise AssertionError((bad.returncode, bad.stdout, bad.stderr))
    r.count += 1


def scoped_patterns(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    def fitted(key):
        return f"(Fitted (Contextual 0 (Lam (Pair ({key} (idx 0)) ({key} (idx 0))))) " \
               f"((Contextual 1 (lam ({key} (idx 0))))))"
    r.check((root / "abstraction.metta").read_text(),
            "()", "((Needs Run (0)))", fitted("f"), fitted("g"), "True", "True", "False", "True",
            "((Needs Run ()) (Needs Syntax ()))", "((Needs Run (0)))",
            "(Contextual 0 (Lam (Pair (q (idx 0)) (q (idx 0)))))", "WrongArguments", "True",
            "False", "NotClosed")
    r.check((root / "distill.metta").read_text(), "()", "(Keep 204 461)",
            "((Needs Run ()))", "(Share 4146 1184)", "True")
    r.check("""
        !(str:byte-length "dé")
        !(str:codepoint-count "dé")
        !(str:concat "hello" " Relay")
        !(str:byte-length 3)
        !(integer:bit-length 18446744073709551616)
        !(float:sqrt 25.0)
        !(str:symbol->string red)
        !(str:string->symbol "hello")
        """, "3", "2", '"hello Relay"', '(Refused "expected text argument" ())',
            "65", "5.0", '"red"', "hello")
    r.check("""
        !(scope:view (quote (Contextual 0 (fn x Nat (Pair x zero)))))
        !(scope:view (quote (Contextual 0 (Pi x Nat (Id Nat x x)))))
        !(let $q (quote (Contextual 0 (fn x Nat (Pair x zero)))) (scope:make $q (scope:view $q)))
        !(let* (($q (quote (Contextual 0 (Pi x Nat (Id Nat x x)))))
                ((Children ($pi $dom $range)) (scope:view $q)))
           (scope:make $q (Children ($pi $range $dom))))
        !(scope:view (quote (Contextual 1 (lam (idx 0)))))
        !(scope:make (quote (Contextual 1 (lam z))) (Bound 1))
        """, " ".join(["(Children ((Contextual 0 Lam) (Contextual 0 Nat)",
                        "(Contextual 1 (lam (Pair (idx 0) zero)))))"]),
            "(Children ((Contextual 0 Pi) (Contextual 0 Nat) (Contextual 1 (lam (Id Nat (idx 0) (idx 0))))))",
            "(Contextual 0 (Lam Nat (Pair (idx 0) zero)))", "InvalidScope", "(Bound 0)", "InvalidScope")


def retrieval(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "recall.metta").read_text(),
            "()", "0", "1", "1", "37/9", "(2 3)",
            "(Ranked ((Hit 0 0 dawn low) (Hit 0 2 dusk low)) (3))",
            "(Ranked ((Hit 0 4 point projected)) (3))",
            "((Read stale 0 Rejected))", "((Read stale 0 Rejected) (Read valid 3 Checked))")
    r.check((root / "perception.metta").read_text(),
            "()", "(Suggestion horizontal 1 1)", "(Suggestion vertical 1 1)",
            "(Conflict ((Hit 2 0 dash horizontal) (Hit 2 1 bar vertical)))", "(Incomplete (1 0))")

    rng = random.Random(7731)

    def point():
        return tuple(rng.randint(-6, 6) for _ in range(3))

    for _ in range(12):
        query = point()
        xs = tuple(("Item", "point", point(), i) for i in range(7))
        xs += (xs[2], xs[1], xs[3])
        hits = sorted(("Hit", sum((a-b)**2 for a, b in zip(vector, query)), i, name, label)
                      for i, (_, name, vector, label) in enumerate(xs))
        top = (0, 1, 3, 10, 11)
        code = "!(import! &self recall)\n" + "\n".join(
            f"!(recall:k {k} recall:l2 (quote {sexp(query)}) (quote {sexp(xs)}))" for k in top)
        r.check(code, "()", *(sexp(("Ranked", tuple(hits[:k]), ())) for k in top))


def proof_services(r):
    import hashlib
    import tempfile
    from select import select
    root = Path(__file__).resolve().parents[2]
    r.check((root / "examples/relay/variables.metta").read_text(),
            "(shares blue red)", "shared", "False")
    r.check((root / "examples/relay/proof_services.metta").read_text(),
            *["()"]*4, "(mm0:admitted sort wff)", "()",
            "(theorem again ((var P wff ())) (P) P)", "true",
            '(mm0:refused "REFUSED" "the proof does not conclude the statement")',
            '(mm0:error "MALFORMED" "unknown MM0 theorem")',
            '(thm () (A (A (c "=" (T "fun" (T "bool") (T "fun" (T "bool") (T "bool")))) '
            '(v "x" (T "bool"))) (v "x" (T "bool"))))',
            '(Megalodon.judgment (Megalodon.context 0 (types) (hypotheses)) '
            '(Tm.imp (Tm.named "A") (Tm.named "A")))')
    r.check("""
        !(import-as! &self mm0kernel mm0)
        !(mm0:statement (quote (Sealed mm0)))
        !(quote (P.a P:a)) !(== P.a P:a)
        !(mm0:check-mmb "tests/mm0/fixtures/hol.mmb" "tests/mm0/fixtures/hol.mm0")
        """, "()", '(mm0:error "MALFORMED" "expected a live MM0 theorem")',
            "(P.a P:a)", "False", "document-required")
    r.check("!(import-as! &self holkernel hol) !(count (reify (hol:kernel)))",
            "()", "(Error (__cetta_lib_hol_kernel standard) ReadOnlyEffect)")
    bits = root/"tests/mm0/fixtures/hol.mmb"
    spec = root/"tests/mm0/fixtures/hol.mm0"
    options = ["--relay-input", "bits", bits, "--relay-input", "spec", spec]
    r.check("""
        !(import-as! &self mm0kernel mm0)
        !(mm0:check-mmb (quote (NativeHandle "relay-document" 1)) &spec)
        !(document:info (quote (NativeHandle "relay-document" 1)))
        !(mm0:check-mmb &bits &spec)
        """, "()", "document-required", "not-document", "(mm0:verified 3 34 127)", args=options)
    with tempfile.TemporaryDirectory() as work:
        source = Path(work)/"doc"
        content = bits.read_bytes()
        source.write_bytes(content)
        symlink = Path(work)/"link"
        symlink.symlink_to(source)
        for key, path in (("bits", source), ("file", symlink), ("self", source), ("folder", work)):
            p = r.execute("!(println! bad)", *options, "--relay-input", key, path)
            if p.returncode not in (1, 2) or p.stdout:
                raise AssertionError(("unavailable grant started", p))
            r.count += 1
        # Changing the file after the first observation cannot change
        # the already supplied bytes or their identity.
        command = [r.binary, "--lang", "relay", "--repl", "--relay-input", "bits", source,
                   "--relay-input", "spec", spec]
        with subprocess.Popen(command, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as p:
            try:
                p.stdin.write("!(document:info &bits)\n")
                p.stdin.flush()
                if not select([p.stdout], [], [], 20)[0]:
                    raise AssertionError("document observation timed out")
                observed = p.stdout.readline()
                want = f'[(Document "{hashlib.sha256(content).hexdigest()}" {len(content)})]\n'
                if observed != want:
                    raise AssertionError((observed, want))
                source.write_bytes(b"broken")
                replies, diagnostics = p.communicate(
                    "!(import-as! &self mm0kernel mm0)\n!(mm0:check-mmb &bits &spec)\n:quit\n", timeout=20)
                if p.returncode or diagnostics or replies.splitlines() != ["[()]", "[(mm0:verified 3 34 127)]"]:
                    raise AssertionError((replies, diagnostics, p.returncode))
                r.count += 2
            finally:
                if p.poll() is None:
                    p.kill()


def lexical_values(r):
    # A quoted registry name remains data across a binding or a call.
    # Only the explicit run consults a binding again.
    r.check("""
        !(bind! &id z)
        (= (id $x) $x)
        (= (pack $x $y) (Pair $y $x))
        (= (loop $x) (case $x (((Node $y $y) (equal $y)) ((Node $l $r) (both $l $r)) ($v (other $v)))))
        !(App (fn x x) (quote &id))
        !(let $x (quote &id) $x)
        !(let $x (quote &future) (let $_ (bind! &future 42) $x))
        !(id (quote &id))
        !(case (quote (some &id)) (((some $x) $x)))
        !(App (App (fn x (fn y x)) (quote &id)) 1)
        !(let $x (quote &id) (run $x))
        !(pack (quote &id) (quote &future))
        !(loop (Node a a)) !(loop (Node a b)) !(loop z)
        !(id (quote &self))
    """, "()", "&id", "&id", "&future", "&id", "&id", "&id", "z",
            "(Pair &future &id)", "(equal a)", "(both a b)", "(other z)", "&self")
    r.check("""
        (= (ask $v) (let $alias $v (case $alias (((ready $v) (Pair $alias $v)) ($x (Missing $x))))))
        (= (trap $x) (let $y $free (let $free red (Pair $y $free))))
        (= (stamp $x) (let* (($a $x) ($x (tag $a)) ($a (tag $x))) (Pair $x $a)))
        (= (choose $x) (unify $y $x (let $x blue (Pair $y $x)) no))
        (= (split $x) (let* (($y $x) ($z $free)) (unify $free $y (Pair $z $y) bad)))
        !(ask (ready yes)) !(ask (gone yes)) !(stamp warm) !(choose red)
        !(let (Pair $y $red) (trap ()) (unify $y blue (Pair $y $red) bad))
        !(split red)
        """, "(Pair (ready yes) yes)", "(Missing (gone yes))",
            "(Pair (tag warm) (tag (tag warm)))", "(Pair red blue)",
            "(Pair blue red)", "(Pair red red)")


def open_values(r):
    """A value may hold variables. A name receives its part of the value,
    and a match that has to decide a variable decides it in the whole value."""
    r.check("""
        !(let ($h Nat $b) (quote (Lam Nat (f a))) (got $h $b))
        !(let ($h Nat $b) (quote (Lam Nat (f (idx 0) $z))) (no answer))
        !(let (p $x (Lam Nat $x)) (quote (p $z (Lam Nat (f a)))) (got $x))
        !(let (p $x (Lam Nat $x)) (quote (p $z (Lam Nat (f (idx 0))))) (no answer))
        !(let $u (quote (p $z $z)) (let (p a $y) $u (got $u $y)))
        !(let $u (quote (p (f $z) (f a))) (let (p $x $x) $u (got $u)))
        !(let (Lam Nat $b) (quote (Lam Nat (ctx (Contextual 1 (lam a)) (idx 0)))) (got $b))
        !(let (p (Lam Nat $b) (Contextual 1 (lam a))) (quote (p (Lam Nat (ctx $m (idx 0))) $m)) (got $b))
    """, "(got Lam (f a))", "(got (f a))", "(got (p a a) a)",
            "(got (p (f a) (f a)))", "(got a)", "(got a)")

    # The reference is first-order unification.
    rng = random.Random(60226)

    def term(depth, names):
        if not depth or rng.randrange(4) == 0:
            return rng.choice(names + ["a", "b"])
        return rng.choice((("f", term(depth - 1, names)),
                           ("p", term(depth - 1, names), term(depth - 1, names))))

    def is_name(t):
        return isinstance(t, str) and t.startswith("$")

    def solve(t, known):
        while is_name(t) and t in known:
            t = known[t]
        return tuple(solve(x, known) for x in t) if isinstance(t, tuple) else t

    def unify(left, right):
        known, pairs = {}, [(left, right)]
        while pairs:
            a, b = (solve(t, known) for t in pairs.pop())
            if a == b:
                continue
            if is_name(b):
                a, b = b, a
            if is_name(a):
                if a in re.findall(r"[^\s()]+", sexp(b)):
                    return None
                known[a] = b
            elif isinstance(a, tuple) and isinstance(b, tuple) and len(a) == len(b):
                pairs += zip(a, b)
            else:
                return None
        return known

    def renamed(text):
        order = {}
        return re.sub(r"\$[^\s()]+", lambda m: order.setdefault(m[0], f"${len(order)}"), text)

    source, want = [], []
    for i in range(400):
        data, pattern = term(3, ["$v", "$w"]), term(3, ["$x", "$y"])
        names = sorted(set(re.findall(r"\$\w", sexp(pattern))))
        answer, known = ("got", "$u", *names), unify(pattern, data)
        source.append((f"(= (take{i} {sexp(pattern)} $u) {sexp(answer)}) !(let $u (quote {sexp(data)}) (take{i} $u $u))",
                       f"!(let $u (quote {sexp(data)}) (let {sexp(pattern)} $u {sexp(answer)}))",
                       f"!(let $u (quote {sexp(data)}) (case $u (({sexp(pattern)} {sexp(answer)}))))")[i % 3])
        if known is not None:
            want.append(renamed(sexp(solve(("got", data, *names), known))))
        elif i % 3 == 0:    # a call that no equation matches stays as it is
            want.append(renamed(sexp((f"take{i}", data, data))))
    result = r.execute("\n".join(source))
    got = [renamed(answer) for line in result.stdout.splitlines() if line for answer in bag(line)]
    if result.returncode or got != want:
        raise AssertionError((next(((a, b) for a, b in zip(got, want) if a != b), (len(got), len(want))), result.stderr))
    r.count += len(source)

    # A step looks at one atom. Eight times the atoms, each with its own
    # variable, may cost at most three times as much per atom.
    def atoms(look, n):
        parts = " ".join(f"(p $x{i} 1)" for i in range(n))
        return (f"(= (second (p $a $b)) $b) !(let $l (quote ({parts})) "
                f"(foldl-atom $l 0 $s $i (+ $s {look})))")

    for look in ("(second $i)", "(let (p $a $b) $i $b)", "(case $i (((p $a $b) $b)))"):
        linear(r, lambda n: atoms(look, n), 500)

    # A list that is passed along is not read again at every step, whatever
    # its atoms bind. Joining two lists costs their length.
    def closures(n):
        return " ".join(f"(Contextual 1 (lam (f (idx 0) a{i})))" for i in range(n))

    linear(r, lambda n: "(= (walk $l $k) (if (== $l ()) $k (let ($h $t) (decons-atom $l) (walk $t (+ $k 1))))) "
           f"!(walk (quote ({closures(n)})) 0)", 250)
    linear(r, lambda n: "!(import-as! &self clauses cl) "
           f"!(- (size-atom (cl:append (range-atom 0 {n}) (range-atom 0 {n}))) {n})", 2000)


def linear(r, program, n):
    """Eight times the work costs at most twenty-four times as much."""
    def spent(n):
        costs = []
        for _ in range(3):
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            result = r.execute(program(n))
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            assert result.stdout.splitlines()[-1:] == [f"[{n}]"], (program(1), n, result)
            costs.append(after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime)
        return min(costs)

    few, many = spent(n), spent(8 * n)
    assert many <= 24 * few, (program(1), few, many)
    r.count += 1


def long_runs(r):
    # What a program can still ask for does not depend on how many calls
    # came and went in between.
    rules = """(= (idle $n) (if (== $n 0) done (unify (m $a $b) (m c d) (idle (- $n 1)) no)))
        (= (got $x) (value $x))
        (= (last $x $y $z) $z)
        (= (learn $x) (let $n (superpose (1 2)) (unify $x $n (a $n) no)))
        (= (one) (let $n (superpose (1 2)) (unify $z $n (answer $n) no)))
        (= (two) (let $n (superpose (1 2)) (unify $z (p $n $w) (answer $z) no)))
        (= (three) (let $n (superpose (1 2)) (unify (pair $z $w) (pair $n (q $z)) $w no)))
        (= (bag) (let $s (reify (p $q 1)) (let True (unify $q 5) $s)))
        (= (text $n) (quote (last (unify $q 5) (idle $n) (quote (f $q)))))
        (= (seven $x $n) (unify $x 7 (idle $n) no))
        (= (ask $n) (let $s (reify (seven $q $n)) (let $r (superpose $s) ($r $q))))
        (= (deep $n) (let $s (reify (superpose (reify (seven $q $n)))) (let $r (superpose $s) ($r $q))))"""
    for n in (0, 400):
        def later(body):
            return f"(let $done (idle {n}) {body})"

        def bind(body):
            return f"(let True (unify $x 5) {later(body)})"

        twice, pairs = "((superpose $s) (superpose $s))", [(i, j) for i in (1, 2) for j in (1, 2)]
        cases = [
            # A name of the reader inside collected answers, quoted code,
            # a closure, a mapped list and an answer still to be delivered.
            (f"(let $s (reify (superpose ((p $x 1) (p $x 2)))) {bind('(superpose $s)')})", ["(p 5 1)", "(p 5 2)"]),
            (f"(let $s (reify (reify (p $x 1))) {bind('(let $t (superpose $s) (superpose $t))')})", "(p 5 1)"),
            (f"(let $t (box (reify (p $x 1))) {bind('(let (box $s) $t (superpose $s))')})", "(p 5 1)"),
            (f"(let $c (quote (got $x)) {bind('(eval $c)')})", "(value 5)"),
            (f"(let $l (Lam (pair (idx 0) $x)) {bind('(App $l 7)')})", "(pair 7 5)"),
            (f"(let $l (Lam {later('(pair (idx 0) $x)')}) (let True (unify $x 5) (App $l 7)))", "(pair 7 5)"),
            (f"(let $l (map-atom (1 2 3) $i {later('(pair $i $x)')}) (let True (unify $x 5) $l))",
             "((pair 1 5) (pair 2 5) (pair 3 5))"),
            (f"(case (superpose (1 2)) (($n (let True (unify $x $n) {later('($x $n)')}))))", ["(1 1)", "(2 2)"]),
            (f"(let $k (kept $y) (let (kept $u) $k {later('(let True (unify $u 3) ($y $u))')}))", "(3 3)"),
            # A name whose call has returned: only the answers it left, the
            # text it wrote or the reader of the collection mention it.
            (f"(let $s (bag) {later('(superpose $s)')})", "(p 5 1)"),
            (f"(let $c (text {n}) (eval $c))", "(f 5)"),
            (f"(ask {n})", "(done 7)"),
            (f"(deep {n})", "(done 7)"),
            # What a collection learned about a name of its reader.
            (f"(let $s (reify {later('(unify $x 7 (p $x) no)')}) (let $r (superpose $s) {later('($x $r)')}))", "(7 (p 7))"),
            (f"(let $s (reify (learn $x)) {later('(let $r (superpose $s) ($r $x))')})", ["((a 1) 1)", "((a 2) 2)"]),
            (f"(let $s (reify (learn $x)) {later(twice)})", ["((a 1) (a 1))", "((a 2) (a 2))"]),
            # Names that nobody else has seen do not tie one answer to another.
            (f"(let $s (reify (one)) {later(twice)})", [f"((answer {i}) (answer {j}))" for i, j in pairs]),
            (f"(let $s (reify {later('(one)')}) {twice})", [f"((answer {i}) (answer {j}))" for i, j in pairs]),
            (f"(let $s (reify (three)) {later(twice)})", [f"((q {i}) (q {j}))" for i, j in pairs]),
            (f"(let $s (reify (two)) {later(f'(count (reify {twice}))')})", "4"),
            (f"(let $s (serialize canonical (reify (one))) {later('((index-atom $s 0) (index-atom $s 1))')})",
             "((answer 1) (answer 2))"),
        ]
        r.check(rules + "".join(f"\n!{program}" for program, _ in cases), *(expected for _, expected in cases))

    # A call leaves its names behind. Later alternatives do not pay for it.
    for step in ("(unify (m $x $y) (m c d) (got $x) no)", "(match &s (law (m c (f c)) $i) $i)",
                 "(count (reify (match &s (law (m c (f c)) $i) $i)))"):
        linear(r, lambda n: "!(bind! &s (new-space)) !(add-atom &s (law (m $x (f $y)) 1)) "
               f"(= (step) {step}) !(foldl-atom (range-atom 0 {n}) 0 $a $i (let $r (step) (+ $a 1)))", 1000)


def stages(r):
    # A same-named arithmetic equation does not get to replace a
    # higher-priority eliminator during native specialization.
    for head, args in (("Unquote", ("$q",)), ("CodeApp", ("$q", "$r"))):
        x = " ".join(["x"] * len(args))
        value = " ".join(["2"] * len(args))
        r.check(f"(= ({head} {' '.join(args)}) (+ 1 $q)) "
                f"!(bind! &m (method:prepare (fn x ({head} {x})))) "
                "!(method:stats &m) !(&m 2)", "()", "(Executions 0 0 0 general)",
                f"(Error ({head} {value}) expected-code)")
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "staging.metta").read_text(),
            "(Normal (Code (Id Nat zero zero)) "
            "(quote (App (Lam Nat (Refl (idx 0))) (App (Lam Nat (idx 0)) zero))))",
            "(Normal (Id Nat zero zero) (Refl zero))",
            "(Rejected not-convertible (type:equal (Code Nat) "
            "(quote (App (Lam Nat (idx 0)) zero)) (quote zero)))", "(Equal Nat)")
    r.check("""
        !(type:normal (App (fn x Nat (Refl (quote x))) (App (fn a Nat a) zero)))
        !(type:infer (quote (fn n Nat (quote n))))
        !(type:infer (fn n Nat (quote (fn n Nat n))))
        !(type:infer (fn p (Code Nat) (CodeApp (quote (fn n Nat (Refl n))) p)))
        !(type:normal (CodeApp (quote zero) (quote True)))
        !(type:normal (CodeApp (quote (fn n Nat n)) (quote True)))
        !(type:infer (Unquote True))
        !(Unquote (quote (add-atom &self trap)))
        !(count (reify (match &self trap ok)))
    """, "(Rejected stage-capture (type:normal (App (Lam Nat (Refl (quote (idx 0)))) "
         "(App (Lam Nat (idx 0)) zero))))",
            "(Rejected stage-capture (type:infer (quote (Lam Nat (quote (idx 0))))))",
            "(Typed (Pi Nat (Code (Pi Nat Nat))))",
            "(Typed (Pi (Code Nat) (Code (Id Nat (Unquote (idx 0)) (Unquote (idx 0))))))",
            "(Rejected not-function-code (type:normal (CodeApp (quote zero) (quote True))))",
            "(Rejected type-mismatch (type:normal (CodeApp (quote (Lam Nat (idx 0))) (quote True))))",
            "(Rejected expected-code (type:infer (Unquote True)))",
            "(Unquote (quote (add-atom &self trap)))", "0")
    # Compare emitted syntax and decoded results separately, then
    # independently check the producer's witness at the instantiated type.
    inputs, want = [], []
    for i in range(10):
        source, syntax, value = "zero", "zero", "zero"
        for k in range(i):
            body = "x" if k % 3 == 0 else "(succ x)"
            source = f"(App (fn x Nat {body}) {source})"
            syntax = f"(App (Lam Nat {body.replace('x', '(idx 0)')}) {syntax})"
            value = body.replace("x", value)
        claim = f"(Id Nat {value} {value})"
        program = f"(CodeApp (quote (fn n Nat (Refl n))) (quote {source}))"
        inputs.extend((f"!(type:normal {program})", f"!(type:normal (Unquote {program}))",
                       f"!(type:check (Unquote {program}) {claim})"))
        want.extend((f"(Normal (Code {claim}) (quote (App (Lam Nat (Refl (idx 0))) {syntax})))",
                     f"(Normal {claim} (Refl {value}))", f"(Checked {claim})"))
    r.check("\n".join(inputs), *want)


def vector_bridge(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "tuple.metta").read_text(),
            "()", "(Normal (Sort 0) (Sigma Bool (Sigma Bool vectors::End)))",
            "(Normal (Sigma Bool (Sigma Bool vectors::End)) (Pair True (Pair False vectors::end)))",
            "(Normal (vectors::Vec Bool (succ (succ zero))) "
            "(vectors::Cons Bool (succ zero) True (vectors::Cons Bool zero False (vectors::Nil Bool))))",
            "(Normal (Id (vectors::Vec Nat (succ zero)) (vectors::Cons Nat zero (succ zero) (vectors::Nil Nat)) "
            "(vectors::Cons Nat zero (succ zero) (vectors::Nil Nat))) (Refl (vectors::Cons Nat zero (succ zero) (vectors::Nil Nat))))",
            "(Normal (Id (Sigma Nat vectors::End) (Pair (succ zero) vectors::end) (Pair (succ zero) vectors::end)) "
            "(Refl (Pair (succ zero) vectors::end)))",
            "(Normal (Id vectors::End vectors::end vectors::end) (Refl vectors::end))",
            "(Rejected type-mismatch (type:infer (Ref vectors::pack-unpack Bool (succ zero) (Pair zero vectors::end))))",
            "(Rejected type-mismatch (type:infer (Ref vectors::pack-vector Nat (succ zero) (vectors::Nil Nat))))",
            "(Equal (Sort 0))",
            "(Rejected not-convertible (type:equal (Sort 0) (vectors::Vec Bool zero) (vectors::Vec Nat zero)))",
            "(Rejected not-convertible (type:equal (Sort 0) "
            "(Ref vectors::Tuple Bool (succ zero)) (Ref vectors::Tuple Nat (succ zero))))")
    nat = "(: Nat (Inductive 0 (Sort 0) (Constructors (zero Nat) (succ (Pi Nat Nat)))))"
    r.check("""
        !(type:declarations)
        !(type:infer Nat)
        !(type:infer (succ zero))
        !(type:infer (succ True))
        !(type:normal (IndG Nat (Params) (fn k Nat Nat)
           (Cases (Case zero zero) (Case succ (fn m (fn x (succ (succ x))))))
           (Indices) (succ (succ zero))))
    """, f"(Declarations {nat})", "(Typed (Sort 0))", "(Typed Nat)",
            "(Rejected type-mismatch (type:infer (succ True)))",
            "(Normal Nat (succ (succ (succ (succ zero)))))")
    r.check("""
        (: Nat (Inductive 0 (Sort 0) (Constructors (yes Nat))))
        !(type:declarations) !(type:infer yes) !(type:infer zero)
    """, f"(Declarations {nat} (: Nat (Inductive 0 (Sort 0) (Constructors (yes Nat)))))",
            "(InvalidSignature Nat family-declaration)",
            "(InvalidSignature Nat family-declaration)")
    # Method typing is required even in the unselected branch.
    for arms, reason in [
            ("(Case zero zero)", "eliminator-shape"),
            ("(Case zero zero) (Case zero zero)", "coverage"),
            ("(Case zero zero) (Case succ (Lam (Lam True)))", "type-mismatch")]:
        source = f"(type:normal (IndG Nat (Params) (Lam Nat Nat) (Cases {arms}) (Indices) zero))"
        r.check("!" + source, f"(Rejected {reason} {source})")
    r.check("!(import! &self lists) !(import! &self vectors (Tuple)) "
            "!(type:infer (Ref Tuple Bool zero))", "()", "()", "(Typed (Sort 0))")

    for length in range(5):
        cases = ["!(import! &self vectors (pack-unpack pack-vector unpack-pack unpack-vector))"]
        expected = ["()"]
        for bits in product(("True", "False"), repeat=length):
            vec, pair, count, shape = "(vectors::Nil Bool)", "vectors::end", "zero", "vectors::End"
            for bit in reversed(bits):
                vec = f"(vectors::Cons Bool {count} {bit} {vec})"
                pair, count = f"(Pair {bit} {pair})", f"(succ {count})"
                shape = f"(Sigma Bool {shape})"
            index = f"(App (fn m Nat m) {count})"
            ty = f"(vectors::Vec Bool {count})"
            cases.extend([f"!(type:normal (Ref unpack-vector Bool {index} {pair}))",
                          f"!(type:normal (Ref pack-vector Bool {index} {vec}))",
                          f"!(type:normal (Ref unpack-pack Bool {index} {vec}))",
                          f"!(type:normal (Ref pack-unpack Bool {index} {pair}))"])
            expected.extend([f"(Normal {ty} {vec})", f"(Normal {shape} {pair})",
                             f"(Normal (Id {ty} {vec} {vec}) (Refl {vec}))",
                             f"(Normal (Id {shape} {pair} {pair}) (Refl {pair}))"])
        r.check("\n".join(cases), *expected)


def scoped_identity(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "identity_scope.metta").read_text(),
            "()", "()", "()", "(Pair found (Checked (Id Nat (succ zero) (succ zero))))",
            "(Pair excluded (Checked (Pi (Id Nat (succ (succ zero)) (succ zero)) empty::Void)))",
            "(Residual unknown (type:normal (Ref nat::compare-nat mystery zero)))",
            "(Typed (Pi Nat (Pi Nat (Pi (Id Nat (idx 1) (idx 0)) (Pi (Id Nat (idx 2) (idx 1)) "
            "(Id (Id Nat (idx 3) (idx 2)) (idx 1) (idx 0)))))))",
            "(Normal (Id (Id Nat (succ zero) (succ zero)) (Refl (succ zero)) (Refl (succ zero))) "
            "(Refl (Refl (succ zero))))",
            "(Normal (Id (Id Nat zero zero) (Refl zero) (Refl zero)) (Refl (Refl zero)))",
            "(Rejected type-mismatch (type:infer (Ref hedberg::local-k Bool (Ref nat::nat-uip))))",
            "(Rejected endpoints (type:check (Lam (Lam (Lam (Lam (Refl (idx 1)))))) (Ref hedberg::UIP Nat)))",
            "(Rejected not-convertible (type:equal (Pi (Id Nat zero zero) (Pi (Id Nat zero zero) "
            "(Id Nat zero zero))) (Lam (Lam (idx 1))) (Lam (Lam (idx 0)))))",
            "(Rejected endpoints (type:infer (Ref hedberg::decidable-uip Nat (Lam (Lam "
            "(hedberg::Found (Id Nat (idx 1) (idx 0)) (Refl (idx 1))))))))",
            "(Occurrences Checked 1 2 False)", "(Occurrences Rejected 1 2 False)",
            "(Pages (Page ((Refl zero) (Refl zero)) waiting) (Page ((Refl zero)) complete))",
            "(Pages (Page ((Refl zero) (Refl zero)) waiting) (Page () complete))")
    numbers = ["zero"]
    for _ in range(5):
        numbers.append(f"(succ {numbers[-1]})")
    for a in numbers:
        lines, want = ["!(import! &self nat) !(import! &self nat (nat-uip))"], ["()"]*2
        for b in numbers:
            claim = f"(Id Nat {a} {b})"
            lines.append(f"!(nat:compare {a} {b})")
            if a == b:
                want.append(f"(Pair found (Checked {claim}))")
            else:
                want.append(f"(Pair excluded (Checked (Pi {claim} empty::Void)))")
        lines.append(f"!(type:normal (Ref nat-uip {a} {a} (Refl {a}) (Refl {a})))")
        want.append(f"(Normal (Id (Id Nat {a} {a}) (Refl {a}) (Refl {a})) (Refl (Refl {a})))")
        r.check("\n".join(lines), *want)


def local_derivations(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "checked_language.metta").read_text(),
            *["()"]*5, "(Result selected (App (Lam (Lam (idx 1))) y) (Accepted 2 2))",
            "(Result no-root-redex (Lam y) (Accepted 4 3))",
            "(Result budget (App (Lam (Lam (idx 1))) y) (Accepted 2 2))",
            "(Stop budget (App (Lam (idx 0)) (App (Lam (Lam (idx 1))) y)))",
            "()", "(Work 4 3)", "True", "()", "different-presentation",
            "(Checks (Incomplete 3 2) (Accepted 4 3))",
            "(pair (Rejected invalid-arguments) (Accepted 1 1))",
            "(Rejected malformed-proof)", "0")
    r.check("""
        !(bind! &q (quote (App (fn x x) y)))
        !(box &q) !(let $x &q $x)
        !(bind! &z (quote (+ 1 2))) !(box &z)
        !(bind! &f (quote (add-atom &self bad))) !(box &f)
        !(count (reify (match &self bad ok)))
        !(let $q &z (run $q))
        !(bind! &id (fn x x)) !(&id y) !(bind! &add +) !(&add 1 4)
    """, "()", "(box (App (Lam (idx 0)) y))", "(App (Lam (idx 0)) y)",
            "()", "(box (+ 1 2))", "()", "(box (add-atom &self bad))", "0", "3", "()", "y", "()", "5")

    # Direct wire cases: shared terms and proof nodes are different
    # references. Neither is allowed to cite itself.
    source = '(GInferenceLanguageV1 1 (LCons (CDecl "Z" 0) LNil) (LCons (JDecl "Ok" 1) LNil) (LCons (GRuleV1 "seed" LNil LNil (PApp "Ok" (LCons (PApp "Z" LNil) LNil)) LNil) LNil) GNoConversion)'
    goal = '(PApp "Ok" (LCons (PApp "Z" LNil) LNil))'
    seed = '(GProof (GRuleInst "seed" LNil) PrNil)'
    dag = '(GProofDAG 1 (LCons (GDNode 0 (GRuleInst "seed" LNil) LNil) LNil) 0 (PApp "Ok" (LCons (PApp "Z" LNil) LNil)))'
    shared = '(GProofDAG 2 (LCons (GPatternNode 0 (GPKApply "Z" LNil)) (LCons (GPatternNode 1 (GPKApply "Ok" (LCons 0 LNil))) LNil)) (LCons (GDNode 0 (GRuleRefs "seed" LNil) LNil) LNil) 0 1)'
    loop = dag.replace("LNil) LNil)", "LNil) (LCons (GRNode 0) LNil))", 1)
    bad_tree = shared.replace("(LCons 0 LNil)", "(LCons 1 LNil)")
    r.check(f"""
        !(bind! &t (inference:admit {source}))
        !(inference:source &t)
        !(inference:check &t {goal} {dag})
        !(inference:check &t {goal} {shared})
        !(inference:check &t {goal} {loop})
        !(inference:check &t {goal} {bad_tree})
        !(inference:check &t {goal} {seed} 0)
        !(inference:check &t {goal} {seed} -1)
        !(inference:admit (GInferenceLanguageV1 0 LNil LNil LNil GNoConversion))
        !(inference:conclusion &t (quote (NativeHandle relay-derivation 3)))
        !(inference:article bogus)
        !(count (reify (inference:check &t {goal} {seed})))
    """, "()", source, "(Accepted 1 1)", "(Accepted 3 2)",
            "(Rejected bad-reference)", "(Rejected bad-reference)", "(Incomplete 0 0)",
            "invalid-budget", "invalid-presentation", "not-derivation", "not-derivation", "1")


def typing_articles(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "typing_service.metta").read_text(),
            "()", "()", "()", "()",
            "(Judgments (Checked (Id Nat (succ zero) (succ zero))) (Accepted 5 3))",
            "(Normal (Id Nat (succ zero) (succ zero)) (Refl (succ zero)))",
            "(Judgments (Rejected type-mismatch (type:check "
            "(App (Lam Nat (Refl (idx 0))) (App (Lam Nat (succ (idx 0))) zero)) "
            "(Id Nat zero zero))) (Rejected invalid-arguments))",
            "(Judgments (Checked (Id Nat (succ zero) (succ zero))) (Rejected invalid-arguments))",
            "()", "(Judgments (Checked (Id Nat (succ zero) (succ zero))) (Rejected unknown-rule))",
            "(Declined cheat (Rejected endpoints (type:check (Refl zero) (Id Nat zero (succ zero)))))",
            "(Unresolved mystery)")
    # Changing a formal depth or the registered operation is an error
    # at admission, even without supplying an article.
    r.check("""
        !(import-as! &self inference il)
        !(il:admit (quote (Theory (("Lam" 1)) ((Has 1))
            ((Rule bad ((b 0)) () (Has (fn x (Meta b))) ())))))
        !(il:admit (quote (Theory ((Z 0)) ((Has 1))
            ((Rule bad () () (Has Z) ((InventedCheck 0)))))))
        !(il:admit (quote (Theory ((Z 0)) ((Has 1))
            ((Rule bad () () (Has (Z)) ())))))
        !(il:admit (quote (Theory ((Z 0)) ((Has 1))
            ((Rule r () () (Has Z) ()) (Rule r () () (Has Z) ())))))
        """, "()", "invalid-presentation", "invalid-presentation",
            "invalid-presentation", "invalid-presentation")


def generalization(r):
    r.check("""
        !(let $t (cons-atom fn (quote (x (f x)))) (scope:read $t))
        !(let $t (cons-atom fn (quote (x (f x)))) (take (search (scope:read $t)) 2 3000))
        !(scope:read &self)
        !(let $t (cons-atom fn (quote ((bad name) x))) (scope:read $t))
    """, "(Contextual 0 (Lam (f (idx 0))))",
            "(Page ((Contextual 0 (Lam (f (idx 0))))) complete)",
            "InvalidScope", "(Error (fn (bad name) x) IllScopedTerm)")
    r.check("""
        !(=alpha (p $x $x) (p $z $z))
        !(=alpha (p $x $x) (p $z $y))
        !(=alpha (p $x $y) (p $z $z))
        !(== (p $x $x) (p $z $z))
        !(let* (($c (scope:generalize (quote (p $x $y $x))))
                ($p (scope:fresh $c)) ($q (scope:fresh $c)))
           (Row (== $p $q) (=alpha $p $q) (== $c (scope:generalize $p))
                (unify $p (p a b a) (unify $q (p c d c) (Pair $p $q) no) no)))
        !(scope:generalize (quote (fn n (Pair $x (Pair n $y)))))
        !(scope:generalize &self)
        !(scope:fresh (Contextual 1 a))
        !(scope:fresh (Contextual 0 $x))
        !(let $t (scope:generalize (quote (p $x)))
           (answers:values (reify (let $p (scope:fresh $t) (scope:generalize $p)))))
    """, "True", "False", "False", "False",
            "(Row False True True (Pair (p a b a) (p c d c)))",
            "(Contextual 2 (lam (lam (Lam (Pair (idx 2) (Pair (idx 0) (idx 1)))))))",
            "InvalidScope", "InvalidScope", "InvalidScope", "((Contextual 1 (lam (p (idx 0)))))")
    for term in [
            "(unify $x a (Closed a) bad)",
            "(let $t (quote (f $x)) (unify $t (f a) (ok a) rejected))"]:
        actual = r.execute(f"!(answers:values (reify {term}))")
        if actual.returncode or "ExpectedClosedValues" not in actual.stdout:
            raise AssertionError((term, actual))
        r.count += 1


def clause_programs(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "given_clause.metta").read_text(),
            *["()"] * 7, "(Paused decreasing 2 3 (tautology))", "()",
            "(Refuted ((Line (Super decreasing 0 0 forward 1 0 (1)) "
            "(Contextual 0 ((Neg (p (g a))) (Pos (t a))))) "
            "(Line (Resolve 0 1 3 0) (Contextual 0 ((Pos (clauses::eq (f a) (g a)))))) "
            "(Line (Super decreasing 5 0 forward 1 0 (1)) (Contextual 0 ((Neg (p (g a)))))) "
            "(Line (Resolve 2 0 6 0) (Contextual 0 ()))))", "Rejected", "(Drained resolution 5 ())")
    r.check((root / "countermodel.metta").read_text(),
            *["()"] * 6, "(Paused decreasing 3 3 ())",
            "(Page ((Witness (Model 2 ((cnf.f (0 1)) (cnf.g (1 0))) "
            "((cnf.p (True False False True)))) 8)) more)",
            "(Verify (Satisfies 8) (Falsified 2 8) InvalidModel)")
    r.check((root / "finite_decision.metta").read_text(),
            *["()"] * 5, "(Paused 2 2)", "()", "(NoModel 5)", "Rejected",
            "(Satisfies 1)", "(Paused 1 0)", "(NoModel 1)", "OutsideFragment", "Rejected", "Rejected")

    # Numeric paths, stale inputs, parent identities and the child of
    # every line are validated without invoking the discovery procedure.
    valid = """!(check:refutation (Signature ((f 1) (g 1) (a 0) (b 0)) ((p 1) (q 2) (t 1) (r 1)))
         (quote (((Pos (eq (f $x) (g $x))) (Pos (t $x))) ((Neg (p (f a)))) ((Pos (p (g a)))) ((Neg (t a)))))
         (quote ((Line (Super decreasing 0 0 forward 1 0 (1)) (Contextual 0 ((Neg (p (g a))) (Pos (t a)))))
                 (Line (Resolve 2 0 4 0) (Contextual 0 ((Pos (t a)))))
                 (Line (Resolve 5 0 3 0) (Contextual 0 ())))))"""
    programs = [valid]
    for old, new in (("forward", "backward"), ("(1)", "()"), ("(1)", "(0)"),
                     ("(1)", "(1 1)"), ("(1)", "(2)"), ("(1)", "(-1)"),
                     ("(1)", "(foo)"), ("(Pos (t a))", "(Pos (t b))"),
                     ("(Neg (t a))", "(Neg (t b))"), ("(Resolve 2 0 4 0)", "(Resolve 2 0 5 0)"),
                     ("(Resolve 5 0 3 0)", "(Resolve 5 0 7 0)"),
                     ("(Contextual 0 ())", "(Contextual 0 ((Pos (t b))))")):
        if old not in valid:
            raise AssertionError(("missing mutation site", old))
        programs.append(valid.replace(old, new))
    r.check("!(import! &self clauses (eq))\n!(import-as! &self clause-check check)\n" + "\n".join(programs),
            "()", "()", "Accepted", *(["Rejected"] * (len(programs)-1)))
    r.check("""
        !(import-as! &self clauses cl)
        !(import! &self clauses (eq))
        !(import-as! &self saturation gc)
        !(cl:greater ((f 2) (g 2) (a 0)) (quote (f $x a)) (quote (g $x $x)))
        !(cl:greater ((f 1) (g 1) (a 0)) (quote (f $x)) (quote (g $x)))
        !(gc:trivial (quote ((Pos (q $x $y)) (Neg (q $x $x)))))
        !(gc:trivial (quote ((Pos (q $x $x)) (Neg (q $x $x)))))
        !(gc:trivial (quote ((Pos (eq $x $x)))))
        !(gc:trivial (quote ((Pos (eq $x $y)))))
        !(gc:weaker ((Contextual 0 ((Pos (p a))))) (quote ((Neg (r $x)) (Pos (p a)))))
        !(gc:weaker ((Contextual 0 ((Pos (p a))))) (quote ((Neg (r $x)) (Pos (p $x)))))
    """, "()", "()", "()", "False", "True", "False", "True", "True", "False", "True", "False")


def clause_models(r):
    r.check("""
        !(import-as! &self saturation gc)
        !(import! &self cnf)
        !(import-as! &self lib_tptp tptp)
        !(bind! &r (tptp:open-reader strict))
        !(cnf:prove &r gc:balanced 14 decreasing "fof(name,axiom,p(a)).")
        !(cnf:prove &r gc:balanced 14 decreasing "cnf(omit,axiom,p(")
        !(cnf:prove &r gc:balanced 14 decreasing "cnf(f,axiom,p(42)).")
        !(cnf:prove &r gc:balanced 14 decreasing "cnf(c,axiom,$true).")
        !(cnf:prove &r gc:balanced 14 decreasing "cnf(c,axiom,$false).")
        !(cnf:prove &r gc:balanced 14 decreasing "cnf(c,axiom,a != a).")
        !(cnf:prove &r gc:balanced 14 decreasing "cnf(first,axiom,p(a)). cnf(second,axiom,p(a,b)).")
        !(cnf:prove &r gc:balanced 14 decreasing "cnf(bad,conjecture,p(a)).")
        !(cnf:prove &r gc:balanced 14 decreasing "cnf(u,axiom,p(a)). cnf(x,negated_conjecture,~p(a)).")
        !(cnf:prove &r gc:balanced 14 decreasing "cnf(h,axiom,p(X,X)). cnf(k,negated_conjecture,~p(Y,f(Y))).")
        !(cnf:prove &r gc:balanced 14 decreasing "")
    """, *["()"]*4, "Unsupported", "(ParseIssue (TPTP:NoParse 17 TPTP_file))",
            "Unsupported", "Unsupported", "(Refuted ())",
            "(Refuted ((Line (Delete 0 0) (Contextual 0 ()))))", "Unsupported", "Unsupported",
            "(Refuted ((Line (Resolve 0 0 1 0) (Contextual 0 ()))))",
            "(Drained decreasing 2 ())", "(Drained decreasing 0 ())")

    # Independently enumerate the first-order valuations. At size two
    # every assignment and all 64 constant/predicate tables are checked.
    sig = "(Signature ((a 0) (b 0)) ((p 2)))"
    rows = "(quote (((Neg (eq a b))) ((Pos (p $x $y)) (Neg (p $y $x))) ((Pos (p a $x)))))"
    for n in (1, 2):
        lines, oracle = ["!(import! &self clauses (eq)) !(import-as! &self finite-model fm)"], ["()"]*2
        for rank in range(n**2 * 2**(n*n)):
            l, u = rank % n, rank // n % n
            bits = tuple(bool(rank // (n*n) >> i & 1) for i in range(n*n))
            expected = 1+n*n+n
            failed = int(l == u)
            failed += sum(bits[y*n+x] and not bits[x*n+y] for x, y in product(range(n), repeat=2))
            failed += sum(not bits[l*n+x] for x in range(n))
            value = f"(Model {n} ((a ({l})) (b ({u}))) ((p {sexp(bits)})))"
            outcome = f"(Falsified {failed} {expected})" if failed else f"(Satisfies {expected})"
            lines.append(f"!(let $t (fm:table {sig} {n} {rank}) (Trial $t (fm:check {sig} {rows} $t)))")
            oracle.append(f"(Trial {value} {outcome})")
        r.check("\n".join(lines), *oracle)

    # Delete or falsify each failure in turn. No count-only shortcut.
    cover = ["(Against 1 0 0 ())", "(Against 2 0 0 ())", "(Against 2 1 1 (1 0))",
             "(Against 2 2 1 (1 0))", "(Against 2 3 0 ())"]
    program = """!(import! &self clauses (eq))
!(import-as! &self finite-model fm)
        !(bind! &sig (Signature ((a 0) (b 0)) ()))
        !(bind! &cs (quote (((Neg (eq a b))) ((Pos (eq $x $y))))))"""
    def verify(cs):
        return "!(fm:verify &sig &cs (Cover (quote (" + " ".join(cs) + "))))"
    mutants = [cover + [cover[0]]]
    for i in range(5):
        mutants.append(cover[:i]+cover[i+1:])
        mutants.append(cover[:i]+[cover[(i+1) % len(cover)]]+cover[i+1:])
    mutants.append([x.replace("(1 0)", "(1 1)") for x in cover])
    mutants.append([x.replace("(1 0)", "(2 1)") for x in cover])
    r.check("\n".join([program, verify(cover), *map(verify, mutants)]),
            *["()"]*4, "(NoModel 5)", *(["Rejected"] * len(mutants)))


def portfolios(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "portfolio.metta").read_text(),
            *["()"] * 6, "(Paused 0 0 (Pending 3 3))", "()", "(Paused 3 0 Exhausted)", "()",
            "(RefutedBy 3 18 (Exclusion 18))", "(NotCertified Rejected)", "(RefutedBy 4 3 proof)",
            "(Paused 2 2 (Pending 1 3))", "(Paused 0 4 (Pending 3 3))",
            *["()"] * 3, "(Paused 0 39 (Pending 2 2))", "()", "(ModelFound 2 40 4)",
            "(NotCertified (Falsified 2 2))", "(NotCertified (InvalidPolicy Skip))",
            "54", "51", "0", "NoFiniteBound", "()", "()", "(Paused 3 5 Exhausted)", "46")

    # Exhaust all requests to the protected selector through seven
    # actual turns. The first time every trace has served 'need' is
    # derived separately, including prefixes from a different policy.
    code, values = ["!(import! &self duel)"], ["()"]
    for burst in (0, 1, 2):
        for p, m in ((0, 0), (3, 0), (0, 3), (3, 2)):
            states = {(p, m)}
            for n in range(8):
                least = min(y for _, y in states)
                for x, y in states:
                    for ask in ("Inspect", "Halt", "(Select by-weight)"):
                        if n < 3:
                            code.append(f"!(let $k (duel:protect {burst} (fn ignored {ask})) "
                                        f"($k (Turn {x} {y} (Pending 1 1))))")
                            values.append(ask if ask.startswith("(") and x < burst*(y+1) else "Inspect")
                if n == 0 or least != prev:
                    code.append(f"!(duel:budget {burst} {least} {p} {m})")
                    values.append(str(n))
                prev = least
                states = {(x, y+1) for x, y in states} | {
                    (x+1, y) for x, y in states if x < burst*(y+1)}
    r.check("\n".join(code), *values)


def revision(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    both = "(Alternatives arrived 1600 ((Estimate (east west) (a b) (STV 7/8 2/3))))"
    left = "(Alternatives arrived 800 ((Estimate (west) (a) (STV 3/4 1/2))))"
    right = "(Alternatives arrived 800 ((Estimate (east) (b) (STV 1 1/2))))"
    tie = ("(Alternatives arrived 800 ((Estimate (dark) (a) (STV 0 1/2)) "
           "(Estimate (light) (a) (STV 1 1/2))))")
    r.check((root / "revision.metta").read_text(),
            *["()"]*5, both, left, right, "(NoEvidence arrived)", "()",
            "Supported", "NotSupported", both, tie, "()", "1", "1", both, "1", right, "0",
            "NotSupported")
    r.check("""
        !(import-as! &self revision rev)
        !(bind! &pair ((Report east trip (Given e) (STV 1 1/2)) (Report west trip (Given w) (STV 1/2 1/2))))
        !(bind! &third (Report both trip (Both (Given e) (Given w)) (STV 0 3/4)))
        !(bind! &two (rev:compile trip 1 &pair))
        !(bind! &linked (rev:compile trip 1 (rev:append &pair (cons-atom &third ()))))
        !(rev:at &two (e w))
        !(rev:at &linked (e w))
        !(rev:at &linked (e))
        !(rev:stored &two) !(rev:stored &linked)
        (= (observations $n)
          (map-atom (range-atom 0 $n) $i (Report $i trip (Given $i) (STV 1 1/2))))
        !(rev:stored (rev:compile trip 1 (observations 32)))
    """, *["()"] * 5, "(Alternatives trip 2 ((Estimate (east west) (e w) (STV 3/4 2/3))))",
            "(Alternatives trip 3 ((Estimate (both) (e w) (STV 0 3/4))))",
            "(Alternatives trip 1 ((Estimate (east) (e) (STV 1 1/2))))", "4", "4", "64")
    r.check("""
        !(import-as! &self revision rev)
        !(rev:compile goal 800 (quote ((Report w goal (Given a) (STV 1 1)))))
        !(rev:compile goal 800 (quote ((Report w goal (Given a) (STV 1 0)))))
        !(rev:compile goal 800 (quote ((Report w goal (Given a) (STV 1 1.0)))))
        !(rev:compile goal 800 (quote ((Report w goal (Given a) (STV 1 1/2)) (Report w goal (Given b) (STV 1 1/2)))))
        !(rev:compile goal 800 (quote ((Report w other (Given a) (STV 1 1/2)))))
        !(rev:compile goal 800 (quote ((Report w goal (Either (Given a) (Given b)) (STV 1 1/2)))))
        !(rev:compile goal 800 (quote ((Report w goal (Unknown a) (STV 1 1/2)))))
        !(rev:compile goal 800 (quote ((Report w goal (Given $a) (STV 1 1/2)))))
        !(rev:compile goal 800 (quote ((Report w goal (Given a) (STV -1 1/2)))))
        !(rev:compile goal 800 (quote (oops)))
        !(rev:compile goal 800 (quote ((Report w goal (Given a) (STV 1 99999/100000)))))
        !(rev:compile goal 0 ())
        !(rev:compile goal nope ())
        !(rev:compile goal (/ 1 0) ())
    """, "()", "OutsideChart", "OutsideChart", "InvalidReport", "ReusedName",
            "InvalidReport", "AmbiguousProof", "InvalidProof", "InvalidReport", "InvalidReport",
            "InvalidReport", "(Revision goal 800 (((Pack () () 0 0) (Pack (w) (a) 79999200 79999200))))",
            "InvalidScale", "InvalidScale", "InvalidScale")


def conversions(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "conversion.metta").read_text(),
            "Preserved", "Preserved", "Preserved",
            "(Checked (Pi (Pi Nat Nat) (Indexed (Lam Nat (App (idx 1) (idx 0))))))",
            "(Rejected type-mismatch (type:check (Lam (Pi Nat Nat) (RecordAt (idx 0))) "
            "(Pi (Pi Nat Nat) (Indexed (Lam Nat (App (idx 1) (succ (idx 0))))))))",
            "(Checked (Pi (Sigma Nat Nat) (Pi (Pi (Sigma Nat Nat) (Sort 0)) "
            "(Pi (App (idx 0) (idx 1)) (App (idx 1) (Pair (Fst (idx 2)) (Snd (idx 2))))))))",
            "(Rejected not-convertible (type:equal (Code (Pi (Pi Nat Nat) (Pi Nat Nat))) "
            "(quote (Lam (Pi Nat Nat) (idx 0))) "
            "(quote (Lam (Pi Nat Nat) (Lam Nat (App (idx 1) (idx 0)))))))")
    # A bare motive gets its domains from the eliminator, not from
    # a default heuristic. Check the written-domain counterexamples too.
    r.check("""
      !(type:infer (fn n Nat (fn path (Id Nat zero n)   (J Nat zero (fn y Bool (fn p Nat)) zero n path))))
      !(type:infer (fn n Nat (IndG Nat (Params) (fn v Bool Nat) (Cases (Case zero zero)     (Case succ (fn a (fn ih (succ ih))))) (Indices) n)))
      !(type:infer (fn x x))
    """, "(Rejected motive (type:infer (Lam Nat (Lam (Id Nat zero (idx 0)) "
         "(J Nat zero (Lam Bool (Lam Nat)) zero (idx 1) (idx 0))))))",
         "(Rejected motive (type:infer (Lam Nat (IndG Nat (Params) (Lam Bool Nat) "
         "(Cases (Case zero zero) (Case succ (Lam (Lam (succ (idx 0)))))) (Indices) (idx 0)))))",
         "(Residual domain-required (type:infer (Lam (idx 0))))")


def recursive_paths(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    paired = (root / "paired_elimination.metta").read_text()
    r.check(paired, "()", "zero", "(succ zero)", "()", "Unavailable")
    # Both recursive replies have the same type; exchanging them changes the result.
    swap = paired.replace("(Fst (App replies k))) (Snd (App replies k))",
                          "(Snd (App replies k))) (Fst (App replies k))")
    r.check(swap, "()", "(succ zero)", "zero", "()", "Unavailable")
    r.check((root / "inquiry.metta").read_text(),
        "(Induction Inquiry (Inductive 1 (Pi (Sort 0) (Pi Nat (Sort 0))) (Constructors "
        "(noted (Pi (Sort 0) (Pi Nat (Pi (idx 1) (Inquiry (idx 2) (idx 1))))) (Fields Data Data)) "
        "(survey (Pi (Sort 0) (Pi Nat (Pi (Pi Nat (Sigma (Inquiry (idx 2) (idx 0)) "
        "(Inquiry (idx 3) (idx 2)))) (Inquiry (idx 2) (succ (idx 1)))))) "
        "(Fields Data (Each (Components Child Child)))))))",
        "(Normal (Sigma Nat (Id Nat (succ zero) (succ zero))) (Pair (succ zero) (Refl (succ zero))))",
        "(Normal Nat (succ (succ zero)))",
        "(Rejected type-mismatch (type:infer (rise (Pair (succ zero) bare))))",
        "(Induction Rose (Inductive 1 (Pi (Sort 0) (Sort 0)) (Constructors "
        "(bud (Pi (Sort 0) (Pi (idx 0) (Rose (idx 1)))) (Fields Data)) "
        "(grove (Pi (Sort 0) (Pi (Pi Nat (Sigma (Rose (idx 1)) (Rose (idx 2)))) (Rose (idx 1)))) "
        "(Fields (Each (Components Child Child)))))))",
        "(Normal Nat zero)", "(Normal Nat (succ (succ zero)))")
    source = (root / "inquiry.metta").read_text().split("!(type:induction Inquiry)")[0]
    wrong = source.replace("App results (succ k)", "App results k")
    r.check(wrong + "!(type:induction Inquiry)", "(InvalidSignature inquire type-mismatch)")
    queries, readings = [], []
    for k in range(12):
        n = "(succ "*k + "zero" + ")"*k
        j = f"(succ {n})"
        queries.append(f"!(type:normal (Ref inquire Nat {j} "
                       f"(survey Nat {n} (fn p (Pair (noted Nat p p) (noted Nat {n} zero))))))")
        readings.append(f"(Normal (Sigma Nat (Id Nat {j} {j})) (Pair {j} (Refl {j})))")
    r.check(source + "\n".join(queries), *readings)
    r.check("""
      (: Unsafe (Inductive 0 (Sort 0) (Constructors
        (bad (Pi p (Sigma n Nat (Pi f Unsafe Nat)) Unsafe)))))
      !(type:induction Unsafe)
    """, "(InvalidSignature Unsafe negative-occurrence)")
    r.check("""
      (: R (Inductive 1 (Pi A (Sort 0) (Sort 0))
        (Constructors (use (Pi A (Sort 0) (Pi p (Sigma k Nat (R Bool)) (R A)))))))
      !(type:induction R)
    """, "(InvalidSignature R nonuniform-recursion)")
    r.check("""
      (: Q (Inductive 0 (Sort 0)
          (Constructors (leaf Q) (branch (Pi p (Code Q) Q)))))
      !(type:induction Q)
    """, "(UnresolvedSignature Q nested-recursion)")
    r.check("""
        (: Tree (Inductive 0 (Sort 0) (Constructors
            (leaf Tree) (fork (Pi children (Sigma first Tree Tree) Tree)))))
        (: left (Definition (Pi x Tree Nat)
         (fn t Tree
           (IndG Tree (Params) (fn v Nat)
            (Cases (Case leaf zero)
                   (Case fork (fn kids (fn results (succ (Fst results))))))
            (Indices) t))))
        (: right (Definition (Pi x Tree Nat)
         (fn t Tree
           (IndG Tree (Params) (fn v Nat)
            (Cases (Case leaf zero)
                   (Case fork (fn kids (fn results (succ (Snd results))))))
            (Indices) t))))
        !(type:normal (Ref left (fork (Pair (fork (Pair leaf leaf)) leaf))))
        !(type:normal (Ref right (fork (Pair (fork (Pair leaf leaf)) leaf))))
        !(type:induction NotDeclared)
    """, "(Normal Nat (succ (succ zero)))", "(Normal Nat (succ zero))",
            "(Residual unknown-family (type:induction NotDeclared))")


def fusion(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check("""
        ; The intermediate type is itself a function. Each element closes
        ; over one natural number. The second pass calls the returned function.
        !(import! &self vectors (Cons Nil))
        !(import! &self vmap)
        !(bind! &pass (vmap:plan Nat (Pi n Nat Nat) Nat
            (quote (fn n (fn ignored (succ n)))) (quote (fn f (App f zero)))))
        !(bind! &data (quote (Cons Nat (succ zero) zero
                                (Cons Nat zero (succ (succ zero)) (Nil Nat)))))

        !(bind! &worker (vmap:install &pass))
        !(add-atom &self (quote (: invalid-state (Definition Nat True))))
        !(type:infer Nat)
        !(vmap:run &worker zero (quote (Nil Nat)))
        !(vmap:install &pass)
        !(remove-atom &self (quote (: invalid-state (Definition Nat True))))
        !(type:infer Nat)
        !(vmap:run &worker zero (quote (Nil Nat)))
    """, *["()"] * 6, "(InvalidSignature invalid-state type-mismatch)",
            "(Answers ((Normal (vectors::Vec Nat zero) (vectors::Nil Nat))))", "(Unadmitted type-mismatch)", "()",
            "(Typed (Sort 0))", "(Answers ((Normal (vectors::Vec Nat zero) (vectors::Nil Nat))))")
    r.check((root / "fusion.metta").read_text(),
        *["()"]*4, "Agrees",
        "(Normal (vectors::Vec Nat (succ (succ zero))) (vectors::Cons Nat (succ zero) (succ zero) "
        "(vectors::Cons Nat zero (succ (succ (succ zero))) (vectors::Nil Nat))))", "False",
        "(Ref vmap::vmap-fusion Nat (Pi Nat Nat) Nat (Lam (Lam (succ (idx 1)))) "
        "(Lam (App (idx 0) zero)))", "(NotLicensed type-mismatch)", "()",
        "(Answers ((Normal (vectors::Vec Nat (succ (succ zero))) (vectors::Cons Nat (succ zero) (succ zero) "
        "(vectors::Cons Nat zero (succ (succ (succ zero))) (vectors::Nil Nat))))))",
        "(Answers ((Normal (vectors::Vec Nat zero) (vectors::Nil Nat))))", "(Unadmitted type-mismatch)")
    def numeral(n):
        return "(succ "*n + "zero" + ")"*n

    def vector(items):
        t = "(vectors::Nil Nat)"
        for i, x in enumerate(reversed(items)):
            t = f"(vectors::Cons Nat {numeral(i)} {numeral(x)} {t})"
        return t

    rng = random.Random(499391)
    prelude = """!(import! &self vectors (Vec))
!(import! &self vmap)
!(bind! &pass (vmap:plan Nat (Pi n Nat Nat) Nat
    (quote (fn n (fn ignored (succ n)))) (quote (fn f (App f zero)))))"""
    lines, expected = [prelude], ["()"]*3
    for n in range(13):
        values = [rng.randrange(6) for _ in range(n)]
        result = vector([v+1 for v in values])
        for route in ["source", "proposal"]:
            lines.append(f"""!(let $t (vmap:observe {route} &pass zero ())
                (type:normal (App (App (Ann (Pi k Nat (Pi x (Vec Nat k) (Vec Nat k))) $t)
                 {numeral(n)}) {vector(values)})))""")
            expected.append(f"(Normal (vectors::Vec Nat {numeral(n)}) {result})")
        lines.append(f"!(vmap:observe result &pass {numeral(n)} {vector(values)})")
        expected.append(f"(Normal (vectors::Vec Nat {numeral(n)}) {result})")
    r.check("\n".join(lines), *expected)


def typed_channels(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    resume = ("(Resumed sample west zero (Refl zero) "
              "(effects::Return Nat (Lam Nat (Id Nat (idx 0) (idx 0))) Nat (succ zero)))")
    r.check((root / "typed_channel.metta").read_text(),
            *["()"] * 6, "(Pending sample)", "(BadReply endpoints)", *["()"] * 4,
            "((Delivered sample east zero (Refl zero)))", "unauthorized",
            "revoked", "revoked", "unauthorized",
            "(Committed ((Delivered sample west zero (Refl zero))))",
            "spent", "revoked", "no-match", resume, resume, resume, "(Closed sample west)")
    r.check((root / "meaning.metta").read_text(), *["()"] * 12,
            "(Committed ((Delivered saved east zero (Ref answer))))",
            "(Committed ((Delivered current east zero (Ref answer))))",
            "(Resumed saved east zero (Ref answer) (effects::Return Nat (Lam Nat Nat) Nat zero))",
            "(Resumed current east zero (Ref answer) (effects::Return Nat (Lam Nat Nat) Nat (succ zero)))")
    r.check("""
        !(import-as! &self mathematics math)
        !(import! &self effects (AskFor Return))
        !(import! &self port)
        !(bind! &schema (math:freeze))
        !(bind! &client (quote (AskFor Nat (fn i Nat (Id Nat i i)) Nat zero
              (fn proof (Return Nat (fn i Nat (Id Nat i i)) Nat (succ zero))))))
        !(bind! &p (port:open &schema sample &client))
        !(port:grant &p green (quote (Refl $x)))
        !(port:grant &p &schema (quote (Refl zero)))
        !(port:grant &p $m (quote (Refl zero)))
        !(port:open &schema $bad &client)
        !(port:read &p)
    """, *["()"] * 6, "(WaitingForEvidence expected-closed-code)",
            "InvalidSender", "InvalidSender", "InvalidLabel", "(Pending sample)")
    # A raw grant can publish the very proof that the channel rejects.
    r.check("""
        !(bind! &hall (world:new (quote ((Waiting step zero) (Offer rose (Refl (succ zero))) (Private secret)))))
        !(bind! &open (world:grant &hall (quote
          (Rule (, (take (Waiting step $k)) (read (Offer rose $w))) (Delivered step $k $w)))))
        !(bind! &go (propose &open))
        !(preview &go)
        !(type:check (Refl (succ zero)) (Id Nat zero zero))
        !(commit &open &go)
        !(world:facts &hall)
    """, "()", "()", "()", "((Delivered step zero (Refl (succ zero))))",
            "(Rejected endpoints (type:check (Refl (succ zero)) (Id Nat zero zero)))",
            "(Committed ((Delivered step zero (Refl (succ zero)))))",
            "((Offer rose (Refl (succ zero))) (Private secret) "
            "(Delivered step zero (Refl (succ zero))))")


def typed_views(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "translation.metta").read_text(),
            *["()"] * 10,
            "(Readout Disagreement ((Accepted east zero) (Accepted west (succ zero))))",
            "(Readout (Agrees (succ zero)) ((Accepted corrected (succ zero)) "
            "(Accepted west (succ zero)) (Accepted west (succ zero))))",
            "(Readout (Agrees zero) ((Accepted east zero) (Accepted east zero)))",
            "(Readout NoReply ((RejectedAt east type-mismatch) (RejectedAt west type-mismatch)))",
            "(Readout NoReply ())")
    r.check("""
        !(import-as! &self mathematics math)
        !(import! &self view)
        (: answer (Definition Nat zero))
        !(bind! &initial (math:freeze))
        !(remove-atom &self (quote (: answer (Definition Nat zero))))
        (: answer (Definition (Id Nat zero zero) (Refl zero)))
        !(bind! &current (math:freeze))
        !(bind! &wire (quote (Ref answer)))
        !(bind! &east (View east &initial Nat (quote (fn i (Refl i)))))
        !(bind! &west (View west &current (quote (Id Nat zero zero)) (quote (fn h h))))
        !(view:compare &current (quote (Id Nat zero zero)) &wire (&east &west))
        !(view:compare &current Nat &wire (&east &west))
        !(bind! &uniform (View math &initial Nat (quote (fn i (Refl zero)))))
        !(view:compare &current (quote (Id Nat zero zero)) &wire (&uniform &west))
    """, *["()"] * 8,
            "(Readout (Agrees (Refl zero)) ((RejectedAt east endpoints) "
            "(Accepted west (Refl zero))))",
            "(Readout NoReply ((RejectedAt east type-mismatch) (RejectedAt west type-mismatch)))",
            "()", "(Readout (Agrees (Refl zero)) ((Accepted math (Refl zero)) "
            "(Accepted west (Refl zero))))")


def communities(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "dispatch.metta").read_text(),
            *["()"] * 4, *["1"] * 6, *["()"] * 5, "unauthorized", "((Requested))",
            "(Withheld east-1 no-match)", "(Committed ((Requested)))",
            "(Committed ((Requested)))", "()", "()", "(Withheld east-1 no-match)",
            "AlreadyReleased", "()", "True", "True", "()", "1", "1",
            "(Supported warm ((Through east-1 1 warm) (Through west-1 1 warm)))",
            "(Conflict (open closed) ((Through east-1 2 open) (Through west-1 2 closed)))",
            "Unknown", "(Supported clear ((Through west-1 4 clear)))", "1",
            "(Supported open ((Through east-1 2 open)))", "Unknown", "0",
            "((Observation 1 warm) (Observation 4 clear) (Observation 2 closed))")
    # Revocation cannot recall bits already exposed by a preview.
    r.check("""
        !(bind! &owner (world:recorded (quote ((Report x amber) (Note confidential) (Allowed west)))))
        !(bind! &delegate (world:grant &owner (quote
           (Rule (, (take (Allowed west)) (read (Report x $value))) (Seen west $value)))))
        !(bind! &draft (propose &delegate))
        !(world:revoke &owner &delegate)
        !(commit &delegate &draft)
        !(preview &draft)
        !(world:facts &delegate)
        !(world:facts (quote (NativeHandle "relay-world" 1)))
    """, "()", "()", "()", "revoked", "revoked", "((Seen west amber))",
            "unauthorized", "unauthorized")
    r.check("""
        !(import! &self relay (id))
        !(import! &self share)
        !(bind! &d (share:invite west (quote ((Observation k private)))))
        !(bind! &ask (share:request &d))
        !(bind! &ticket (propose &ask))
        !(share:withdraw &d)
        !(commit &ask &ticket)
        !(preview &ticket)
        !(share:send &d)
        !(bind! &again (share:invite west (quote ((Observation k private)))))
        !(bind! &a (share:request &again))
        !(commit &a &ticket)
        !(share:advance &a)
        !(share:withdraw &again)
        !(share:send &again)
        !(share:import (share:send &again))
        !(share:invite id (quote ((Observation $k secret))))
    """, *["()"] * 5, "Cancelled", "revoked", "((Requested))",
            "(Withheld west revoked)", "()", "()", "unauthorized",
            "(Committed ((Requested)))", "(Committed ((Cancelled)))",
            "(Withheld west revoked)", "InvalidPacket", "InvalidInvitation")


def paired_presentations(r, root, name, *expected, args=()):
    # Both authored presentations must agree before and after execution.
    code = (root / f"{name}.metta").read_text()
    indented = (root / f"{name}.indent.metta").read_text()
    for opts in (("--print-syntax", "atoms"), ()):
        base = r.execute(code, *opts)
        explicit = r.execute(code, "--syntax", "sexpr", *opts)
        other = r.execute(indented, "--syntax", "indent", *opts)
        if (base.returncode or explicit.returncode or other.returncode or not base.stdout or
                explicit.stdout != base.stdout or other.stdout != base.stdout):
            raise AssertionError((opts, base, explicit, other))
        r.count += 1
    r.check(code, *expected, args=args)


def ordinary_claims(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    four = "(succ (succ (succ (succ zero))))"
    checked = f"(Checked (Id Nat {four} {four}))"
    paired_presentations(r, root, "ordinary_proof", "()", "42", "(Checked (Id Nat zero zero))",
                         "()", checked, "()", "()", "22",
                         "(Rejected type-mismatch (type:check (Ref twice-add 2) (Id Nat (twice 2) 4)))",
                         checked)
    source = "(: twice (-> Nat Nat)) (= (twice $n) (+ $n $n))"
    law = "(Pi n Nat (Id Nat (twice n) (+ n n)))"
    proof = "(fn n Nat (Refl (+ n n)))"
    # The exported theorem checks in a fresh program with no live equations.
    saved = r.execute(source + f" !(type:check {proof} {law} Definition)")
    saved.check_returncode()
    text = saved.stdout.strip()
    if not text.startswith("[(Checked (Definition ") or "twice" in text or not text.endswith(")]"):
        raise AssertionError(text)
    definition = text[len("[(Checked "):-2]
    r.check(f"(: stored {definition}) !(type:check (Ref stored 2) (Id Nat 4 4))", checked)
    r.check(source + f" !(car-atom (type:check {proof} {law}))", "Checked")
    r.check(source.replace("(+ $n $n)", "(+ $n zero)") +
            f" !(car-atom (type:check {proof} {law}))", "Rejected")
    r.check(source + """
        !(car-atom (type:check (Refl (twice zero)) (Id Nat zero zero)))
        !(car-atom (type:check (Refl zero) (Id Nat (twice (succ zero)) zero)))
        !(car-atom (type:elaborate (Id Nat (twice zero) zero)))
        !(car-atom (type:check (Refl zero) (Id Nat (twice zero) zero) (Levels 0 0 0)))
        !(car-atom (type:infer (Ref twice zero)))
    """, "Checked", "Rejected", "Elaborated", "Checked", "Residual")
    # Keep outer unchanged. Remove the helper, make it effectful, change
    # its result, then restore it with a different parameter name.
    r.check("""
        (: helper (-> Nat Nat))
        (= (helper $x) (+ $x $x))
        (: outer (-> Nat Nat))
        (= (outer $n) (helper $n))
        !(car-atom (type:check (Refl 6) (Id Nat (outer 3) 6)))
        !(remove-atom &self (= (helper $x) (+ $x $x)))
        !(car-atom (type:check (Refl 6) (Id Nat (outer 3) 6)))
        !(add-atom &self (= (helper $x) (add-atom &self touched)))
        !(car-atom (type:check (Refl 6) (Id Nat (outer 3) 6)))
        !(count (reify (match &self touched yes)))
        !(remove-atom &self (= (helper $x) (add-atom &self touched)))
        !(add-atom &self (= (helper $x) (+ $x 1)))
        !(car-atom (type:check (Refl 6) (Id Nat (outer 3) 6)))
        !(remove-atom &self (= (helper $x) (+ $x 1)))
        !(add-atom &self (= (helper $z) (+ $z $z)))
        !(car-atom (type:check (Refl 6) (Id Nat (outer 3) 6)))
        !(type:equal Nat (outer 3) 6)
    """, "Checked", "()", "Residual", "()", "Residual", "0", "()", "()", "Rejected",
            "()", "()", "Checked", "(Residual unknown (type:equal Nat (outer 3) 6))")
    r.check("""
        (: Shape (Inductive 0 (Sort 0) (Constructors
            (rect (Pi w Nat (Pi h Nat Shape))) (square (Pi s Nat Shape)))))
        (: area (-> Shape Nat))
        (= (area (rect $w $h)) (* $w $h))
        (= (area (square $s)) (* $s $s))
        !(area (rect 3 4)) !(area (square 5)) !(area (rect 0 8))
        !(type:infer (area (rect 3 4)))
        !(car-atom (type:check (Refl 12) (Id Nat (area (rect 3 4)) 12)))
        !(car-atom (type:check (Refl 11) (Id Nat (area (rect 3 4)) 11)))
        !(car-atom (type:check (fn w Nat (fn h Nat (Refl (* w h))))
                     (Pi w Nat (Pi h Nat (Id Nat (area (rect w h)) (* w h))))))
        !(type:check (* 0 -1) Nat)
        !(type:check (* zero False) Nat)
        !(type:equal Nat (* 3 4) 11)
        !(type:equal Nat (* 11111111111111111111111 3) 33333333333333333333333)
        !(type:normal (* 3 4))
        !(type:check (* 3 4) Nat (Levels 0 0 0))
        (: broken (-> Shape Nat))
        (= (broken (rect $w $h)) (* $w $h))
        (= (broken (square $s)) True)
        !(car-atom (type:check (Refl 12) (Id Nat (broken (rect 3 4)) 12)))
    """, "12", "25", "0", "(Typed Nat)", "Checked", "Rejected", "Checked",
            "(Rejected type-mismatch (type:check (* 0 -1) Nat))",
            "(Rejected type-mismatch (type:check (* zero False) Nat))",
            "(Rejected not-convertible (type:equal Nat (* 3 4) 11))",
            "(Equal Nat)", "(Normal Number 12)", "(Checked Nat)", "Rejected")


def theorem_search(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    indent = ("--syntax", "indent")
    paired_presentations(r, root, "theorem", "()", "(Proved twice_add)", "42", "Checked")
    # app has a meaning inside the proof producer. It can also be the
    # programmer's name for an ordinary function with two operands.
    r.check("""
import!(&self, develop, [by-refl])
def app($n, $m):
    $n + $m
theorem sum(n: Nat, m: Nat):
    app(n, m) == n + m
car-atom(type:check(Ref(sum, 3, 5), Id(Nat, app(3, 5), 8)))
""", "()", "(Proved sum)", "Checked", args=indent)
    twice = (root / "theorem.indent.metta").read_text()
    r.check(twice.replace("twice :: Nat -> Nat", ""), "()", "(Proved twice_add)",
            "42", "Checked", args=indent)
    # A failed proof must leave the name free. The live call still runs.
    r.check(twice.replace("$n + $n", "$n + 1") + """
theorem twice_add(n: Nat):
    twice(n) == n + 1
""", "()", "(Rejected endpoints (type:check (Lam (Refl (+ (idx 0) (idx 0)))) "
            "(Pi Nat (Id Nat (twice (idx 0)) (+ (idx 0) (idx 0)))) Definition))",
            "22", "Residual", "(Proved twice_add)", args=indent)
    r.check(twice + """
theorem two_inputs(a: Nat, b: Nat):
    a + b == a + b
theorem closed():
    twice(3) == 6
theorem duplicate(n: Nat, n: Nat):
    n == n
theorem twice_add(n: Nat):
    twice(n) == n + n
theorem missing(n: Nat):
    mystery(n) == n
""", "()", "(Proved twice_add)", "42", "Checked", "(Proved two_inputs)",
            "(Proved closed)", "(Rejected ambiguous-inputs)", "(Rejected already-declared)",
            "(Residual unknown (type:check (Lam (Refl (idx 0))) "
            "(Pi Nat (Id Nat (mystery (idx 0)) (idx 0))) Definition))", args=indent)
    auto = (root / "observations/automatic_proof.indent.metta").read_text()
    r.check(auto + "\ntake(auto(@Id{Nat, zero, missing{zero}}, []), 3, 20000)",
            "()", "(result (Page () paused) Checked)", "(Page () complete)",
            "(Page ((Proved (Definition Nat zero))) complete)",
            "(Page ((Residual unknown (type:check (Refl (missing zero)) "
            "(Id Nat zero (missing zero)) Definition))) complete)", args=indent)


def induction_search(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay/observations"
    code = (root / "rotation.metta").read_text()

    def lengths(changed):
        return [f"(At {i} {2*i if changed else 3})" for i in range(4)]

    pause = "(Page () paused)"
    quiet = ("--quiet",)
    r.check(code, pause, "Checked", pause, "(Evidence Checked Checked)", "Residual",
            lengths(False), "(Evidence Checked Rejected)", "(Page () complete)",
            lengths(True), args=quiet)
    # Without the induction hypothesis or with a substitute proof of
    # the wrong type the search must not manufacture a declaration.
    setup, _ = code.split("!(bind! &job", 1)
    wrong = setup.replace("(by $law $p)", "(by $law (Refl zero))")
    r.check(wrong + """
        !(take (auto &self &book &claim) 4 3000000)
        !(take (auto &self &book (quote (theorem wrong (l r : Numbers)
             (== (len (join-lists l r)) (plus (len r) (len r)))))) 4 2000000)
        !(auto &self &book (quote (theorem duplicate (l l : Numbers) (== l l))))
        !(auto &self &book (quote (theorem missing (l : Numbers))))
        !(auto &self &book (quote (theorem extra (l : Numbers) (== l l) (== l Nil))))
        !(auto &self &book (quote (other)))
    """, pause, "Checked", "(Page () complete)", "(Page () complete)",
            "(Rejected ambiguous-inputs)", "(Rejected expected-equation)",
            "(Rejected expected-equation)", "(Rejected expected-theorem)", args=quiet)


def queens(r):
    # The specification enumerates permutations, independently of the
    # search program's incremental row test. Compare multiplicities too.
    root = Path(__file__).resolve().parents[2] / "examples/relay"

    def board(columns):
        term = "nil"
        for col in reversed(columns):
            term = f"(cell {col} {term})"
        return term

    def legal(size):
        return [board(cols) for cols in permutations(range(1, size + 1))
                if len({c - i for i, c in enumerate(cols)}) ==
                   len({c + i for i, c in enumerate(cols)}) == size]

    eight = legal(8)
    if len(eight) != 92:
        raise AssertionError(len(eight))
    paired_presentations(r, root, "queens", eight)
    rules = r.preamble((root / "queens.metta").read_text())
    sets = (root / "observations/queens_sets.indent.metta").read_text()

    def file_lines(path, syntax="sexpr"):
        run = subprocess.run([r.binary, "--lang", "relay", "--quiet", "--syntax", syntax, path],
                             text=True, capture_output=True, timeout=90, check=True)
        if run.stderr:
            raise AssertionError((path, run.stderr))
        return run.stdout.splitlines()

    # Compare each occurrence in the same observer. A set of boards would
    # miss a changed traversal and two answers for the same placement.
    checked = f'!(include "{root / "queens_checked.metta"}")\n'
    for n in range(9):
        source = rules + f"!(place {n} {n} nil)"
        solutions = legal(n) if n < 8 else eight
        if n < 8:
            r.check(source, *([solutions] if solutions else []))
        scan = r.execute(source, "--quiet")
        indexed = r.execute(sets.replace("place(0, 8,", f"place(0, {n},"),
                            "--quiet", "--syntax", "indent")
        if scan.returncode or indexed.returncode or scan.stdout != indexed.stdout:
            raise AssertionError(("different board stream", n, scan, indexed))
        r.count += 1
        rows = [item for line in scan.stdout.splitlines() if line != "[]"
                for item in line[1:-1].split(", ")]
        if Counter(rows) != Counter(solutions):
            raise AssertionError(("board occurrences", n, rows))
        expected = ["[" + ", ".join(f"(Solution {b} Checked)" for b in rows) + "]"] if rows else []
        if n == 8:
            presentations = [file_lines(root / "queens_checked.metta"),
                             file_lines(root / "queens_checked.indent.metta", "indent")]
        else:
            run = r.execute(checked + f"!(checked-queens {n})", "--quiet")
            run.check_returncode()
            presentations = [run.stdout.splitlines()]
        for actual in presentations:
            if actual != expected:
                raise AssertionError(("route or occurrence changed", n, expected[:1], actual[:1]))
            r.count += 1
    controls = file_lines(Path(__file__).with_name("queens_routes.metta"))
    if controls != [
        "[(Paths Checked Checked False)]", "[(Normal Nat zero)]", "[(Normal Nat (succ zero))]",
        "[Rejected]", "[(Check Checked Rejected Rejected Rejected)]",
        "[(Clashes Rejected Rejected Rejected Rejected)]", "[(Bounds (Outside 0) (Outside 2))]",
        "[(Extension Checked Rejected)]",
        "[(Row (Page ((cell 3 (cell 1 nil))) waiting) (Open 1) (Woken 1) (Page () complete))]",
        "[(Row (Page ((cell 3 (cell 1 nil))) waiting) (Open 2) (Woken 2) (Page () complete))]",
        "[(Page ((cell 3 nil)) more)]", "[(Page ((cell 1 nil)) more)]",
        "[(Solution (cell 1 nil) Checked), (Solution (cell 1 nil) Checked)]",
    ]:
        raise AssertionError(("occurrence and destination controls", controls))
    r.count += len(controls)
    reordered = file_lines(root / "observations/queens_reordered.metta")
    # Each new column position is q - 1. The proof goes oldest first.
    def moved(cols):
        steps = " ".join("(succ " * (q - 1) + "zero" + ")" * (q - 1) for q in reversed(cols))
        return f"(BoardMove {board(cols)} (Checked ({steps})))"

    if reordered != [
        "[(Checked ((succ zero)))]", "[(Checked ((succ (succ zero))))]",
        "[(NoCandidate (succ zero))]", "[Rejected]",
        f"[{moved((3, 1, 4, 2))}, {moved((2, 4, 1, 3))}]",
        "[(ChangedPrefix ((cell 1 nil)) ((cell 3 nil)))]",
        "[(Rest (Page ((cell 3 nil) (cell 1 nil)) complete))]", "[ChangedOffers]",
    ]:
        raise AssertionError(("moving a proof or continuing an ordered stream", reordered))
    r.count += len(reordered)

    # One page after all outstanding guards have answered. A proof can
    # also be rejected by the receiver before the first board is shown.
    def page(offers):
        boards = [f"({b} {a})" for a in offers for b in offers if abs(a - b) > 1]
        return "[(Page (" + " ".join(boards) + ") complete)]"

    pages = [page([1, 3, 5]), page([1, 5, 3]), "[(Page ((3 1)) waiting)]",
             "[ChangedPrefix]", "[(Page ((3 1)) complete)]",
             "[(Waiting 4 (Try 1 (1))), (Boards 2 (3 1)), (Boards 2 (1 3))]",
             "[(Boards 2 (3 1)), (Boards 2 (1 3))]", "[8]", "[15]",
             "[14]", "[15]", "[True]", page([1, 3]),
             "[(Page ((1 3)) complete)]", "[ChangedPrefix]", "[(Page () waiting)]"]
    for syntax, ending in (("sexpr", ".metta"), ("indent", ".indent.metta")):
        actual = file_lines(root / ("queens_waiting" + ending), syntax)
        if actual != pages:
            raise AssertionError(("waiting guards", syntax, pages, actual))
        r.count += len(actual)
    frontiers = file_lines(Path(__file__).with_name("queens_frontier.metta"))
    if frontiers != [
        "[(Checks True True True True True)]", "[True]",
        "[(Pending (Page () waiting) 3 3 True True)]", "[ChangedOffers]",
        "[(Page () waiting)]", "[(Page ((3 1)) complete)]",
        "[(Blocked (BadReply (proposal (succ (succ (succ zero))) (cell (succ zero) nil)) type-mismatch))]",
        "[(Reasons (Page () complete) (Page () complete) False (Page () waiting) True)]",
        "[(Page (()) complete)]", "[(Page () complete)]",
        "[(Witness 0 True True)]", "[(Refused True type-mismatch)]", "[Conflict]",
        "[(WaitingForOne 2 3)]", "[True]",
        "[14]", "[ChangedReplies]", "[True]", "[(Stages 4 True True)]",
        "[(Travel True True (Page ((3 1) (1 3) (1 3) (3 1)) complete) "
        "(Page ((1 3) (3 1)) complete) ChangedPrefix)]",
        "[ChangedPrefix]", "[ChangedOffers]",
        "[(Read True (Page () complete) (Page () waiting) True)]",
        "[(Depth True (Page ((1)) complete) (Page () waiting))]",
        "[(Reasons False True True type-mismatch True True (Page () waiting))]",
        "[Conflict]", "[InvalidTable]", "[InvalidDepth]", "[InvalidDepth]",
        "[(Page () paused)]", "[(Issued complete True)]", "[(Page () complete)]",
        "[(Refused Rejected)]", "[(Drop True True 8)]",
    ]:
        raise AssertionError(("frontier transport or changed guard", frontiers))
    r.count += len(frontiers)
    check_queens_partial(r)
    # A missing diagonal guard admits 2x2 boards, and a repeated
    # choice changes the bag even though it preserves the solution set.
    wrong = rules.replace("(== $q (- $r $d))", "False")
    r.check(wrong + "!(place 2 2 nil)", [board((1, 2))])
    r.check(rules + "(= (pick 1) 1) !(place 1 1 nil)", [board((1,)), board((1,))])


def running_annotations(r):
    # The producer may be partial. A declared arrow still checks its
    # arguments when no rule fires, without making a mathematical witness.
    for producer in ("", "(: first (-> Nat Nat))"):
        for consumer in ("", "(: any (-> Nat Nat))"):
            expected = (["7", "8"] if producer or not consumer else
                        "(Residual unknown (type:check (first 5) Nat))")
            r.check(f"""
                {producer} (= (first 0) 1)
                {consumer} (= (any $x) 7) (= (any $x) 8)
                !(any (first 5)) !(first (first 5))
            """, expected, "(first (first 5))")
    r.check("""
        (: first (-> Nat Nat)) (= (first 0) 1)
        (: any (-> Nat Nat)) (= (any $x) 7) (= (any $x) 8)
        !(let $v (first 5) (any $v))
        !(let $job (search (any (first 5))) (take $job 3 100000))
        !(type:check (first 5) Nat)
        !(type:check (Refl (first 5)) (Id Nat (first 5) (first 5)))
        (: indexed (Pi n Nat Nat)) (= (indexed $x) 41)
        !(indexed (first 5))
        !(any (quote (first 0)))
        !(add-atom &self (= (first 5) (add-atom &self fired)))
        !(any (quote (first 5)))
        !(count (reify (match &self fired yes)))
        !(remove-atom &self (= (first 5) (add-atom &self fired)))
        !(any (first 5))
        !(any (quote (first True)))
    """, ["7", "8"], "(Page (8 7) complete)",
         "(Residual equation-pattern (type:check (first 5) Nat))",
         "(Residual equation-pattern (type:check (Refl (first 5)) (Id Nat (first 5) (first 5))))",
         "(Residual unknown (type:check (first 5) Nat))",
         "(Residual unknown (type:check (first 0) Nat))",
         "()", "(Residual unknown (type:check (first 5) Nat))", "0", "()", ["7", "8"],
         "(Error (first True) (TypeMismatch Nat))", status=1)
    # A different range with no admitted interpretation stays open.
    # The same consumer still rejects an actual wrong scalar value.
    r.check("""
        (: keep (-> Nat Nat)) (= (keep $x) $x)
        (: deferred (-> Nat Later))
        (: family-call (-> Nat (Maybe Nat)))
        (: flag (-> Nat Bool))
        !(keep (deferred 7))
        !(keep (family-call 7))
        !(keep (quote (flag (mystery 1))))
        !(keep (flag 7))
        !(keep True)
        !(keep 5)
    """, "(Residual unknown (type:check (deferred 7) Nat))",
         "(Residual unknown (type:check (family-call 7) Nat))",
         "(Residual unknown (type:check (flag (mystery 1)) Nat))",
         "(Error (flag 7) (TypeMismatch Nat))",
         "(Error True (TypeMismatch Nat))", "5", status=1)
    # A conditional blocked on a Bool keeps its unevaluated alternatives.
    # Their pattern variables are local. Unknown types and effects stay open.
    r.check("""
        (: reading (-> Nat Bool)) (= (reading 0) True)
        (: first (-> Nat Nat)) (= (first 0) 1)
        (: keep (-> Nat Nat)) (= (keep $x) $x)
        (: give (-> Nat)) (= (give) (first 5))
        (: Row (Inductive 0 (Sort 0) (Constructors (End Row) (Put (Pi x2 Nat (Pi x1 Row Row))))))
        (: row (-> Bool Row)) (= (row True) End)
        (: keep-row (-> Row Row)) (= (keep-row $x) $x)
        !(give)
        !(keep-row (Put (first 5) (row False)))
        !(keep (* 2 (first 5)))
        !(keep (if (reading 5) (case 3 (($v $v))) 3))
        !(keep (if (reading 5) (let $v 9 (let $v 7 $v)) 3))
        !(keep (if (reading 5) (superpose (10 15)) 3))
        !(keep (if (< 2 (first 5)) 99 0))
        !(keep (if (first 5) 1 2))
        !(keep (if (reading 5) (add-atom &self bad-hit) 3))
        !(count (reify (match &self bad-hit yes)))
        (: hidden (-> Atom Nat))
        !(keep (quote (hidden (add-atom &self bad-hit))))
        !(count (reify (match &self bad-hit yes)))
    """, "(first 5)", "(Put (first 5) (row False))", "(* 2 (first 5))",
         "(if (reading 5) (case 3 (($local $local))) 3)",
         "(if (reading 5) (let $local 9 (let $local 7 $local)) 3)",
         "(if (reading 5) (superpose (10 15)) 3)",
         "(if (< 2 (first 5)) 99 0)",
         "(Residual unknown (type:check (if (first 5) 1 2) Nat))",
         "(Residual unknown (type:check (if (reading 5) (add-atom &self bad-hit) 3) Nat))",
         "0", "(Residual unknown (type:check (hidden (add-atom &self bad-hit)) Nat))", "0")
    # Both arguments can change shape between the written expression
    # and matching. Neither form of a possible write is inert evidence.
    r.check("""
        (: cell (-> Nat Nat Nat))
        (= (cell zero zero) (add-atom &self fired))
        (: keep (-> Nat Nat)) (= (keep $x) $x)
        !(keep (quote (cell 0 0)))
        !(keep (cell 0 2))
        !(keep (quote (cell 0 2)))
        !(keep (quote (cell (+ 0 0) (* 0 1))))
        !(count (reify (match &self fired yes)))
    """, "(Residual unknown (type:check (cell 0 0) Nat))",
         "(cell zero (succ (succ zero)))", "(cell 0 2)",
         "(Residual unknown (type:check (cell (+ 0 0) (* 0 1)) Nat))", "0")
    # A symbolic return at an empty type confers no proof or declaration.
    r.check("""
        (: Void (Inductive 0 (Sort 0) (Constructors)))
        (: phantom (-> Nat Void))
        (: dep (Pi x Void Nat)) (= (dep $x) 1)
        (: text (-> Void Nat)) (= (text $x) 2)
        !(phantom 5)
        !(type:check (phantom 5) Void)
        !(dep (phantom 5))
        !(text (phantom 5))
        !(type:check (phantom 5) Void Definition)
        !(match &self (: phantom $t) $t)
    """, "(phantom 5)", "(Residual unknown (type:check (phantom 5) Void))",
         "(Residual unknown (type:check (phantom 5) Void))", "2",
         "(Residual unknown (type:check (phantom 5) Void Definition))", "(-> Nat Void)")
    # A Boolean operation with one unknown operand can itself be
    # a well-typed symbolic operand. A wrong domain gives no such evidence.
    r.check("""
        (: flag (-> Nat Bool)) (= (flag 0) False)
        (: b (-> Bool Bool)) (= (b $x) $x)
        !(b (and True (flag 3))) !(b (or (flag 4) False)) !(b (not (flag 4)))
        !(b (and True (flag 0))) !(b (and (flag 0) (flag 1)))
        !(b (quote (and 2 (flag 3))))
    """, "(and True (flag 3))", "(or (flag 4) False)", "(not (flag 4))",
         "False", "(and False (flag 1))", "(Residual unknown (type:check (and 2 (flag 3)) Bool))")
    # A branch-local pattern name is never a missing input. Resume
    # only at the actual free variable and keep its binder sibling.
    r.check("""
        (: read1 (-> Nat Bool)) (= (read1 0) True)
        (: numeric (-> Nat Nat)) (= (numeric $x) $x)
        !(numeric (if (read1 5) (case 3 (($v False))) False))
        !(numeric (if (read1 5) (let $v 3 False) True))
        !(let $job (search (numeric (if (read1 5) (case 3 (($v False))) $missing)))
            (let $a (take $job 4 200000)
              (Report $a (work:input $job $missing 9) (take $job 4 200000))))
        !(let $job (search (numeric (if (read1 5) (case 3 (($v $v))) $missing)))
            (let $a (take $job 4 200000)
              (Report $a (work:input $job $missing 9) (take $job 4 200000))))
        !(numeric 3)
    """, "(Residual unknown (type:check (if (read1 5) (case 3 (($local False))) False) Nat))",
         "(Residual unknown (type:check (if (read1 5) (let $local 3 False) True) Nat))",
         "(Report (Page () waiting) 1 (Page ((Residual unknown "
         "(type:check (if (read1 5) (case 3 (($local False))) 9) Nat))) complete))",
         "(Report (Page () waiting) 1 (Page ((if (read1 5) (case 3 (($local $local))) 9)) complete))", "3")
    # A diagnostic crosses each surrounding case as one terminal result.
    # No empty arm can run a second, possibly effectful, continuation.
    error = "(Error 3 (TypeMismatch Bool))"
    r.check("""
        (: bad (-> Nat Bool)) (= (bad $x) $x)
        (: w (-> Nat Nat)) (= (w $x) 3)
        !(case (bad 3) ((Empty (add-atom &self bad-hit)) ($x (wrong $x))))
        !(case (case (bad 3) ((Empty (add-atom &self bad-hit)) ($x (wrong $x))))
           ((Empty outer-empty) ($x (wrong2 $x))))
        !(case (case (w mystery) ((Empty residual-empty) ($x (wrong $x))))
           ((Empty residual-outer) ($x bad)))
        !(case (empty) ((Empty good) ($x wrong)))
        !(case (amb (bad 3) (empty) True) ((Empty synthetic) ($x (ok $x))))
        !(count (reify (match &self bad-hit yes)))
        !(+ 2 3)
    """, error, error, "(Residual unknown (type:check mystery Nat))", "good",
         [error, "(ok True)"], "0", "5", status=1)
    r.check("""
        (: pending (-> Nat Nat))
        (: exact (-> Nat Nat)) (= (exact 3) 7)
        (: Square (-> Nat Shape))
        (: Tile (Inductive 0 (Sort 0) (Constructors (tile (Pi n Nat Tile)))))
        (: area (-> Tile Nat)) (= (area (tile $n)) (* $n $n))
        !(pending 4) !(exact 3) !(Square 4) !(area (tile 4))
        !(let $s (search (area (tile 4))) (take $s 9))
    """, "(pending 4)", "7", "(Square 4)", "16", "(Page (16) complete)")
    r.check("""
        (: Box (Inductive 0 (Sort 0) (Constructors (box (Pi n Nat Box)))))
        (= (open (box $n)) $n)
        (: open (-> Box Nat))
        !(== (open (box 4)) 4)
        !(case (open (box 4)) ((4 four) ($x other)))
    """, "True", "four")
    r.check("""
        (: Shape Type) (: Square (-> Nat Shape))
        (: ignore (-> Shape Nat)) (= (ignore $x) 9)
        !(ignore (quote (Square 4)))
        !(ignore (quote (Square True)))
        !(ignore (quote (Square (mystery 3))))
        !(+ 3 2)
    """, "9", "(Error (Square True) (TypeMismatch Shape))",
            "(Residual unknown (type:check (Square (mystery 3)) Shape))", "5", status=1)
    for signature in ("(-> (-> Nat Nat) Nat Nat)", "(-> (-> $a $b) $a $b)"):
        r.check(f"""
            (: apply {signature}) (= (apply $h $x) ($h $x))
            (= (inc $x) (+ $x 1))
            !(apply inc 4)
            !(apply (fn x (+ x 1)) 4)
            !(apply (fn x Nat (+ x 1)) 4)
            (: inc (-> Nat Nat))
            !(apply inc 4)
        """, "5", "5", "5", "5")
    r.check("""
        (: apply (-> (-> Nat Nat) Nat Nat)) (= (apply $h $x) ($h $x))
        !(apply (fn x True) 4)
        !(apply (fn x x) 4)
    """, "(Error (Lam True) (TypeMismatch (-> Nat Nat)))", "4", status=1)
    # Neither a rejected answer nor its continuation may hide other answers.
    error = "(Error 1 (TypeMismatch Bool))"
    r.check("""
        (: pick (-> Bool)) (= (pick) 1) (= (pick) True)
        !(pick)
        !(let $job (search (pick)) (take $job 3 20000))
        !(let $x (pick) (add-atom &self (got $x)))
        !(match &self (got $x) $x)
        !(later)
    """, ["True", error], f"(Page (True {error}) complete)", ["()", error],
            "True", "(later)", status=1)
    r.check("""
        !(import! &self develop (develop))
        !(develop &self (quote (
            (data Shape (Square Nat)) (area : Shape -> Nat)
            (= (area (Square $n)) $n))))
        !(area (Square 4))
        !(type:infer (area (Square 4)))
        !(type:check (area (Square 4)) Nat)
        !(area (Square True))
        !(area (Square 5))
        !(remove-atom &self (= (area (Square $n)) $n))
        !(add-atom &self (= (area (Square $n)) True))
        !(area (Square 4))
        !(car-atom (type:check (area (Square 4)) Nat))
        !(car-atom (type:check (Ref area (Square 4)) Nat))
        !(later)
    """, "()", "((area Accepted))", "4", "(Typed Nat)", "(Checked Nat)",
            "(Error (Square True) (TypeMismatch Shape))", "5", "()", "()",
            "(Error True (TypeMismatch Nat))", "Rejected", "Checked", "(later)", status=1)


def arrow_checks(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    two = "(succ (succ zero))"
    three = f"(succ {two})"
    r.check((root / "arrow_checks.metta").read_text(),
            two, three, "(succ zero)", [two, three], f"(Normal Nat {two})",
            "(Typed (Pi Nat Nat))", "(Ref plus-one zero)")
    paired_presentations(r, root, "typed_readings", "8", "(Typed Nat)",
                         "(Rejected type-mismatch (type:check (warmer 7) Bool))",
                         ["8", "5", "8"], ["9", "6", "9"],
                         ["(audit 9)", "(reading 9)"],
                         "()", "(Page () waiting)", "()", "(Page () waiting)", "True",
                         "(Page () waiting)",
                         "(Page ((Samples 9 (calibrate 3) (audit (calibrate 5))) "
                         "(Samples 9 (calibrate 3) (reading (calibrate 5)))) complete)", "1",
                         "(Residual equation-pattern (type:check (calibrate 5) Nat))",
                         ["(audit 6)", "(reading 6)"])
    for signature in ("(Pi n Nat Nat)", "(-> Nat Nat)"):
        source = f"(: shift {signature}) (= (shift $n) (+ $n 1))"
        r.check(source + """
            !(shift 7) !(shift zero) !(shift (succ zero)) !(shift (shift 3))
            !(shift 18446744073709551616)
            !(type:infer (shift 7)) !(type:check (shift 7) Nat (Levels 0 0 0))
            !(type:infer (fn x Nat (shift x)))
            !(type:infer (shift True)) !(type:infer (shift -1))
            !(let (Elaborated $t $p) (type:elaborate (shift 2)) (type:normal $p))
            !(type:equal Nat (shift 1) 2)
            !(type:infer (Ref shift 1))
        """, "8", "1", "2", "5", "18446744073709551617", "(Typed Nat)", "(Checked Nat)",
                "(Typed (Pi Nat Nat))", "(Rejected type-mismatch (type:infer (shift True)))",
                "(Rejected type-mismatch (type:infer (shift -1)))", f"(Normal Nat {three})",
                "(Residual unknown (type:equal Nat (shift 1) 2))",
                "(Residual unknown-definition (type:infer (Ref shift 1)))")
        for n in (0, 1, 7, 31, 32, 33, 99):
            r.check(source + f" !(shift {n}) !(type:check (shift {n}) Nat)", str(n+1), "(Checked Nat)")
    r.check("""
        (= (twice $x) (+ $x $x))
        !(type:infer (twice 3)) !(twice 3)
        !(type:normal (App (fn x Number (+ x x)) 5))
        !(type:equal Number (App (fn x Number (+ x x)) 5) 10)
        !(type:equal Number (App (fn x Number (+ x x)) 5) 9)
        !(type:check (twice 3) Number (Levels 0 0 0))
    """, "(Typed Number)", "6", "(Normal Number 10)", "(Equal Number)",
            "(Rejected not-convertible (type:equal Number (App (Lam Number (+ (idx 0) (idx 0))) 5) 9))",
            "(Residual ground-type (type:check (twice 3) Number (Levels 0 0 0)))")
    r.check("""
        (: Colour (Inductive 0 (Sort 0) (Constructors (red Colour))))
        (: k (-> Colour Colour)) (= (k $c) $c)
        !(k red) !(type:infer (k red)) !(type:infer (k True))
        (: before (Pi x Nat (Pi y Nat Nat))) (= (before $b $a) $b)
        !(let (Elaborated $T $p) (type:elaborate (before 1 2)) (type:normal $p))
        (: proof (Pi n Nat (Id Nat n n))) (= (proof $x) (Refl $x))
        !(type:check (proof 2) (Id Nat 2 2)) !(type:check (proof 2) (Id Nat 2 3))
    """, "red", "(Typed Colour)", "(Rejected type-mismatch (type:infer (k True)))",
            "(Normal Nat (succ zero))", f"(Checked (Id Nat {two} {two}))",
            "(Rejected type-mismatch (type:check (proof 2) (Id Nat 2 3)))")
    # Check every declaration against its current body, even through a caller.
    r.check("""
        (: inc (-> Nat Nat)) (: next (Pi n Nat Nat))
        (= (inc $x) (succ $x)) (= (next $x) (inc (inc $x)))
        !(type:infer (next 4))
        !(remove-atom &self (= (inc $x) (succ $x)))
        !(type:infer (next 4))
        !(add-atom &self (= (inc $x) True))
        !(type:infer (next 4))
    """, "(Typed Nat)", "()", "(Residual unknown (type:infer (next 4)))", "()",
            "(Rejected type-mismatch (type:infer (next 4)))")
    r.check("""
        (: bad (-> Nat Bool)) (= (bad $x) (+ $x 1))
        !(type:infer (bad 7))
        (: more (-> Nat Nat)) (= (more $n) (more $n))
        !(type:infer (more 1))
        (: two (-> Nat Nat)) (= (two $x) $x) (= (two $x) True)
        !(type:infer (two 1))
        (: push (-> Nat Nat)) (= (push $n) (add-atom &self touched))
        !(type:check (push 3) Nat) !(count (reify (match &self touched yes)))
    """, "(Rejected type-mismatch (type:infer (bad 7)))",
            "(Residual recursive-equation (type:infer (more 1)))",
            "(Residual equation-pattern (type:infer (two 1)))",
            "(Residual unknown (type:check (push 3) Nat))", "0")
    r.check("""
        (: prev (-> Nat Nat)) (= (prev zero) 42) (= (prev (succ $n)) $n)
        !(prev 0) !(prev 3) !(prev (succ (succ (succ zero))))
        !(prev (+ zero zero)) !(prev 32) !(prev 33) !(prev 34) !(prev 18446744073709551616)
        (: witnessed (Pi n Nat (Pi h (Id Nat n n) Nat))) (= (witnessed $n $h) $n)
        !(witnessed 3 (Refl 3)) !(witnessed 3 (Refl 2))
    """, "42", "2", two, "42", "31", "32", "33", "18446744073709551615", "3",
            f"(Error (Refl 2) (TypeMismatch (Id Nat {three} {three})))", status=1)
    # A shorter equation must still produce a function of the residual type.
    r.check("""
        (: konst (Pi n Nat (Pi m Nat Nat)))
        (= (konst $n) (fn m True))
        !(App (konst zero) zero)
    """, "(Error (Lam True) (TypeMismatch (Pi Nat Nat)))", status=1)
    r.check("""
        (: liar (Pi n Nat (Pi m Nat (Id Nat m m)))) (= (liar $n) (fn m (Refl zero))) !(App (liar zero) zero)
    """,
            "(Error (Lam (Refl zero)) (TypeMismatch (Pi Nat (Id Nat (idx 0) (idx 0)))))", status=1)
    r.check("""
        (: mk (Pi n Nat (Pi m Nat (Id Nat m m)))) (= (mk $n) (fn m (Refl $n))) !(mk zero)
    """,
            "(Error (Closure (Env zero) (Lam (Lam (Refl (idx 1))))) "
            "(TypeMismatch (Pi Nat (Id Nat (idx 0) (idx 0)))))", status=1)
    r.check("""
        (: keep (Pi n Nat (Pi m Nat Nat))) (= (keep $n) (fn m $n)) !(App (keep True) (succ zero))
    """, "(Error True (TypeMismatch Nat))", status=1)
    r.check("""
        (: mk (Pi n Nat (Pi k Bool (Pi m Nat (Sigma i Nat Bool))))) (= (mk $n $y) (fn m (Pair $n $y))) !(App (mk (succ zero) True) zero)
    """, "(Pair (succ zero) True)")
    r.check("""
        (: stage (Pi n Nat (Pi m Nat (Pi z Nat (Id Nat n n))))) (= (stage $n) (fn m (fn x (Refl $n)))) !(App (App (stage zero) zero) zero)
    """, "(Refl zero)")
    r.check("""
        (: fn2 (Pi n Nat (Pi m Nat Nat))) (= (fn2 $n $m) (succ $m)) !(fn2 zero)
    """, "(fn2 zero)")
    r.check("""
        (: f (Pi n Nat Nat)) (= (f $n) $n) !(let $s f ($s zero))
    """, "zero")
    r.check("""
        (: tap (Pi n Nat (Pi m Nat Nat))) (= (tap $n) (fn m (succ m))) (= (succ $n) True) !(App (tap zero) zero)
    """, "(succ zero)")
    # Looking at the returned function or passing it on must not drop
    # the domain check. Each input must still be evaluated exactly once.
    error = "(Error (App (Ann (Pi Nat Nat) (Lam (idx 0))) True) type-mismatch)"
    r.check("""
        !(App (Ann (Pi x Nat Nat) (fn x x)) True)
    """, error)
    r.check("""
        (: appwrong (Pi f (Pi n Nat Nat) Bool)) (= (appwrong $f) (App $f True)) !(appwrong (fn x x))
    """, error)
    r.check("""
        (: left (Pi n Nat (Sigma t Nat (Pi m Nat Nat)))) (= (left $n) (Pair zero (fn x $n))) !(App (Snd (left zero)) True)
    """,
            "(Error (App (Ann (Pi Nat Nat) (Lam zero)) True) type-mismatch)")
    r.check("""
        (: use (Pi f (Pi n Nat Nat) Nat))
        (: use (Pi f (Pi n Bool Bool) Nat))
        (= (use $f) zero)
        !(use (fn x x))
    """, "(Error (use (Lam (idx 0))) AmbiguousArgumentConversion)")
    r.check("""
        (: use (Pi f (Pi n Nat Nat) Nat))
        (: use (Pi f (Pi n Bool Bool) Nat))
        (= (use $f) zero)
        !(use (fn x Bool x))
    """, "zero")


def pattern_equations(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    paired_presentations(r, root, "typed_patterns", "5", "(Typed Nat)",
                         "(Normal Nat (succ (succ (succ (succ (succ zero))))))", "2",
                         "(Rejected type-mismatch (type:infer (broken red)))")
    colour = "(: Colour (Inductive 0 (Sort 0) (Constructors (red Colour) (blue Colour))))"
    r.check(colour + """
        (: score (-> Colour Nat))
        (= (score red) 1)
        !(score red) !(type:infer (score red))
        !(add-atom &self (= (score blue) 2))
        !(type:infer (score red))
        !(add-atom &self (= (score red) 3))
        !(score red) !(type:infer (score red))
        !(remove-atom &self (= (score red) 3))
        !(type:infer (score blue))
    """, "1", "(Residual equation-coverage (type:infer (score red)))",
            "()", "(Typed Nat)", "()", ["1", "3"],
            "(Residual equation-overlap (type:infer (score red)))", "()", "(Typed Nat)")
    # A constructor may occur in either argument. The untouched argument
    # is either captured by the method or supplied to the induction result.
    for base, step in (("(sum zero $m) $m", "(sum (succ $n) $m) (succ (sum $n $m))"),
                       ("(sum $m zero) $m", "(sum $m (succ $n)) (succ (sum $m $n))")):
        for rows in ((base, step), (step, base)):
            r.check(f"""
                (: sum (-> Nat Nat Nat)) (= {rows[0]}) (= {rows[1]})
                !(sum 2 3) !(type:infer (sum 2 3))
                !(type:check (sum 2 3) Nat (Levels 0 0 0))
                !(let (Elaborated $t $body) (type:elaborate (sum 2 3)) (type:normal $body))
                !(type:equal Nat (sum 2 3) 5)
            """, "(succ (succ (succ (succ (succ zero)))))", "(Typed Nat)", "(Checked Nat)",
                    "(Normal Nat (succ (succ (succ (succ (succ zero))))))",
                    "(Residual unknown (type:equal Nat (sum 2 3) 5))")
    r.check("""
        (: fixed (Pi n Nat (Id Nat n n)))
        (= (fixed zero) (Refl zero))
        (= (fixed (succ $n)) (Refl (succ $n)))
        !(type:infer (fixed 2))
        !(type:check (fn n (fixed n)) (Pi n Nat (Id Nat n n)))
        (: bad (-> Nat Nat)) (= (bad zero) zero) (= (bad (succ $n)) (bad (succ $n)))
        !(type:infer (bad zero))
    """, "(Typed (Id Nat (succ (succ zero)) (succ (succ zero))))",
            "(Checked (Pi Nat (Id Nat (idx 0) (idx 0))))",
            "(Residual recursive-equation (type:infer (bad zero)))")
    # Descend under a returned binder. The checked function value owns
    # its elaboration even when a call in a later equation is revised.
    r.check("""
        (: step (Pi n Nat (Pi x Nat Nat)))
        (= (step zero) (fn x x))
        (= (step (succ $n)) (fn x (succ (App (step $n) x))))
        !(type:infer (step 3))
        !(App (step 3) zero)
        !(let (Elaborated $T $p) (type:elaborate (step 3)) (type:normal (App $p zero)))
        (: inc (Pi n Nat Nat))
        (= (inc $x) (succ $x))
        (: cover (Pi n Nat (Pi x Nat Nat)))
        (= (cover $n) (fn x (inc $n)))
        !(bind! &version (cover 1))
        !(App &version zero)
        !(remove-atom &self (= (inc $x) (succ $x)))
        !(add-atom &self (= (inc $x) $x))
        !(App &version zero)
        !(App (cover 1) zero)
        !(type:normal (inc zero))
    """, "(Typed (Pi Nat Nat))", "(succ (succ (succ zero)))",
            "(Normal Nat (succ (succ (succ zero))))", "()", "(succ (succ zero))", "()", "()",
            "(succ (succ zero))", "(succ zero)", "(Normal Nat zero)")
    vector = """(: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
        (Constructors (nil (Pi A (Sort 0) (Vec A zero)))
                      (cons (Pi A (Sort 0) (Pi k Nat (Pi a A (Pi t (Vec A k) (Vec A (succ k))))))))))
    """
    width = """
        (: width (Pi A (Sort 0) (Pi n Nat (Pi xs (Vec A n) Nat))))
        (= (width $A zero (nil $A)) zero)
        (= (width $A (succ $k) (cons $A $k $x $xs)) (succ (width $A $k $xs)))
    """
    r.check(vector + width + """
        !(width Nat 1 (cons Nat 0 0 (nil Nat)))
        !(type:infer (width Nat 1 (cons Nat 0 0 (nil Nat))))
        (: vmap (Pi A (Sort 0) (Pi B (Sort 0) (Pi f (Pi x A B) (Pi n Nat (Pi v (Vec A n) (Vec B n)))))))
        (= (vmap $A $B $f zero (nil $A)) (nil $B))
        (= (vmap $A $B $f (succ $k) (cons $A $k $x $xs))
           (cons $B $k (App $f $x) (vmap $A $B $f $k $xs)))
        !(vmap Nat Nat (fn i Nat (succ i)) 1 (cons Nat 0 0 (nil Nat)))
        !(let (Elaborated $T $p)
           (type:elaborate (vmap Nat Nat (fn i Nat (succ i)) 1 (cons Nat 0 0 (nil Nat))))
           (type:normal $p))
    """, "(succ zero)", "(Typed Nat)", "(cons Nat zero (succ zero) (nil Nat))",
            "(Normal (Vec Nat (succ zero)) (cons Nat zero (succ zero) (nil Nat)))")
    for old, new, verdict in (
        ("(width $A $k $xs)", "(width $A zero $xs)", "Residual recursive-index"),
        ("(succ $k) (cons", "zero (cons", "Residual equation-indices"),
        ("(nil $A)", "(nil Nat)", "Residual equation-parameters"),
        ("(succ (width $A $k $xs))", "True", "Rejected type-mismatch"),
    ):
        claim = "(type:infer (width Nat zero (nil Nat)))"
        r.check(vector + width.replace(old, new) + "!" + claim, f"({verdict} {claim})")


def implicit_arguments(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    paired_presentations(r, root, "implicit_arguments",
            "(Inferred Clock (Typed Clock))", "(Normal Clock tick)", "(Typed (Pi Clock Clock))",
            "(CheckedAgain Clock (Checked Clock))", "(Found Clock Nat (Typed Clock))",
            "(Normal Clock tick)", "(Conflict Variable Residual)",
            "(Rejected type-mismatch (type:infer (Ref id Nat tick)))",
            "(Carrier Clock (Typed (Sort 0)))",
            "(Replay (Ref can Clock (Ref turns) (Ref is-tock) tick) (Checked (Sort 0)) Rejected)",
            "(Normal Clock tock)",
            "(Normal (Tick-tock tick tock) forth)", "Rejected", args=("--quiet",))
    paired_presentations(r, root, "observations/implicit_indices",
            "Pi", "(Checked (Id Nat zero zero))", "(Checked (Id Nat zero zero))",
            "(Checked (Id Nat (succ zero) (succ zero)))",
            "(Normal (Id Nat zero zero) (Refl zero))", "Rejected", "Rejected",
            "(Checked (Pi Nat (Pi Nat (Pi (Id Nat (idx 1) (idx 0)) (Id Nat (idx 2) (idx 2))))))",
            "Rejected",
            "(Checked (Pi Nat (Pi Nat (Pi (Id Nat (idx 1) (idx 0)) (Id Nat (succ (idx 2)) (succ (idx 1)))))))",
            "(Checked (Pi Nat (Pi Nat (Pi (Id Nat (idx 1) (idx 0)) (Id Nat (idx 1) (idx 2))))))",
            "(Normal Nat (succ zero))", "(Checked (Pi Nat (Pi (Mark (idx 0)) Nat)))",
            "Rejected", "(Typed (Pi (Mark zero) Nat))", "(Typed (Pi Nat Nat))",
            "Rejected", "Rejected", args=("--quiet",))
    # One missing field need not be the first. The proof supplies x.
    # Its carrier is behind Alias, so A still has to be written.
    r.check("""
        (: Alias (Definition (Pi A (Sort 0) (Sort 0)) (fn A A)))
        (: select (Definition (Pi A (Sort 0) (Pi x A (Pi p (Id (Ref Alias A) x x) A)))
           (fn A (fn x (fn p x)))))
        !(type:normal (Ann Nat (Ref select Nat (Refl zero))))
        !(car-atom (type:check (Ref select (Refl zero)) Nat))
        !(car-atom (type:check (Ref select Bool (Refl zero)) Bool))
        !(type:check (fn n (Ref select Nat (Refl n))) (Pi i Nat Nat))
        (: tag (Definition (Pi A (Sort 0) (Pi B (Sort 0) (Pi y B B))) (fn A (fn B (fn y y)))))
        !(type:normal (Ref tag Nat zero))
        !(car-atom (type:check (Ref tag Nat zero) Bool))
        """, "(Normal Nat zero)", "Rejected", "Rejected", "(Checked (Pi Nat Nat))",
        "(Normal Nat zero)", "Rejected", args=("--quiet",))
    # A free logical variable must remain free on any failed proposal.
    # An omitted local argument, in contrast, can mention the current binder.
    r.check("""
        (: Clock (Inductive 0 (Sort 0) (Constructors (tick Clock) (tock Clock))))
        (: id (Definition (Pi A (Sort 0) (Pi x A A)) (fn A (fn x x))))
        (: box (Definition (Pi A (Sort 0) (Pi x A (Sigma y A A))) (fn A (fn x (Pair x x)))))
        (: erase (Definition (Pi A (Sort 0) (Sort 0)) (fn A Clock)))
        (: hidden (Definition (Pi A (Sort 0) (Pi x (Ref erase A) Clock)) (fn A (fn x x))))
        !(let $t (type:check (Ref id $a tick) $a) (CheckedAt $a $t))
        !(let $t (type:check (Ref box $a tick) (Sigma y $a $a)) (CheckedAt $a $t))
        !(let $t (type:check (Ref id $a tick) Nat) (Unchanged (get-metatype $a) (car-atom $t)))
        !(let $t (type:infer (Ref id $a (Sort 0))) (Unchanged (get-metatype $a) (car-atom $t)))
        !(let $t (type:infer (Ref hidden $a tick)) (Unchanged (get-metatype $a) (car-atom $t)))
        !(type:infer (Ref id (Sort 0)))
        !(type:check (fn A (fn x (Ref id x))) (Pi A (Sort 0) (Pi x A A)))
        !(let $t (type:check (fn A (fn x (Ref id $a x))) (Pi A (Sort 0) (Pi x A A))) (Unchanged (get-metatype $a) (car-atom $t)))
        !(type:infer (Ref id $a 3))
        !(type:normal (Ref id (Ref id zero)))
        !(type:infer (Ref id (quote tick)))
        !(type:infer (Ref id ? tick))
        !(type:infer (Ref id _ tick))
        !(let $t (type:infer (Ref id $a $x)) (Unchanged (get-metatype $a) (car-atom $t)))
        !(let $t (type:infer (App (App (Ref id) $a) tick)) (Found $a $t))
        !(let $t (type:infer (Ref id $a tick)) (let $p (type:infer (Ref id $a zero)) (Together $a (car-atom $t) (car-atom $p))))
        !(type:normal (fn x Clock (Ref id x)))
    """, "(CheckedAt Clock (Checked Clock))", "(CheckedAt Clock (Checked (Sigma Clock Clock)))",
            "(Unchanged Variable Residual)", "(Unchanged Variable Residual)", "(Unchanged Variable Residual)",
            "(Rejected type-mismatch (type:infer (Ref id (Sort 0))))",
            "(Checked (Pi (Sort 0) (Pi (idx 0) (idx 1))))", "(Unchanged Variable Residual)",
            "(Typed Number)", "(Normal Nat zero)", "(Typed (Code Clock))",
            "(Residual unknown (type:infer (Ref id ? tick)))",
            "(Residual unknown (type:infer (Ref id _ tick)))", "(Unchanged Variable Residual)",
            "(Found Clock (Typed Clock))", "(Together Clock Typed Rejected)",
            "(Normal (Pi Clock Clock) (Lam Clock (idx 0)))")
    r.check("""
        !(import! &self vectors (Vec Cons Nil))
        (: at-one (Definition (Pi A (Sort 0) (Pi v (Vec A (succ zero)) (Vec A (succ zero))))
            (fn A (fn v v))))
        !(type:infer (Ref at-one (Cons Nat zero zero (Nil Nat))))
        !(let $t (type:infer (Ref at-one $A (Cons Nat zero zero (Nil Nat)))) (Answer $A $t))
        !(let $t (type:infer (Ref at-one $A (Nil Nat))) (Unchanged (get-metatype $A) (car-atom $t)))
        !(type:infer (Ref at-one (Nil Nat)))
        !(type:normal (Ref at-one (Cons Bool 0 True (Nil Bool))))
    """, "(Typed (vectors::Vec Nat (succ zero)))", "(Answer Nat (Typed (vectors::Vec Nat (succ zero))))",
            "(Unchanged Variable Residual)", "(Rejected type-mismatch (type:infer (Ref at-one (vectors::Nil Nat))))",
            "(Normal (vectors::Vec Bool (succ zero)) (vectors::Cons Bool zero True (vectors::Nil Bool)))",
            args=("--quiet",))
    deep = "(Ref id " * 64 + "zero" + ")" * 64
    r.check("(: id (Definition (Pi A (Sort 0) (Pi x A A)) (fn A (fn x x)))) "
            f"!(type:infer {deep})", "(Typed Nat)")


def local_regions(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    clock = (root / "clock_region.metta").read_text()
    paired_presentations(r, root, "clock_region", "((next Accepted) (back Accepted))",
            "(Lam Clock (Ref next (Ref next (idx 0))))", "(Lam Clock (idx 0))",
            "Reusable", "(Recompute (Lam Clock (Ref next (Ref next (idx 0)))))",
            "(Recompute (Lam Clock (Ref next (Ref next (idx 0)))))",
            "(Outside different-forms)", "(Evidence (Lam Clock (Ref back (idx 0))) Checked)",
            "Rejected", "(Refused orientation next)", "(Refused missing-law alleged)",
            "(Outside different-forms)", "(Carried Checked (Normal (Id Clock tick tick) (Refl tick)) Rejected)",
            "((Edge tick tock True False True Checked) (Edge tock tick True False True Checked))",
            "(Outside foundation cyclic)",
            "matches", "different", "1", "0", "-1", "(Executions 3 0 0 native)",
            args=("--quiet",))
    # Count from the opposite end to the reader. A pair of different
    # names stays visible, even when both functions agree at some inputs.
    prelude = clock.split("!(bind! &clock")[0] + """
        (: stay (Definition (Pi c Clock Clock) (fn c c)))
        (: fixed (Definition (Pi c Clock (Id Clock (Ref stay (Ref stay c)) c)) (fn c (Refl c))))
        (: reversed (Definition (Pi c Clock (Id Clock c (Ref next (Ref next c))))
            (fn c (Ref identity::sym Clock (Ref next (Ref next c)) c (Ref back c)))))
        !(bind! &m (region:freeze))
        !(bind! &time (region:open &m Time Clock (quote (back fixed))))
    """
    def word(operators, base):
        for op in reversed(operators):
            base = f"(Ref {op} {base})"
        return base

    accepted = "((next Accepted) (back Accepted))"
    # Move along a composite path. The destination index sits under the
    # value binder. Two clocks with different times still have different fibres.
    r.check(prelude + """
        (= (move $family $left $right)
           (region:derive &m &time (quote (type:transport $family $left $right))))
        !(bind! &read (quote (fn i Clock (Id Clock i tock))))
        !(bind! &two (quote (fn x Clock (Ref next (Ref next x)))))
        !(bind! &four (quote (fn x Clock (Ref next (Ref stay (Ref stay (Ref next x)))))))
        !(bind! &zero (quote (fn y Clock y)))
        !(let (Derived (Checked $t) $p) (move &read &four &two)
           (Round (car-atom (type:check $p $t))
                  (type:normal (App (App $p tock) (Refl tock)))
                  (car-atom (type:infer (App (App $p tick) (Refl tick))))))
        !(let (Derived (Checked $t) $p) (move &read &two &zero)
           (type:normal (App (App $p tock) (Refl tock))))
        !(move &read &four (quote (fn x Clock (Ref next x))))
        !(move (quote (fn i Clock i)) &two &zero)
        !(move &read &two (quote (fn i Nat i)))
        !(move &read (quote (fn x Clock (Ref missing x))) (quote (fn y Clock (Ref missing y))))
        !(move &read &zero tick)
        (: midnight (Definition Clock tick))
        !(bind! &new (region:freeze))
        !(region:derive &new &time (quote (type:transport (fn i Clock (Id Clock i tick))
             (fn c Clock c) (fn c Clock (Ref next (Ref next c))))))
    """, accepted, "(Round Checked (Normal (Id Clock tock tock) (Refl tock)) Rejected)",
        "(Normal (Id Clock tock tock) (Refl tock))", "(Outside different-forms)",
        "(Refused derivation)", "(Refused carrier)", "(Refused derivation)",
        "(Outside function)", "(Refused changed-signature)", args=("--quiet",))
    # Compare every pair of two-law regions. The returned separating
    # context must separate them even after re-normalizing the old
    # answer when the client asks only for conversion.
    regions = {"none": (), "one": ("back",), "other": ("fixed",), "both": ("fixed", "back")}
    scopes = "".join(f"!(bind! &{key} (region:open &m {key} Clock (quote ({' '.join(names)}))))\n"
                     for key, names in regions.items())
    for source, target in product(regions, repeat=2):
        a, b = map(set, (regions[source], regions[target]))
        questions, answers = [], [accepted]
        for demand, reusable in (("Conversion", a <= b), ("Normal", a == b)):
            questions.append(f"""
                !(case (region:reuse &m &{source} &{target} {demand})
                    ((Reusable Reusable)
                     ((Recompute $probe)
                      (let* (((Derived (Normal $x) $p)
                               (region:derive &m &{source} (quote (type:normal $probe))))
                             ((Derived (Normal $y) $q)
                               (region:derive &m &{target} (quote (type:normal $probe))))
                             ((Derived (Normal $z) $s)
                               (region:derive &m &{target} (quote (type:normal $x)))))
                        (Differs (not (== (if (== {demand} Normal) $x $z) $y)))))))
            """)
            answers.append("Reusable" if reusable else "(Differs True)")
        r.check(prelude + scopes + "".join(questions), *answers, args=("--quiet",))
    r.check(prelude + scopes + """
        !(region:reuse &m &time &both Normal)
        !(region:reuse &m &time &time Proof)
        !(region:reuse &m &time (region:open &m Numbers Nat ()) Normal)
        !(let (Region $key $name $T $_laws) &time
           (region:reuse &m &none (quote (Region $key $name $T (alleged))) Conversion))
        (: later (Definition Nat zero))
        !(bind! &later (region:freeze))
        !(region:reuse &later (region:open &later Now Clock ()) &time Conversion)
    """, accepted, "Reusable", "(Outside observation)", "(Refused carrier)",
            "(Refused missing-law alleged)", "(Refused changed-signature)", args=("--quiet",))
    r.check(prelude + """
        (: again (Definition (Pi c Clock (Id Clock (Ref next (Ref next c)) c))
                             (fn c (Ref back c))))
        !(bind! &two (region:freeze))
        !(region:reuse &two (region:open &two First Clock (quote (back)))
                             (region:open &two Second Clock (quote (again))) Normal)
    """, accepted, "Reusable", args=("--quiet",))
    for size in range(6):
        queries, goals = [], [accepted]
        for names in product(("next", "stay"), repeat=size):
            stack = []
            for name in names:
                if stack and stack[-1] == name:
                    stack.pop()
                else:
                    stack.append(name)
            term, target = word(names, "c"), word(stack, "c")
            queries.append(f"""
                !(let (Derived (Normal $value) $p)
                       (region:derive &m &time (quote (type:normal (fn c Clock {term}))))
                   (Answer $value
                     (car-atom (type:check $p (Pi c Clock (Id Clock {term} {target}))))))
            """)
            goals.append(f"(Answer (Lam Clock {word(stack, '(idx 0)')}) Checked)")
        r.check(prelude + "\n".join(queries), *goals, args=("--quiet",))

    r.check(prelude + """
        !(region:open &m Time Clock (quote (reversed)))
        !(region:open &m Time Clock (quote (back back)))
        !(region:open &m Time Nat (quote (back)))
        !(region:open &m Time Clock (quote (missing)))
        !(bind! &attempt (quote (type:check (fn c Clock (Refl c))
                  (Pi c Clock (Id Clock (Ref next (Ref next c)) c)))))
        !(let (Region $key $name $T $_laws) &time
           (region:derive &m (quote (Region $key $name $T (alleged))) &attempt))
        !(region:derive &m &time (quote (type:check (fn c Clock (Refl tick))
                          (Pi c Clock (Id Clock (Ref next (Ref next c)) c)))))
        !(region:derive &m &time (quote (type:normal (fn c Clock (Ref missing c)))))
        !(let (Derived (Checked $t) $p) (region:derive &m &time &attempt)
           (Pair (car-atom (type:check $p $t))
                 (car-atom (type:check $p (Pi c Clock (Id Clock (Ref next c) c))))))
        (: later (Definition Nat zero))
        !(bind! &m2 (region:freeze))
        !(region:derive &m2 &time &attempt)
        !(car-atom (region:derive &m &time &attempt))
        !(car-atom (region:derive &m2 (region:open &m2 Time Clock (quote (back))) &attempt))
    """, accepted, "(Refused orientation reversed)", "(Refused duplicate next)",
            "(Refused orientation back)", "(Refused missing-law missing)",
            "(Refused missing-law alleged)", "(Outside different-forms)", "(Refused derivation)",
            "(Pair Checked Rejected)", "(Refused changed-signature)", "Derived", "Derived",
            args=("--quiet",))


def signature(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check("""
        (: f (Definition (Pi x Nat Nat) (fn x (succ x))))
        !(type:infer (quote (Ref f True)))
        !(type:normal (CodeApp (quote (Ref f)) (quote zero)))
        !(type:normal (Unquote (CodeApp (quote (Ref f)) (quote zero))))
        !(type:infer (fn x Nat (quote (Ref f x))))
        !(type:equal (Code Nat) (quote (Ref f zero)) (quote (succ zero)))
    """, "(Rejected type-mismatch (type:infer (quote (Ref f True))))",
            "(Normal (Code Nat) (quote (App (Ref f) zero)))", "(Normal Nat (succ zero))",
            "(Rejected stage-capture (type:infer (Lam Nat (quote (Ref f (idx 0))))))",
            "(Rejected not-convertible (type:equal (Code Nat) (quote (Ref f zero)) "
            "(quote (succ zero))))")
    r.check("""
        !(type:infer (Fst (Pair zero (Ann Nat True))))
        !(type:infer (Fst (Pair zero (unrecognized v))))
        !(type:infer (fn n Nat (Snd (Pair True (Refl n)))))
    """, "(Rejected type-mismatch (type:infer (Fst (Pair zero (Ann Nat True)))))",
            "(Residual unknown (type:infer (Fst (Pair zero (unrecognized v)))))",
            "(Typed (Pi Nat (Id Nat (idx 0) (idx 0))))")
    r.check((root / "opaque.metta").read_text(),
            "(Typed (Id Nat zero zero))",
            "(Normal (Id Nat zero zero) (App (Ref proof) zero))",
            "(Rejected not-convertible (type:equal (Id Nat zero zero) "
            "(Ref proof zero) (Ref proof2 zero)))",
            "(Rejected not-convertible (type:equal (Id Nat zero zero) (Ref proof zero) (Refl zero)))",
            "(Checked (Pi Nat (Id Nat (idx 0) (idx 0))))",
            "(Typed (Code (Id Nat zero zero)))",
            "(Normal (Id Nat zero zero) (App (Ref proof) zero))",
            "(Elaborated (Pi Nat (Id Nat (idx 0) (idx 0))) (Ref proof))",
            "(Elaborated (Id Nat zero zero) (Ann (Id Nat zero zero) (App (Ref proof) zero)))")
    for body, why in [
        ("(Opaque (Id Nat zero (succ zero)) (Refl zero))", "Rejected endpoints"),
        ("(Definition Nat (Unquote (quote (Ref x))))", "Residual unknown-definition"),
        ("(Opaque (Code Nat) (quote (Ref x)))", "Residual unknown-definition"),
        ("(Opaque Nat True)", "Rejected type-mismatch"),
        ("(Opaque Nat (Ref later))", "Residual unknown-definition")]:
        r.check(f"(: x {body}) (: later (Definition Nat zero)) !(type:infer (Ref x))",
                f"({'InvalidSignature' if why.startswith('Rejected') else 'UnresolvedSignature'} "
                f"x {why.split()[1]})")


def equations(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    compiled = ("(: rec.plus (Definition (Pi Nat (Pi Nat Nat)) (Lam (IndG Nat "
                "(Params) (Lam (Pi Nat Nat)) (Cases (Case zero (Lam (idx 0))) "
                "(Case succ (Lam (Lam (Lam (succ (App (idx 1) (idx 0)))))))) (Indices) (idx 0)))))")
    three = "(Answers ((succ (succ (succ zero)))))"
    r.check((root / "equations.metta").read_text(),
            "()", "()", compiled, "()", "()", "()", three, three,
            "(Answers ((Typed (Id Nat (succ (succ zero)) (succ (succ zero))))))",
            "(Unadmitted endpoints)")
    source = """!(import-as! &self equations eqs)
        !(eqs:install (quote (Source (Record (: rec.mix (Pi n Nat (Pi x Nat Nat))))
            (Record (= (rec.mix zero $x) $x)) (Record (= ROW)))))"""
    for head, why in [("(rec.mix (succ $k) $b) (rec.mix $b $k)", "UnsafeBody"),
                      ("(rec.mix (succ $k) $k) zero", "NotCovering"),
                      ("(rec.mix (succ $k) $b) (amb $k $b)", "UnsafeBody"),
                      ("(rec.mix (succ $k) $b) (add-atom &self bad)", "UnsafeBody"),
                      ("(rec.mix zero $b) $b", "NotCovering"),
                      ("(rec.mix (succ $k) $b) $other", "NotCovering"),
                      ("(rec.mix (succ $k)) $k", "ArityMismatch"),
                      ("(rec.mix (succ $k) $b) (rec.mix (succ $k) $b)", "UnsafeBody")]:
        r.check(source.replace("ROW", head), "()", f"(NotTranslated {why})")
    r.check(source.replace("ROW", "(rec.mix (succ $k) $b) True"),
            "()", "(Unadmitted type-mismatch)")


def linked_equations(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    example = (root / "linked_equations.metta").read_text()
    # With no selected reviewer, a live method and a numerical proposal
    # cannot themselves manufacture a positive receipt.
    r.check((root / "linked_review.metta").read_text(), *["()"]*7, "different",
            "(NotReviewed Unavailable)", "Unavailable")

    def nat(n):
        return "(succ " * n + "zero" + ")" * n

    def answers(n):
        return f"(Answers ({nat(n)}))"

    def instructions(a, b):
        return (f"(IntegerMethod (+ *) (Entry 1 0 (Set 1 * (Slot 0) {b}) "
                f"(Set 2 + {a} (Slot 1)) (Return (Slot 2))))")

    r.check(example, *["()"]*7, answers(6), answers(6),
            f"(Answers ((Checked (Id Nat {nat(6)} {nat(6)}))))",
            f"(Answers ((Typed (Id Nat {nat(2)} {nat(2)}))))",
            "(Linked ((Entry rec.times (Map 0 0 0 1)) (Entry rec.plus (Map 0 1 1 0))))",
            "()", "matches", "different", "()", instructions(0, 7), str(7*10**6),
            str(7*(2**63-1)), "(Executions 1 1 0 declined)", "()",
            "(Unadmitted type-mismatch)", answers(2))

    # Reuse the previously authored proof unchanged with the new
    # calling convention. The unwrapped syntax responds to the new
    # signature, but the callable with its module still answers six.
    returned = (root / "returned_functions.metta").read_text()
    results = [*["()"]*2, answers(6), answers(6), "(Fault type-mismatch)",
               "zero", answers(6), "()", "700", "(Executions 1 0 0 native)"]
    r.check(returned, *["()"]*5, *results)
    proof = example[example.index("!(bind! &unit-claim"):example.index("!(module:query")]
    again = returned.replace("!(bind! &m (eqs:install &doc))", proof +
        "!(module:query &m (quote (type:infer (Ref right-unit (succ (succ zero))))))")
    r.check(again, *["()"]*7, f"(Answers ((Typed (Id Nat {nat(2)} {nat(2)}))))", *results)

    # f(n,x)=x+2*n. Fixing seven in the first position gives
    # 14+x, not 7+2*n. Multiplication would hide the error.
    r.check("""
        !(import-as! &self equations eqs)
        !(import-as! &self affine aff)
        !(import! &self link)
        !(bind! &doc (quote (Source
            (Record (: rec.shift (Pi n Nat (Pi m Nat Nat))))
            (Record (= (rec.shift zero) (fn x Nat x)))
            (Record (= (rec.shift (succ $k)) (fn y Nat (succ (succ (App (rec.shift $k) y)))))))))
        !(bind! &m (eqs:install &doc))
        !(bind! &params (link:prepare-many &m (quote ((rec.shift 7) (rec.shift (Depth 7))))))
        !(bind! &method (index-atom &params 1))
        !(map-atom &params $p (aff:apply $p 3))
        !(map-atom &params $p (aff:plan $p))
        !(link:reuse &m rec.shift 7 &method)
        !(link:reuse &m rec.shift (Depth 7) &method)
        !(link:prepare &m rec.shift (Depth -1))
        !(link:prepare &m rec.shift (Depth "a"))
        """, *["()"]*7, "(13 17)", f"({instructions(7, 2)} {instructions(14, 1)})",
            "different", "matches", "BadArgument", "BadArgument")

    # Erasure of inserted references is a left inverse on these
    # clauses. It is not a way of blessing arbitrary Ref syntax.
    r.check(returned.split("!(bind! &twice")[0] + """
        !(let $rows (module:inspect &m)
            (map-atom (quote (2 3 5 6)) $i
               (=alpha (index-atom &doc $i) (eqs:record Recover (index-atom $rows $i)))))""",
            *["()"]*5, "(True True True True)")
    for body in ("(Ref)", "(Ref 1 2)", "(Ref succ y)", "(rec.plus y y)",
                 "($head y)", "((fn x x) y)"):
        r.check(f"""!(import-as! &self equations eqs)
            !(eqs:record Recover (quote (Record (= (rec.foo zero) (fn y Nat {body})))))""",
                "()", "Outside")

    # The outer predecessor is below two binders. Swap arguments at
    # each step so reversing, merging or capturing the slots is visible.
    nested = """
    !(import-as! &self equations eqs)
    !(bind! &doc (quote (Source
      (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
      (Record (= (rec.plus zero $x) $x))
      (Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b))))
      (Record (: rec.nest (Pi n Nat (Pi a Nat (Pi b Nat Nat)))))
      (Record (= (rec.nest zero) (fn a Nat (fn b Nat (rec.plus a a)))))
      (Record (= (rec.nest (succ $k)) (fn k Nat (fn b Nat
          (succ (App (App (rec.nest $k) b) k)))))))))
    !(bind! &m (eqs:install &doc))
    !(module:query &m (quote (App (App (rec.nest zero) (succ zero)) (succ (succ zero)))))
    !(module:query &m (quote (Ref rec.nest zero (succ zero) (succ (succ zero)))))
    !(module:query &m (quote (App (App (rec.nest (succ zero)) (succ zero)) (succ (succ zero)))))
    !(module:query &m (quote (Ref rec.nest (succ zero) (succ zero) (succ (succ zero)))))
    !(module:query &m (quote (App (App (rec.nest (succ (succ zero))) (succ zero)) (succ (succ zero)))))
    !(module:query &m (quote (Ref rec.nest (succ (succ zero)) (succ zero) (succ (succ zero)))))
    """
    r.check(nested, *["()"]*3, *(answers(n) for n in (2, 2, 5, 5, 4, 4)))
    head = nested.split("!(bind! &m")[0]
    for wrong in ("k", "b", "(succ $k)", "zero"):
        bad = head.replace("(rec.nest $k)", f"(rec.nest {wrong})")
        r.check(bad + "!(eqs:install &doc)", "()", "()", "(NotTranslated UnsafeBody)")

    # Linking uses the declared telescope, not a hard-coded pair of
    # arguments. The numerical summary theorem is only for binary Nat.
    r.check("""
        !(import-as! &self equations eqs)
        !(bind! &m (eqs:install (quote (Source
         (Record (: rec.inc (Pi n Nat Nat)))
         (Record (= (rec.inc zero) (succ zero)))
         (Record (= (rec.inc (succ $k)) (succ (rec.inc $k))))
         (Record (: rec.three (Pi a Nat (Pi b Nat (Pi c Nat Nat)))))
         (Record (= (rec.three zero $a $b) (rec.inc $b)))
         (Record (= (rec.three (succ $k) $x $y) (rec.inc (rec.three $k $y $x))))
         (Record (: rec.foo (Pi x Nat Nat)))
         (Record (= (rec.foo zero) zero))
         (Record (= (rec.foo (succ $k)) (rec.three $k (rec.foo $k) (succ $k))))))))
        !(module:query &m (quote (rec.foo (succ (succ (succ zero))))))
        !(module:query &m (quote (Ref rec.foo (succ (succ (succ zero))))))
        """, "()", "()", answers(6), answers(6))

    def definition(name, start, step, reverse=False):
        rows = [f"(Record (= ({name} zero $u) {start}))",
                f"(Record (= ({name} (succ $i) $v) {step}))"]
        if reverse:
            rows.reverse()
        return f"(Record (: {name} (Pi n Nat (Pi m Nat Nat)))) " + " ".join(rows)

    def original(n, x):
        a, b = nat(n), nat(x)
        return " ".join(f"!(module:query &m (quote ({head} {a} {b})))"
                        for head in ("rec.test", "Ref rec.test"))

    setup = "!(import-as! &self equations eqs) !(import-as! &self affine aff) !(import! &self link) "
    plus = definition("rec.sum", "$u", "(succ (rec.sum $i $v))")
    mul = definition("rec.product", "zero", "(rec.sum $v (rec.product $i $v))", True)
    y = "(rec.test $i $v)"
    # Nontrivial coefficients, both clause orders, duplicated use of the
    # parameter, and calls through two different earlier definitions.
    for index, (base, step, start, delta) in enumerate([
        ("$u", f"(rec.sum {y} $v)", lambda x: x, lambda x: x),
        ("(succ zero)", f"(succ (rec.sum $v {y}))", lambda _: 1, lambda x: x+1),
        ("(rec.sum $u $u)", f"(rec.sum (rec.sum $v $v) {y})", lambda x: 2*x, lambda x: 2*x),
        ("zero", f"(rec.sum {y} (rec.product (succ (succ zero)) $v))",
         lambda _: 0, lambda x: 2*x),
        ("(rec.product $u zero)", f"(rec.sum (rec.product {y} (succ zero)) $v)",
         lambda _: 0, lambda x: x),
        ("(succ $u)", f"(rec.sum (rec.product $v zero) {y})", lambda x: x+1, lambda _: 0),
    ]):
        doc = f"{plus} {mul} {definition('rec.test', base, step, index % 2)}"
        source = [setup, f"!(bind! &m (eqs:install (quote (Source {doc}))))"]
        expected = ["()"]*4
        for x in (0, 1, 3):
            source += [f"!(bind! &p (link:prepare &m rec.test {x}))", "!(aff:plan &p)"]
            expected += ["()", instructions(start(x), delta(x))]
            for n in (0, 1, 2):
                v = start(x)
                for _ in range(n):
                    v += delta(x)
                source += [original(n, x), f"!(aff:apply &p {n})"]
                expected += [answers(v), answers(v), str(v)]
            source += ["!(aff:apply &p 999999)", "!(aff:stats &p)"]
            expected += [str(start(x) + 999999*delta(x)), "(Executions 4 0 0 native)"]
        r.check("\n".join(source), *expected)

    # Legal recursion does not imply a constant increment. In the first
    # row both axes are zero for x*y; testing them alone loses the product.
    for base, step, why, value in [
        ("(succ zero)", f"(rec.product $v {y})", "Nonlinear", 4),
        ("(succ zero)", f"(rec.sum {y} {y})", "NotTranslation", 4),
        ("$u", "(rec.test $i (succ $v))", "Outside", 4),
        ("$u", "$i", "Outside", 1),
    ]:
        doc = f"{plus} {mul} {definition('rec.test', base, step)}"
        r.check(setup + f"!(bind! &m (eqs:install (quote (Source {doc})))) "
                "!(link:prepare &m rec.test 2) " + original(2, 2),
                *["()"]*4, why, answers(value), answers(value))

    for doc, why in [
        (f"{mul} {plus}", "UnsafeBody"), (f"{plus} {plus}", "DuplicateName"),
        (plus + " (Record (: rec.orphan Nat))", "ExpectedTwoClauses"),
        (plus + " " + definition("rec.test", "$u", "(rec.sum $v)"), "UnsafeBody"),
        (plus + " " + definition("rec.test", "$u", "(rec.sum $v (rec.test $v $i))"),
         "UnsafeBody"),
        (plus + " " + definition("rec.test", "$u", "(rec.sum $v (amb $v $i))"), "UnsafeBody"),
        (plus + " (Record (: rec.wrap (Pi n Nat (Pi m Nat Nat))))"
                " (Record (= (rec.wrap zero) (fn y Nat (rec.sum zero y))))"
                " (Record (= (rec.wrap (succ $k)) (fn y Nat (rec.sum $k))))", "UnsafeBody"),
    ]:
        r.check(setup + f"!(eqs:install (quote (Source {doc})))", "()", "()", "()", f"(NotTranslated {why})")

    # A nonlinear helper may sit between two compilable functions.
    # A caller that actually needs it cannot acquire its own summary.
    exp = definition("rec.exp", "(succ zero)", "(rec.product $v (rec.exp $i $v))")
    after = definition("rec.test", "zero", "(rec.sum $v (rec.test $i $v))")
    depends = definition("rec.dep", "zero", "(rec.exp $v (rec.dep $i $v))")
    r.check(setup + f"!(bind! &m (eqs:install (quote (Source {plus} {mul} {exp} {after} {depends})))) "
            "!(aff:apply (link:prepare &m rec.product 7) 100) !(link:prepare &m rec.exp 2) "
            "!(aff:apply (link:prepare &m rec.test 42) 100) !(link:prepare &m rec.dep 3)",
            *["()"]*4, "700", "Nonlinear", "4200", "Outside")

    # Repeated requests share the source analysis, not a cursor or counters.
    requests = "((rec.product 4) (rec.sum 3) (rec.product 4) (rec.other 0) malformed (rec.sum -1))"
    r.check(setup + f"!(bind! &m (eqs:install (quote (Source {plus} {mul})))) "
            f"!(bind! &methods (link:prepare-many &m (quote {requests}))) "
            "!(aff:apply (index-atom &methods 0) 10) !(aff:apply (index-atom &methods 1) 10) "
            "!(aff:stats (index-atom &methods 2)) !(aff:stats (index-atom &methods 0)) "
            "!(index-atom &methods 3) !(index-atom &methods 4) !(index-atom &methods 5) "
            "!(link:prepare-many &m ())",
            *["()"]*5, "40", "13", "(Executions 0 0 0 prepared)",
            "(Executions 1 0 0 native)", "Outside", "BadRequest", "BadArgument", "()")

    # The body type alone would be a false positive for linking.
    other = "(Record (: rec.sum (Definition (Pi n Nat (Pi m Nat Nat)) (fn n (fn m m)))))"
    r.check(setup + f"!(bind! &false (module:install (quote (Source {plus} {other})))) "
            "!(link:prepare &false rec.sum 2) "
            f"!(bind! &m (eqs:install (quote (Source {plus} {mul})))) "
            "!(bind! &p (link:prepare &m rec.product 1)) "
            "!(link:review &m rec.sum 0 (quote (IntegerMethod))) "
            "!(link:reuse &m rec.sum 0 &p) !(link:reuse &m rec.sum 2 &p) "
            "!(link:prepare &m rec.missing 0) !(link:prepare &m rec.product -1)",
            *["()"]*4, "MismatchedDefinition", "()", "()", "different", "matches",
            "different", "Outside", "BadArgument")


def indexed_equations(r):
    # Each opening has its own variables. Repeated occurrences within
    # a row refer to one slot, and a slot from another row cannot escape.
    r.check("""
        !(import! &self family-equations (tel:slots tel:fresh tel:cut tel:apply))
        !(tel:slots 0)
        !(tel:slots 3)
        !(let* (($x (tel:fresh 2)) ($y (tel:fresh 2)))
           (scope:generalize (quote (Test $x $y $x))))
        !(let ($a $b $c) (tel:fresh 3)
           (tel:apply (tel:cut (quote ($a $b $c)) (quote (Test $c $a $c))) (quote (one two three))))
        !(let* ((($a $b) (tel:fresh 2)) (($c) (tel:fresh 1)))
           (tel:cut (quote ($a $b)) (quote (Test $a $c))))
    """, "()", "(Contextual 0 (Slots))",
         "(Contextual 3 (lam (lam (lam (Slots (idx 2) (idx 1) (idx 0))))))",
         "(Contextual 4 (lam (lam (lam (lam (Test ((idx 3) (idx 2)) ((idx 1) (idx 0)) ((idx 3) (idx 2))))))))",
         "(Test three one three)", "Escaped")

    root = Path(__file__).resolve().parents[2] / "examples/relay"
    mapping = (root / "indexed_equations.metta").read_text()
    branch = (root / "branch_equations.metta").read_text()
    proof = (root / "length_after_map.metta").read_text()

    def numeral(n):
        return "(succ "*n + "zero" + ")"*n

    def vector(items):
        tail = "(Nil Nat)"
        for i, x in enumerate(reversed(items)):
            tail = f"(Cons Nat {numeral(i)} {numeral(x)} {tail})"
        return tail

    def answer(value):
        return f"(Answers ({value}))"

    one, two = numeral(1), numeral(2)
    witness = answer(f"(Refl {two})")
    r.check(mapping, *["()"]*5, *[answer(vector([1, 2]))]*2,
            answer(f"(Typed (Id (Vec Nat {one}) {vector([2])} {vector([2])}))"),
            "()", "Unavailable")
    r.check(branch, *["()"]*5, *[answer("zero")]*2, *[answer(one)]*2, "()", "Unavailable")
    four = answer(f"(Refl {numeral(4)})")
    r.check(proof + """
        !(survey:finish &m &early (Page () paused))
        !(survey:finish &m &early (Page (unknown) complete))
        """, *["()"]*9, witness, answer(two), answer(two), witness, witness,
            "()", "()", "Checked", "Unavailable", *["()"]*5, "dfs", "()", "()", "()",
            "revalidated", "()", four, "()", "invalidated", four, "Incomplete", "WrongReading")

    # Reordering the rows or renaming their private variables never
    # exchanges the two positions of the element and tail.
    setup = mapping.split("!(bind! &m")[0]
    for reverse in (False, True):
        base = setup.replace("$xs", "$tail").replace("$x", "$item") if reverse else setup
        doc = "(let (Source $hdr $z $s) &doc (quote (Source $hdr $s $z)))" if reverse else "&doc"
        program = [base, f"!(bind! &m (ind:install &vec Vec {doc}))"]
        expected = ["()"]*5
        for n in range(6):
            xs = [(i * 3 + n) % 4 for i in range(n)]
            for delta in (0, 1, 2):
                fn = "(fn i Nat " + "(succ "*delta + "i" + ")"*delta + ")"
                for op in ("rec.map", "Ref rec.map"):
                    program.append(f"!(module:query &m (quote ({op} Nat Nat {fn} {numeral(n)} {vector(xs)})))")
                    expected.append(answer(vector([x+delta for x in xs])))
        r.check("\n".join(program), *expected)


    # A function can pass type checking after the method has erased a
    # bad index. Check the original open equation before issuing a module.
    start = setup.index("!(bind! &doc")
    base, source = setup[:start], setup[start:]
    for before, after, why in [
        ("(App $f $x)", "(App $f $free)", "NotTranslated ExtraVariable"),
        ("(Nil $A)", "(Nil $B)", "NotTranslated Coverage"),
        ("(succ $k)", "zero", "NotTranslated Coverage"),
        ("(Vec A n)", "(Vec A zero)", "NotTranslated WrongIndices"),
        ("(Vec A n)", "(Vec n n)", "NotTranslated VaryingParameters"),
        ("(App $f $x)", "$x", "Unadmitted type-mismatch"),
    ]:
        assert before in source
        r.check(base + source.replace(before, after) + "!(ind:install &vec Vec &doc)",
                *["()"]*4, f"({why})")

    call = "(rec.map $A $B $f $k $xs)"
    for args in ("$B $A $f $k $xs", "$A $B $f $k $x",
                 "$A $B $f (succ $k) (Cons $A $k $x $xs)", "$A $B $f $k"):
        r.check(setup.replace(call, f"(rec.map {args})") + "!(ind:install &vec Vec &doc)",
                *["()"]*4, "(NotTranslated Nonstructural)")
    r.check(setup.replace(call, "(rec.map $A $B $f zero $xs)") +
            "!(ind:install &vec Vec &doc)", *["()"]*4, "(Unadmitted type-mismatch)")
    for rows in ("$z $z", "$s", "$z $s $s"):
        r.check(setup + f"""!(let (Source $hdr $z $s) &doc
            (ind:install &vec Vec (quote (Source $hdr {rows}))))""",
                *["()"]*4, "(NotTranslated Coverage)")

    # The ignored argument of a constant function is evaluated by an
    # eager caller. A recursive call inside it must still descend.
    for op in ("rec.length", "Ref rec.length"):
        r.check(base + f"""!(ind:install &vec Vec (quote (Source
            (Record (: rec.length (Pi A (Sort 0) (Pi n Nat (Pi v (Vec A n) Nat)))))
            (Record (= (rec.length $A zero (Nil $A)) zero))
            (Record (= (rec.length $A (succ $k) (Cons $A $k $x $xs))
              (succ (rec.length $A (App (fn i Nat $k)
                  ({op} $A (succ $k) (Cons $A $k $x $xs))) $xs)))))))""",
                *["()"]*3, "(NotTranslated Nonstructural)")


    # Reversed clause order. The middle index is encountered after
    # both endpoint arguments but is the second field of Join.
    route = """
        !(import-as! &self family-equations ind)
        !(bind! &base (module:install (quote (Source (Record (: Route (Inductive 0 (Pi i Nat (Pi j Nat (Sort 0)))
          (Constructors
            (Hop (Pi i Nat (Pi j Nat (Route i j))))
            (Join (Pi i Nat (Pi k Nat (Pi j Nat (Pi l (Route i k) (Pi r (Route k j) (Route i j)))))))))))))))
        !(bind! &doc (quote (Source
          (Record (: rec.reverse (Pi a Nat (Pi b Nat (Pi path (Route a b) (Route b a))))))
          (Record (= (rec.reverse $a $b (Join $a $middle $b $p $q))
           (Join $b $middle $a (rec.reverse $middle $b $q) (rec.reverse $a $middle $p))))
          (Record (= (rec.reverse $a $b (Hop $a $b)) (Hop $b $a))))))
        !(bind! &m (ind:install &base Route &doc))
        !(module:query &m (quote (rec.reverse zero (succ (succ zero))
             (Join zero (succ zero) (succ (succ zero))
               (Hop zero (succ zero)) (Hop (succ zero) (succ (succ zero)))))))
        !(module:query &m (quote (Ref rec.reverse zero (succ (succ zero))
             (Join zero (succ zero) (succ (succ zero))
               (Hop zero (succ zero)) (Hop (succ zero) (succ (succ zero)))))))
    """
    turned = f"(Join {two} {one} zero (Hop {two} {one}) (Hop {one} zero))"
    r.check(route, *["()"]*4, answer(turned), answer(turned))
    r.check(route.split("!(bind! &m")[0].replace("(rec.reverse $middle $b $q)",
            "(rec.reverse $a $middle $q)") + "!(ind:install &base Route &doc)",
            *["()"]*3, "(Unadmitted type-mismatch)")

    p = proof.split("!(bind! &xs")[0]
    r.check(p.replace("(rec.length $A zero (Nil $A)) zero",
                      "(rec.length $A zero (Nil $A)) (succ zero)") +
            "!(id &m)", *["()"]*8, "(id (Unadmitted endpoints))")
    r.check(p.split("!(bind! &m")[0] + """
        !(let ($f $g) &items (ind:library &vec (quote ($f $f))))
        !(let ($f $g) &items (ind:library &vec (quote ($g $f))))
        """, *["()"]*7, "(NotTranslated DuplicateName)", "(NotTranslated BadSignature)")

    # A missing hypothesis is not permission to project ordinary data.
    r.check(branch.split("!(bind! &m")[0].replace("(Fst (Snd (App $plans $k)))",
            "(Fst (App $plans $k))") + "!(ind:install &base Investigation &doc)",
            *["()"]*4, "(NotTranslated Nonstructural)")


    # A vector of vectors does not turn its elements into tails.
    r.check(setup + """
        !(bind! &m (ind:install &vec Vec &doc))
        !(module:query &m (quote (rec.map (Vec Nat zero) Nat
            (fn v (Vec Nat zero) zero) (succ zero)
            (Cons (Vec Nat zero) zero (Nil Nat) (Nil (Vec Nat zero))))))
        !(module:query &m (quote (Ref rec.map (Vec Nat zero) Nat
            (fn v (Vec Nat zero) zero) (succ zero)
            (Cons (Vec Nat zero) zero (Nil Nat) (Nil (Vec Nat zero))))))
        """, *["()"]*5, *[answer(vector([0]))]*2)
    r.check("""
        !(import-as! &self family-equations ind)
        !(bind! &base (module:install (quote (Source (Record (: Void (Inductive 0 (Sort 0) (Constructors))))))))
        !(bind! &doc (quote (Source
          (Record (: rec.absurd (Pi A (Sort 0) (Pi v Void A)))))))
        !(bind! &m (ind:install &base Void &doc))
        !(module:query &m (quote (type:infer (Ref rec.absurd))))
        """, *["()"]*4, answer("(Typed (Pi (Sort 0) (Pi Void (idx 1))))"))

    # Multi-digit positions must never affect alignment of the labels.
    for n in (1, 13, 24):
        keys = [f"c{i}" for i in range(n)]
        names = " ".join(f"({k} Color)" for k in keys)
        rows = " ".join(f"(Record (= (rec.next {k}) {keys[(i+1)%n]}))"
                        for i, k in reversed(list(enumerate(keys))))
        r.check(f"""
            !(import-as! &self family-equations ind)
            !(bind! &base (module:install (quote (Source
                (Record (: Color (Inductive 0 (Sort 0) (Constructors {names}))))))))
            !(bind! &m (ind:install &base Color (quote (Source
                (Record (: rec.next (Pi t Color Color))) {rows}))))
            !(module:query &m (quote (rec.next c0)))
            !(module:query &m (quote (Ref rec.next {keys[-1]})))
            """, "()", "()", "()", answer(keys[1%n]), answer("c0"))


    # The result retains two binders. A recursive call must still
    # refer to the predecessor outside them, not the inner element.
    fill = """
        !(import-as! &self family-equations ind)
        !(bind! &base (module:install (quote (Source (Record (: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
             (Constructors
               (Nil (Pi A (Sort 0) (Vec A zero)))
               (Cons (Pi A (Sort 0) (Pi n Nat (Pi x A (Pi xs (Vec A n) (Vec A (succ n)))))))))))))))
        !(bind! &doc (quote (Source
          (Record (: rec.fill (Pi n Nat (Pi A (Sort 0) (Pi x A (Vec A n))))))
          (Record (= (rec.fill zero) (fn A (fn x (Nil A)))))
          (Record (= (rec.fill (succ $k)) (fn A (fn x
           (Cons A $k x (App (App (rec.fill $k) A) x)))))))))
        !(bind! &m (ind:install &base Nat &doc))
        !(module:query &m (quote (App (App (rec.fill (succ (succ zero))) Nat) (succ zero))))
        !(module:query &m (quote (Ref rec.fill (succ (succ zero)) Nat (succ zero))))
    """
    r.check(fill, *["()"]*4, *[answer(vector([1, 1]))]*2)
    bad = fill.split("!(bind! &m")[0].replace("(rec.fill $k)", "(rec.fill x)")
    r.check(bad + "!(ind:install &base Nat &doc)", *["()"]*3, "(NotTranslated Nonstructural)")


def inspections(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    program = (root / "inspection.metta").read_text()
    left = "(Fst (App (Field 1) (succ zero)))"
    right = "(Snd (App (Field 1) (succ zero)))"
    done = "(Visit noted () ())"
    value = "(Answers ((Pair (succ zero) (Refl (succ zero)))))"

    def survey(calls):
        order = " ".join(str(i) for i in range(len(calls)))
        edges = " ".join(f"({k} {v})" for k, v in calls)
        return f"(Visit survey ({order}) ({edges}))"

    one = survey([(left, done)])
    both = survey([(left, done), (right, done)])
    incomplete = survey([(left, done), (right, "Gap")])
    eq = ("(Answers ((Equal (Pi (Sort 0) (Pi Nat (Pi (Inquiry (idx 1) (idx 0)) "
          "(Sigma (idx 2) (Id Nat (idx 2) (idx 2)))))))))")
    first = f"(Compared (Exposed {one}) {value} {value})"
    # The opaque reference is closed. The strict parent reports the
    # pending argument check. No free slot could wake that call.
    demand = "(type:check (rec.both Nat zero (Ref sealed)) (Sigma Nat (Id Nat zero zero)))"
    r.check(program, *["()"]*6, eq, "()",
            f"(Compared (Obstructed ({right}) {incomplete}) {value} (Answers ((Residual unknown {demand}))))",
            first, "()", f"(Compared (Exposed {both}) {value} {value})", first)
    r.check(program.split("!(module:query &m")[0] + """
        !(module:query &m (quote (rec.both Nat zero (Ref sealed))))
        !(module:query &m (quote (rec.both Nat zero (noted Nat zero zero))))
    """, *["()"]*6, "(Answers ((rec.both Nat zero (Ref sealed))))",
            "(Answers ((Pair zero (Refl zero))))")

    # Ordinals address the actual projection, not just the parent horizon.
    r.check(program.split("!(module:query &m")[0] + """
        !(bind! &ix (let (Inspections ($strict $first)) &set (inspect:index (inspect:read $strict
            (quote (Nat (succ zero) (survey Nat zero (fn j (Pair (noted Nat j j) (noted Nat zero zero))))))))))
        !(inspect:at &ix 1)
        !(inspect:at &ix 2)
        !(let (Inspections ($strict $first)) &set
           (inspect:at (inspect:index (inspect:read $strict (quote (Nat (succ zero) (Ref test))))) 2))
    """, *["()"]*7, f"(VisitAt ({left}) noted)", f"(VisitAt ({right}) noted)",
            f"(Obstructed ({right}))")

    # Reordering the same two requests moves the first obstruction.
    # Neither the payload type nor the output depends on the right reply.
    source = program.split("!(bind! &hold")[0].replace(
        "(Record (: sealed", "(Record (: missing (Opaque (Pi j Nat (Inquiry Nat j)) "
        "(fn j (noted Nat j j))))) (Record (: sealed").replace("(noted Nat j j) (Ref sealed)",
                                                               "(Ref missing j) (Ref sealed)")
    suffix = """
        !(bind! &p (inspect:install &base Inquiry &doc))
        !(inspect:read &p (quote (Nat (succ zero) (Ref test))))
    """
    lhs = "(rec.both $A (succ $k) (Fst (App $more (succ $k))))"
    rhs = "(rec.both $A $k (Snd (App $more (succ $k))))"
    flip = source.replace(f"{lhs})\n          {rhs}", f"{rhs})\n          {lhs}").replace(
        "(fn x (Sigma a $A (Id Nat (succ $k) (succ $k)))\n                 (fn y (Sigma a $A (Id Nat $k $k)) x))",
        "(fn y (Sigma a $A (Id Nat $k $k)) (fn x (Sigma a $A (Id Nat (succ $k) (succ $k))) x))")
    for s, x, y in [(source, left, right), (flip, right, left)]:
        blocked = survey([(x, "Gap"), (y, "Gap")])
        r.check(s + suffix, *["()"]*4, f"(Obstructed ({x}) {blocked})")

    example = (root / "inspection_work.metta").read_text()
    setup = example.split("!(bind! &i")[0]
    bad = ("(Answers ((Rejected type-mismatch (type:check "
           "(Inspections.rec.f.succ (Ref hidden) Inspections.rec.f.zero) "
           "(Inspections.rec.f (succ (Ref hidden)))))))")
    edge = "(Field 0)"
    r.check(example, *["()"]*5, "(Answers ((Checked (Inspections.rec.f (succ zero)))))", bad,
            "(Answers ((Checked (Inspections.rec.f (succ (Ref hidden))))))",
            f"(Obstructed ({edge}) (Visit succ (0 0) (({edge} Gap))))",
            "(Exposed (Visit succ (0 0) (((Field 0) (Visit succ (0 0) (((Field 0) (Visit zero () ()))))))))",
            "(Node succ (((Field 0) (Node zero ())) ((Field 0) (Node zero ()))))",
            "()", "()", f"(Entries {2**31 - 1})", "()",
            f"(VisitAt ({edge}) succ)", f"(VisitAt ({edge}) succ)", "PastEnd")

    # Compare rank selection against explicit pre-order, including
    # identical positions in different copies of the same subtree.
    order = [0]
    for _ in range(4):
        order = [0] + [n + 1 for n in order] * 2
    seek = setup + """
        !(bind! &i (inspect:install &base Nat &doc))
        !(bind! &ix (inspect:index (inspect:read &i (quote ((succ (succ (succ (succ zero)))))))))
    """
    for index in range(len(order)+1):
        seek += f"!(inspect:at &ix {index})\n"
    expected = ["(VisitAt (" + " ".join([edge]*d) + ") " +
                ("zero" if d == 4 else "succ") + ")" for d in order]
    r.check(seek + "!(inspect:at &ix -1) !(inspect:at &ix missing)",
            *["()"]*5, *expected, "PastEnd", "ExpectedOrdinal", "ExpectedOrdinal")

    # Generate the source and an independent ordered occurrence tree.
    # A missing leaf must not be reported as a successful inspection.
    original = "(App (App (fn x Nat (fn y Nat x)) (rec.f $k)) (rec.f $k))"
    for width in range(4):
        body = "(rec.f $k)" if width else "zero"
        for _ in range(1, width):
            body = f"(App (App (fn x Nat (fn y Nat x)) {body}) (rec.f $k))"
        group = setup.replace(original, body) + """
            !(bind! &a (inspect:install &base Nat &doc))
            !(bind! &b (inspect:occurrences &base Nat &doc))
        """
        rows = ["()"]*5
        for leaf in ["zero", "(Ref hidden)"]:
            node = "(Node zero ())" if leaf == "zero" else "Gap"
            expected = 1
            arg = leaf
            for depth in range(4):
                if node == "Gap" or " Gap" in node:
                    count = "(Obstructed (" + " ".join([edge]*depth) + "))"
                else:
                    count = f"(Entries {expected})"
                for variant in ["a", "b"]:
                    report = f"(inspect:read &{variant} (quote ({arg})))"
                    group += f"!(inspect:count {report})\n!(inspect:unfold {report})\n"
                    rows.extend([count, node])
                expected = 1 + width * expected
                node = "(Node succ (" + " ".join([f"({edge} {node})"]*width) + "))"
                arg = f"(succ {arg})"
        r.check(group, *rows)

    # A nested eliminator receives checked code; an eager application
    # demands its argument, even if a beta step would erase that call.
    inner = ("(IndG Nat (Params) (fn n Nat) (Cases (Case zero (rec.f $k)) "
             "(Case succ (fn n (fn ih ih)))) (Indices) zero)")
    status = "(Exposed (Visit succ () ()))"
    stuck = f"(Obstructed ({edge}) (Visit succ (0) (({edge} Gap))))"
    for body, at_hidden, at_zero in [
            ("zero", status, status),
            (inner, status, status),
            ("(Ann Nat (rec.f $k))", status, status),
            ("(App (fn y Nat (rec.f $k)) zero)", status, status),
            ("(App (fn y Nat zero) (rec.f $k))", stuck,
             f"(Exposed (Visit succ (0) (({edge} (Visit zero () ())))))")]:
        r.check(setup.replace(original, body) + """
            !(bind! &p (inspect:install &base Nat &doc))
            !(inspect:read &p (quote ((succ (Ref hidden)))))
            !(inspect:compare &p (quote ((succ zero))))
            """, *["()"]*4, at_hidden,
                f"(Compared {at_zero} (Answers (zero)) (Answers (zero)))")
    r.check(setup.replace(original, "(rec.f (succ $k))") +
            "!(inspect:install &base Nat &doc)", *["()"]*3, "(NotTranslated Nonstructural)")
    r.check(setup + """
        !(bind! &p (inspect:install &base Nat &doc))
        !(inspect:read &p (quote (missing)))
        !(inspect:read &p (quote (True)))
        """, *["()"]*4, "(Undetermined (Answers ((Residual unknown "
            "(type:normal (Ref rec.inspect.rec.f missing))))))",
            "(Undetermined (Answers ((Rejected type-mismatch (type:normal (Ref rec.inspect.rec.f True))))))")

    # These children contain the same payload. Their field paths
    # differ, so neither the index nor equality of answers merges them.
    branch = (root / "branch_equations.metta").read_text().split("!(bind! &m")[0]
    branch = branch.replace("!(import-as! &self family-equations ind)", "!(import! &self inspect)")
    branch = branch.replace("(ready Nat (succ q) (succ q))", "(ready Nat (succ q) q)")
    paths = ("(Visit explore (0 1) (((Fst (Snd (App (Field 1) zero))) (Visit ready () ())) "
             "((Snd (Snd (App (Field 1) zero))) (Visit ready () ()))))")
    r.check(branch + """
        !(bind! &p (inspect:install &base Investigation &doc))
        !(inspect:compare &p (quote (Nat (fn x (fn y x)) (succ zero) (Ref trial))))
        """, *["()"]*5, f"(Compared (Exposed {paths}) (Answers (zero)) (Answers (zero)))")


def revised_equations(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    station = (root / "rebuild.metta").read_text()
    r.check(station, *["()"]*6,
            "((Cases rec.advise ((Branch Derived low) (Branch Derived high) (Branch Derived unknown))))",
            "(Answers (wait))", "()", "((Reused rec.advise))",
            "(Answers (review))", "(Answers (review))", "(Unadmitted type-mismatch)", "()", "()",
            "((Cases rec.advise ((Branch Derived low) (Branch Reused high) (Branch Reused unknown))))",
            "(Answers (review))", "(Answers (wait))", "()", "()", "()", "(Answers (review))",
            "(NotRestored InputChanged)", "(NotRestored OutputChanged)")

    # An image can be canonical, and have exactly the right mathematical
    # declarations, yet run a different program. Repack it with its own hash.
    setup = station.split("!(build:report &first)")[0]
    r.check(setup + """
        !(bind! &pin (build:pin &first))
        !(bind! &m (build:module &first))
        !(bind! &wrong (let $body (module:inspect &m)
            (image:pack (cons-atom Source (map-atom (cdr-atom $body) $r
               (if (== $r (quote (Record (= (rec.advise low) wait))))
                   (quote (Record (= (rec.advise low) review))) $r))))))
        !(bind! &x (image:load &wrong))
        !(== (module:query &m (quote (type:declarations)))
             (module:query &x (quote (type:declarations))))
        !(module:query &x (quote (rec.advise low)))
        !(module:query &x (quote (Ref rec.advise low)))
        !(build:restore &pin &initial &rules &wrong)
        !(build:restore &pin &initial &rules (RelayImage 1 "wrong" "bad"))
        !(build:restore () &initial &rules &wrong)
    """, *["()"]*10, "True", "(Answers (review))", "(Answers (wait))",
            "(NotRestored OutputChanged)", "(NotRestored OutputChanged)", "(NotRestored ExpectedPin)")

    # Move only source bytes across a process boundary. In a separate
    # run the expectation comes from a local build, not from the image.
    export = r.execute(setup + """
        !(build:pin &first)
        !(image:pack (module:inspect (build:module &first)))
    """)
    export.check_returncode()
    pin, image = export.stdout.splitlines()[-2:]
    if not pin.startswith("[(EquationImage 1 ") or not image.startswith("[(RelayImage 1 "):
        raise AssertionError((pin[:80], image[:80]))
    r.check(setup + f"""
        !(== (build:pin &first) (quote {pin[1:-1]}))
        !(bind! &again (build:restore (build:pin &first) &initial &rules (quote {image[1:-1]})))
        !(module:query &again (quote (rec.advise unknown)))
        !(module:query &again (quote (Ref rec.advise high)))
    """, *["()"]*6, "True", "()", "(Answers (wait))", "(Answers (review))")

    # A cached arm must not become executable code in its caller.
    r.check(setup + """
        (= (memo:translate $requests $old) wrong)
        (= (Group $key $context $cells $ar $rows) wrong)
        (= (rec.advise $x) wrong)
        !(bind! &again (build:revise &first &new &rules))
        !(build:report &again)
        !(module:query (build:module &again) (quote (rec.advise unknown)))
        !(rec.advise unknown)
        !(build:report (build:revise &first &new ()))
        !(build:report (build:revise &first &new (quote ((On Missing (Source))))))
        !(build:report (build:revise &first &new (quote ((On Reading (Source))))))
        !(build:report (build:revise &first &new (quote (missing))))
    """, *["()"]*7, "((Reused rec.advise))", "(Answers (review))", "wrong",
            "(NotTranslated ExpectedGroup)", "(NotTranslated UnknownFamily)",
            "(NotTranslated MissingSignature)", "(NotTranslated ExpectedGroup)")

    survey = (root / "length_after_map.metta").read_text().split("!(bind! &m")[0]
    initial = survey + """
        !(import! &self build)
        !(import! &self image)
        !(bind! &inputs (cons-atom (On Vec &doc) &items))
        !(bind! &plan (build:start &vec &inputs))
        !(bind! &m (build:module &plan))
    """
    wrong = survey[survey.index("!(bind! &items"):].replace("&items", "&wrong").replace(
        "(rec.length $A zero (Nil $A)) zero", "(rec.length $A zero (Nil $A)) (succ zero)")
    renamed = survey[survey.index("!(bind! &doc"):survey.index("!(bind! &items")].replace(
        "&doc", "&renamed").replace("$A", "$Source").replace("$k", "$horizon")
    r.check(initial + wrong + renamed + """
        !(== (module:scoped &m) (module:scoped (ind:library &vec &inputs)))
        !(bind! &next (cons-atom (On Vec &renamed) &items))
        !(build:report (build:revise &plan &vec &next))
        !(bind! &saved (image:pack (module:inspect &m)))
        !(bind! &loaded (build:restore (build:pin &plan) &vec &next &saved))
        !(== (module:scoped &loaded) (module:scoped &m))
        !(module:query &loaded (quote (rec.length-is-index Nat zero (Nil Nat))))
        !(build:report (build:revise &plan &vec (cons-atom (On Vec &doc) &wrong)))
        !(bind! &flip (let (Source $t $a $b) &doc (quote (Source $t $b $a))))
        !(bind! &cross (build:revise &plan &vec (cons-atom (On Vec &flip) &items)))
        !(build:report &cross)
        !(== (module:scoped (build:module &cross)) (module:scoped &m))
    """, *["()"]*14, "True", "()",
            "((Reused rec.map) (Reused rec.length) (Reused rec.length-is-index))",
            "()", "()", "True", "(Answers ((Refl zero)))", "(Unadmitted endpoints)", "()", "()",
            "((Cases rec.map ((Branch Reused Nil) (Branch Reused Cons))) "
            "(Reused rec.length) (Reused rec.length-is-index))", "True")

    # A constructor may move, be added, or change its own telescope.
    # Never choose a case by ordinal alone. Check every answer both ways
    # and compare the entire newly installed program with clean elaboration.
    names = [f"c{i}" for i in range(13)]

    def world(keys, unary=False):
        ctors = " ".join(f"({k} (Pi n Nat Color))" if unary and k == "c2" else f"({k} Color)"
                         for k in keys)
        return ("(module:install (quote (Source (Record (: Color (Inductive 0 (Sort 0) "
                f"(Constructors {ctors})))))))")

    def inputs(pairs):
        clauses = " ".join(f"(Record (= (rec.paint {x}) {y}))" for x, y in pairs)
        return f"(quote ((On Color (Source (Record (: rec.paint (Pi c Color Color))) {clauses}))))"

    pairs = [(k, "c0") for k in names]
    start = f"""!(import! &self build)
        !(import-as! &self family-equations ind)
        !(bind! &old (build:start {world(names)} {inputs(pairs)}))
    """
    for keys, edit, unary in [(names, "c10", False), (names[::-1], "c2", True),
                              (names + ["extra"], "extra", False)]:
        def clause(k):
            return ("(c2 $n)" if unary else k, "c1") if k == edit else (k, "c0")
        rows = [clause(k) for k in keys]
        report = " ".join(f"(Branch {'Derived' if k == edit else 'Reused'} {k})" for k in keys)
        test = f"""!(bind! &basis {world(keys, unary)})
            !(bind! &request {inputs(rows[3:] + rows[:3])})
            !(bind! &new (build:revise &old &basis &request))
            !(build:report &new)
            !(bind! &m (build:module &new))
            !(== (module:scoped &m) (module:scoped (ind:library &basis &request)))
        """
        answers = []
        for x, y in rows:
            for head in ("rec.paint", "Ref rec.paint"):
                test += f"!(module:query &m (quote ({head} {x.replace('$n', 'zero')})))\n"
                answers.append(f"(Answers ({y}))")
        r.check(start + test, *["()"]*6, f"((Cases rec.paint ({report})))", "()", "True", *answers)
    for bad in [pairs[:-1], [pairs[1], *pairs[1:]], [("other", "c0"), *pairs[1:]]]:
        r.check(start + f"!(build:report (build:revise &old {world(names)} {inputs(bad)}))",
                *["()"]*3, "(NotTranslated Coverage)")

    # Closed queries still inspect the residual store and binder dependencies.
    r.check("""
        !(bind! &local (module:install (quote (Source
            (Record (= (same (Box $x $x)) $x))
            (Record (= (term (fn i $x)) $x))
            (Record (= (under (fn i (ctx $f i))) (App (fn j (ctx $f j)) 9)))
            (Record (= (rest) (Loose $x)))
            (Record (= (branch $x) (amb $x $x)))
            (Record (= (bad) (unify (fn x (ctx $p x)) (fn y (g y))
                                  (App (fn x (ctx $p x x)) 5) bad)))))))
        !(module:query &local (quote (same (Box a a))))
        !(module:query &local (quote (same (Box a b))))
        !(module:query &local (quote (term (fn i i))))
        !(module:query &local (quote (term (fn i done))))
        !(module:query &local (quote (under (fn x (g x)))))
        !(module:query &local (quote (rest)))
        !(module:query &local (quote (branch (Box a b))))
        !(module:query &local (quote (bad)))
    """, "()", "(Answers (a))", "(Answers ((same (Box a b))))", "(Answers ((term (Lam (idx 0)))))",
            "(Answers (done))", "(Answers ((g 9)))", "not-closed-data",
            "(Answers ((Box a b) (Box a b)))", "(Fault ContextualArityRefused)")


def returned_evidence(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    example = (root / "returned_evidence.metta").read_text()
    setup = example.split("!(bind! &two")[0]

    def nat(n):
        return "(succ " * n + "zero" + ")" * n

    def carried(n):
        y = nat(n)
        return f"(Answers ((Pair {y} (Refl {y}))))"

    r.check(example, *["()"]*7, carried(3), carried(3), "(Fault type-mismatch)",
            "Outside", "()", "294", "(Executions 1 0 0 native)",
            "()", "()", "4", "()", "()", carried(4), "()", "Unavailable")
    r.check(example.split("!(App &two")[0] + """
        !(bind! &twice (let (Answers ($f)) (module:query &m
          (quote (rec.times (succ (succ zero))))) $f))
        !(App (eqs:within &m &twice) zero)
        !(module:query &m (quote (Ref rec.times (succ zero) zero)))
        !(case (eqs:graph &m &twice (quote (Ref rec.times (succ zero))))
            (((NotWitnessed (Answers ((Rejected $why $term)))) $why)
             ($other Unexpected)))
        !(eqs:graph &m (quote (fn x Nat $free)) (quote (Ref rec.times zero)))
        """, *["()"]*8, "(Answers (zero))", "(Answers (zero))", "endpoints",
            "(NotWitnessed OpenTerms)")
    # The checked endpoint depends on both arguments. The ordinary
    # call and the induction term are each compared with integer addition.
    queries, expected = [setup], ["()"]*6
    for n in (0, 1, 3):
        for x in (0, 2, 4):
            for f in ("rec.carry", "rec.agree"):
                for call in (f"(App ({f} {nat(n)}) {nat(x)})", f"(Ref {f} {nat(n)} {nat(x)})"):
                    queries.append(f"!(module:query &m (quote {call}))")
                    expected.append(carried(n+x) if f == "rec.carry"
                                    else f"(Answers ((Refl {nat(n+x)})))")
    r.check("\n".join(queries), *expected)
    # A name in a type must come from the earlier telescope. A proof
    # checked by J needs its actual induction hypothesis.
    prefix = setup.split("!(bind! &m")[0]
    # Replace the unary helper's base clause with a second definition
    # of addition, without touching any checked declarations. Checking
    # just the two numerical groups would silently drop an occurrence.
    r.check(prefix + """
        !(bind! &raw (eqs:translate &doc ()))
        !(bind! &shadow (module:install (cons-atom Source
           (map-atom (range-atom 1 (size-atom &raw)) $i
             (index-atom &raw (if (== $i 5) 2 $i))))))
        !(module:query &shadow (quote (rec.plus zero zero)))
        !(link:prepare &shadow rec.times 7)
        !(link:prepare &shadow rec.plus 1)
        """, *["()"]*7, "(Answers (zero zero))", "Outside", "Outside")
    for before, after, why in [
        ("(rec.copy n)", "(rec.agree n)", "NotTranslated BadSignature"),
        ("(rec.copy n)", "(rec.carry n)", "NotTranslated BadSignature"),
        ("(rec.copy n)", "(rec.copy n n)", "NotTranslated BadSignature"),
        ("(rec.copy n)", "(rec.plus n)", "NotTranslated BadSignature"),
        ("(rec.copy n)", "(rec.unknown n)", "NotTranslated BadSignature"),
        ("(rec.agree $k)", "(rec.agree x)", "NotTranslated UnsafeBody"),
        ("(App (rec.agree $k) x)", "(Refl (rec.plus $k x))", "Unadmitted endpoints"),
        ("(succ y)", "(succ x)", "Unadmitted endpoints"),
        ("(rec.copy zero) zero", "(rec.copy zero) (succ zero)", "Unadmitted endpoints"),
    ]:
        assert before in prefix
        r.check(prefix.replace(before, after) + "!(eqs:install &doc)",
                *["()"]*5, f"({why})")

    # Same arithmetic slot, different expansions. Each call computes a
    # successor either directly or via addition of one to the prior answer.
    r.check("""
        !(import-as! &self equations eqs)
        !(import-as! &self affine aff)
        !(import! &self link)
        !(bind! &m (eqs:install (quote (Source
          (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
          (Record (= (rec.plus zero $x) $x))
          (Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b))))
          (Record (: rec.other (Pi n Nat (Pi m Nat Nat))))
          (Record (= (rec.other zero $x) $x))
          (Record (= (rec.other (succ $k) $b) (rec.plus (rec.other $k $b) (succ zero))))))))
        !(bind! &old (link:prepare &m rec.plus 7))
        !(link:reuse &m rec.other 7 &old)
        !(aff:apply &old 35)
        !(module:query &m (quote (type:equal (Pi n Nat (Pi x Nat Nat)) (Ref rec.plus) (Ref rec.other))))
        !(let $ds (module:inspect &m)
           (let* (((Record (: $f (Definition $A $body))) (index-atom $ds 7))
                  ((Record (: $g (Definition $B $other))) (index-atom $ds 8)))
              (== $body $other)))
        """, *["()"]*5, "matches", "42",
            "(Answers ((Rejected not-convertible (type:equal (Pi Nat (Pi Nat Nat)) "
            "(Ref rec.plus) (Ref rec.other)))))", "False")

    r.check(setup + """
        !(case (eqs:graph &m (quote (Ref rec.copy)) (quote (fn n Nat n)))
           (((NotWitnessed (Answers ((Rejected $why $term)))) $why)
            ($other Unexpected)))
        """, *["()"]*6, "endpoints")

    # Returning a dependent type leaves its binder intact. Compare by
    # conversion: the live body may still contain a reference under it.
    r.check("""
        !(import-as! &self equations eqs)
        !(bind! &m (eqs:install (quote (Source
          (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
          (Record (= (rec.plus zero $x) $x))
          (Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b))))
          (Record (: rec.paths (Pi n Nat (Sort 0))))
          (Record (= (rec.paths zero) (Pi x Nat (Id Nat (rec.plus zero x) x))))
          (Record (= (rec.paths (succ $k)) (Sigma y Nat (Id Nat y (rec.plus $k y)))))))))
        !(map-atom (quote (zero (succ zero) (succ (succ zero)))) $i
          (let* (((Answers ($source)) (module:query &m (quote (rec.paths $i))))
                 ((Answers ($checked)) (module:query &m (quote (Ref rec.paths $i)))))
            (module:query &m (quote (type:equal (Sort 0) $source $checked)))))
        """, "()", "()", "(" + " ".join(["(Answers ((Equal (Sort 0))))"]*3) + ")")

    # A saturated step exposes J directly. Its arguments are still
    # checked syntax, not calls to be dispatched before checking.
    r.check("""
        !(import-as! &self equations eqs)
        !(import! &self link)
        !(bind! &m (eqs:install (quote (Source
          (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
          (Record (= (rec.plus zero $x) $x))
          (Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b))))
          (Record (: rec.copy (Pi n Nat Nat)))
          (Record (= (rec.copy zero) zero))
          (Record (= (rec.copy (succ $k)) (succ (rec.copy $k))))
          (Record (: rec.agree (Pi n Nat (Pi x Nat
            (Id Nat (rec.plus (rec.copy n) x) (rec.plus n x))))))
          (Record (= (rec.agree zero $x) (Refl $x)))
          (Record (= (rec.agree (succ $k) $x)
            (J Nat (rec.plus (rec.copy $k) $x)
               (fn y (fn p (Id Nat (succ (rec.plus (rec.copy $k) $x)) (succ y))))
               (Refl (succ (rec.plus (rec.copy $k) $x)))
               (rec.plus $k $x)
               (rec.agree $k $x))))))))
        !(module:query &m (quote (rec.agree (succ zero) (succ (succ zero)))))
        !(module:query &m (quote (Ref rec.agree (succ zero) (succ (succ zero)))))
        !(link:lower &m rec.plus (Depth 2))
        """, "()", "()", "()", *[f"(Answers ((Refl {nat(3)})))"]*2, "(Lowered (Lam (+ 2 (* (idx 0) 1))))")


def private_offers(r):
    # A proposal holder receives only the explicitly shared view.
    # The joint read permission is the intersection, not the union.
    source = """
        !(bind! &hall (world:recorded (quote ((Coin) (Coin) (Secret model) (Done historic)))))
        !(bind! &a (world:grant &hall (quote (Transform ((step one) (transform mark (take (Coin)) (make (Done a)))) (observe Done)))))
        !(bind! &b (world:grant &hall (quote (Transform ((step one) (transform mark (take (Coin)) (make (Done b))))))))
        !(bind! &u (Joint 4 &a &b))
        !(bind! &v (Joint (cover 2) &a &b))
        !(bind! &ticket (propose &u))
        !(let (Offers $p) (propose &a) (preview $p))
        !(let (Offers $q) (propose &b) (preview $q))
        !(preview &ticket)
        !(preview (propose &v))
        !(commit &u &ticket)
        !(world:facts &hall)
    """
    for secret in ("model", "different", "(Pair 7 x)"):
        state = f"((Done a) (Done b) (Done historic) (Secret {secret}))"
        r.check(source.replace("(Secret model)", f"(Secret {secret})"), *["()"] * 6,
                "(Observed (Done a) (Done historic))", "(Observed)",
                "(Round 4 (Observed))", "(Round (cover 2) (Observed))",
                "(Committed (Round 4 (Observed)))", state)
    r.check("""
        !(bind! &hall (world:new (quote ((Coin) (Private result)))))
        !(bind! &g (world:grant &hall (quote (Transform (
            (step one) (transform mark (take (Coin)) (make (Done))))))))
        !(let (Offers $p) (propose &g) (commit &g $p))
        !(world:facts &g)
        !(world:history &g)
        !(world:facts &hall)
    """, "()", "()", "(Committed (Observed))", "unauthorized", "unauthorized",
            "((Done) (Private result))")


def retained_reads(r):
    # The unedited reference has one answer for 'both' and a bag of
    # three occurrences for 'choices'. Check all cuts, not exact pages.
    import re
    both = """(p 1) (q 1)
    (= (both) (let $a (count (reify (match &self (p $i) $i)))
       (let $b (count (reify (match &self (q $j) $j))) (Pair $a $b))))"""
    for budget in range(26):
        for definitions, query, edit, allowed, expected in [
            (both, "(both)", "!(add-atom &self (p 2)) !(add-atom &self (q 2))",
             r"\(Pair 1 1\)", ["(Pair 1 1)"]),
            ("(= (h) old)", "(amb first (h) (h))",
             "!(remove-atom &self (= (h) old)) (= (h) new)",
             "first|old", ["first", "old", "old"])]:
            for changed in (False, True):
                source = f"""{definitions}
                    !(bind! &s (search {query}))
                    !(take &s {1 + budget % 3} {budget})
                    {edit if changed else ""}
                    !(take &s 8 10000)"""
                result = r.execute(source)
                out = result.stdout.splitlines()
                if result.returncode or len(out) < 3 or (changed and out[-1] != "[invalidated]"):
                    raise AssertionError((budget, source, result))
                if not changed:
                    got = re.findall(allowed, result.stdout)
                    if sorted(got) != sorted(expected) or not out[-1].endswith(" complete)]"):
                        raise AssertionError((budget, source, result))
                r.count += 1
    r.check("""
        !(bind! &db (new-space))
        !(add-atom &db (p 1))
        !(bind! &s (search (amb (match &db (p $x) $x) wait)))
        !(work:schedule &s dfs)
        !(take &s 1)
        !(add-atom &db (p 2))
        !(take &s 2)
    """, "()", "()", "()", "dfs", "(Page (1) more)", "()", "invalidated")


def revalidation(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    paired_presentations(r, root, "retained_readings",
            "()", "dfs", "(Page ((seen north warm)) more)", "()", "()", "()",
            "invalidated", "revalidated", "True", "stale",
            "(Page ((seen north warm) (seen south wet) (seen south cold)) complete)",
            "()", "dfs", "(Page (0) more)", "()", "invalidated", "invalidated", "cancelled",
            "()", "()", "dfs", "(Page (here lake mill) more)", "()", "()", "revalidated",
            "(Page (town sea) complete)")

    # Read a separate Space, including edits that keep the number of
    # matching rows but replace the occurrences. Repeated advances move
    # the start of the next suffix, not the queue. An atom of any shape can
    # be added if it has another head or another number of fields than what
    # was read, unless its head only shows when it is opened.
    for edit, valid in [
        ("!(add-atom &db (p b 1))", True),
        ("!(add-atom &db (p a 3 4))", True),
        ("!(add-atom &db (p a 2))", False),
        ("!(add-atom &db (p $x 3))", False),
        ("!(add-atom &db (p b (nested)))", False),
        ("!(add-atom &db (fn a a))", True),
        ("!(add-atom &db (note (p a 3) (at (noon))))", True),
        ("!(add-atom &db (p a 3 (nested $x)))", True),
        ("!(add-atom &db glad)", True),
        ("!(add-atom &db $x)", False),
        ("!(add-atom &db ($f a 3))", False),
        ("!(add-atom &db (ctx (Contextual 0 (p a 3))))", False),
        ("!(add-atom &db ((ctx (Contextual 0 p)) a 3))", False),
        ("!(bind! &db (new-space))", False),
        ("!(remove-atom &db (p a 1)) !(add-atom &db (p a 1))", False),
        ("!(remove-atom &db (p a 1)) !(add-atom &db (q 1)) !(add-atom &db (q 2))", False),
        ("!(add-atom &self (other 1)) !(add-atom &db (p c 2))", True),
    ]:
        r.check(f"""
            !(bind! &db (new-space))
            !(add-atom &db (p a 1))
            !(add-atom &db (p a 2))
            !(bind! &s (search (match &db (p a $i) $i)))
            !(take &s 1)
            {edit}
            !(work:revalidate &s)
            !(take &s 6)
            """, *["()"]*4, "(Page (2) more)", *["()"]*edit.count("!("),
                *(["revalidated", "(Page (1) complete)"] if valid else ["invalidated"]*2))
        # So does the program's own space, beside a library too.
        if "bind!" not in edit:
            for library in ("", "!(import! &self relay)"):
                r.check(f"""{library}
                    (p a 1)
                    (p a 2)
                    !(bind! &s (search (match &self (p a $i) $i)))
                    !(take &s 1)
                    {edit.replace("&db", "&self")}
                    !(work:revalidate &s)
                    !(take &s 6)
                    """, *["()"]*(1 + bool(library)), "(Page (2) more)", *["()"]*edit.count("!("),
                        *(["revalidated", "(Page (1) complete)"] if valid else ["invalidated"]*2))
    # What was added before a read belongs to it from then on.
    r.check("""(p a 1)
        (p a 2)
        !(bind! &s (search (amb (match &self (p a $i) $i) (match &self (q b $j) $j))))
        !(work:schedule &s dfs)
        !(take &s 1)
        !(add-atom &self (q b 7))
        !(work:revalidate &s)
        !(take &s 2)
        !(add-atom &self (other 1))
        !(work:revalidate &s)
        !(take &s 2)""", "()", "dfs", "(Page (2) more)", "()", "revalidated",
            "(Page (1 7) complete)", "()", "revalidated", "(Page () complete)")
    # An import changes what the search can see.
    r.check("""(p a 1)
        (p a 2)
        !(bind! &s (search (match &self (p a $i) $i)))
        !(take &s 1)
        !(import! &self relay)
        !(work:revalidate &s)
        !(take &s 6)""", "()", "(Page (2) more)", "()", "invalidated", "invalidated")
    # The same holds among many facts.
    r.check(" ".join(f"(p {i})" for i in range(5000)) + """
        !(bind! &s (search (match &self (p $i) found)))
        !(bind! &page (take &s 4999))
        !(add-atom &self (other 1))
        !(work:revalidate &s)
        !(take &s 2)""", *["()"]*3, "revalidated", "(Page (found) complete)")

    # A visited leg uses the preceding binding. An unvisited leg is
    # not a read, but a visited leg with no answers is.
    for facts, valid in [("(q 2)", True), ("(p 1)", False)]:
        r.check(f"""
            {facts}
            !(bind! &s (search (amb (count (reify (match &self (, (p $i) (q $i)) $i))) next)))
            !(work:schedule &s dfs)
            !(take &s 1)
            !(add-atom &self (q 1))
            !(work:revalidate &s)
            !(take &s 4)
            """, "()", "dfs", "(Page (0) more)", "()",
                *(["revalidated", "(Page (next) complete)"] if valid else ["invalidated"]*2))
    for pattern, edit, suffix in [
        ("(, (p $i) (q $i))", "(q 2)", "(Page (1) complete)"),
        ("(, (p $i) (q $i))", "(q 1)", None),
        ("(| (p $i) (q $i))", "(p 2)", None),
        ("(| (p $i) (q $i))", "(r 2)", "(Page (1 1) complete)"),
        ("(p $i)", "(: a Nat)", None),
        ("(p $i)", "(= (f $x) $x)", None),
    ]:
        r.check(f"""(p 1) (p 1) (q 1)
            !(bind! &s (search (match &self {pattern} $i)))
            !(take &s 1)
            !(add-atom &self {edit})
            !(work:revalidate &s) !(take &s 9)
            """, "()", "(Page (1) more)", "()",
                *(["revalidated", suffix] if suffix else ["invalidated"]*2))

    # A cut sweep should discover three nonempty phases: neither count
    # read, just p read, both read. No exact instruction count is assumed.
    phases = []
    for cut in range(34):
        admitted = []
        for edit in ("p", "q", "pq", "r"):
            changes = " ".join(f"!(add-atom &self ({key} 2))" for key in edit)
            program = f"""(p 1) (q 1)
                (= (both) (let $a (count (reify (match &self (p $i) $i)))
                       (let $b (count (reify (match &self (q $j) $j))) (Pair $a $b))))
                !(bind! &s (search (both)))
                !(take &s 1 {cut})
                {changes}
                !(work:revalidate &s)
                !(take &s 1 800)"""
            result = r.execute(program)
            outputs = result.stdout.splitlines()
            if result.returncode or len(outputs) != 4 + len(edit):
                raise AssertionError((program, result))
            early, (status, page) = outputs[1], outputs[-2:]
            if early not in ("[(Page () paused)]", "[(Page ((Pair 1 1)) complete)]"):
                raise AssertionError((cut, early))
            if status == "[revalidated]":
                admitted.append(edit)
                a, b = 1 + ("p" in edit), 1 + ("q" in edit)
                want = f"[(Page ((Pair {a} {b})) complete)]" if "paused" in early else "[(Page () complete)]"
                if page != want or ("complete" in early and edit != "r"):
                    raise AssertionError((program, outputs, want))
            elif (status, page) != ("[invalidated]", "[invalidated]"):
                raise AssertionError((program, outputs))
            r.count += 1
        if not phases or phases[-1] != admitted:
            phases.append(admitted)
    if phases != [["p", "q", "pq", "r"], ["q", "r"], ["r"]]:
        raise AssertionError(phases)


    # Two parallel first edges, two later second edges. Identify the
    # interval where the first read is fixed and the second is still open.
    phases = []
    for cut in range(24):
        admitted = []
        for edit, additions, remaining in [
            ("first", "!(add-atom &self (edge a b))", ""),
            ("second", "!(add-atom &self (edge b c)) !(add-atom &self (edge b c))",
             " ".join(["(via b c)"]*4)),
        ]:
            program = f"""(edge a b)
                (edge a b)
                !(bind! &s (search
                    (let $y (match &self (edge a $i) $i)
                       (match &self (edge $y $j) (via $y $j)))))
                !(take &s 1 {cut})
                {additions}
                !(work:revalidate &s)
                !(take &s 8)"""
            result = r.execute(program)
            outputs = result.stdout.splitlines()
            if result.returncode or len(outputs) != 4 + additions.count("!("):
                raise AssertionError((program, result))
            if outputs[-2:] == ["[revalidated]", f"[(Page ({remaining}) complete)]"]:
                admitted.append(edit)
            elif outputs[-2:] != ["[invalidated]"]*2:
                raise AssertionError((cut, program, outputs))
            r.count += 1
        if not phases or phases[-1] != admitted:
            phases.append(admitted)
    if phases != [["first", "second"], ["second"], []]:
        raise AssertionError(phases)

    # Revalidate a union as one operation. An edit to either source
    # can invalidate it. No-op revalidation does not advance the work.
    for left, right, ok in [("q", "other", True), ("p", "other", False), ("q", "p", False)]:
        r.check(f"""
            !(bind! &db (new-space))
            !(add-atom &db (other 1))
            (p 1) (p 1)
            !(bind! &s (search (match (| &self &db) (p $i) $i)))
            !(take &s 1)
            !(add-atom &self ({left} 2))
            !(add-atom &db ({right} 2))
            !(work:revalidate &s)
            !(work:revalidate &s)
            !(take &s 2)
            """, "()", "()", "()", "(Page (1) more)", "()", "()",
                *(["revalidated", "current", "(Page (1) complete)"] if ok else ["invalidated"]*3))
    r.check("""
        !(let $s (work:live (amb first second)) (work:revalidate $s))
        !(let $s (search (amb a b)) (let $t (work:transfer $s)
             (pair (work:revalidate $s) (work:revalidate $t))))
        !(let $s (search next) (let $_ (work:cancel $s) (work:revalidate $s)))
        """, "protected", "(pair moved current)", "cancelled")


def review_laws(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "judgments.metta").read_text(),
            *["()"] * 4, "Replayed", "()", "()", "ChangedSignature", "Replayed",
            "ChangedAnswer", "NotAJudgment", "(Normal Nat (succ zero))")
    r.check("""
        !(type:check (Refl zero) (Id Nat zero zero))
        !(add-atom &self (quote (: broken (Definition Nat True))))
        !(type:check (Refl zero) (Id Nat zero zero))
        !(type:infer (fn x Nat x))
        !(remove-atom &self (quote (: broken (Definition Nat True))))
        !(type:check (Refl zero) (Id Nat zero zero))
    """, "(Checked (Id Nat zero zero))", "()",
            "(InvalidSignature broken type-mismatch)", "(InvalidSignature broken type-mismatch)",
            "()", "(Checked (Id Nat zero zero))")
    # Positive and negative tests of subsumption. Do not equate sorts
    # or allow arbitrary covariance of a function's input domain.
    cases = []
    for i, j in product(range(4), repeat=2):
        a, b = f"(Sort {i})", f"(Sort {j})"
        for lower, upper in [(f"(Pi n Nat {a})", f"(Pi n Nat {b})"),
                             (f"(Sigma n {a} Nat)", f"(Sigma n {b} Nat)"),
                             (f"(Sigma n Nat {a})", f"(Sigma n Nat {b})"),
                             (f"(Id {a} Nat Nat)", f"(Id {b} Nat Nat)")]:
            cases.append((f"(type:check (fn f {lower} f) (Pi f {lower} {upper}))", i <= j))
        cases.append((f"(type:equal (Sort 5) {a} {b})", i == j))
        cases.append((f"(type:check (fn f (Pi n {a} Nat) f) "
                      f"(Pi f (Pi n {a} Nat) (Pi n {b} Nat)))", i == j))
        if i >= j:
            # One beta step must not turn a successfully checked
            # application into a refutation after projection.
            for domain, value in [(f"(Pi z Nat {a})", "(fn z Nat Nat)"),
                                  (f"(Id {a} Nat Nat)", "(Refl Nat)")]:
                body = f"(App (fn k {domain} zero) (Fst (Pair h zero)))"
                cases.append((f"(type:check (App (fn h {domain} {body}) {value}) Nat)", True))
                cases.append((f"(type:check {body.replace('Pair h', 'Pair '+value)} Nat)", True))
    for k in range(10):
        n = "(succ " * k + "zero" + ")" * k
        rec = ("(IndG Nat (Params) (fn v Nat) (Cases (Case zero zero) "
               "(Case succ (fn a (fn ih (succ ih))))) (Indices) " + n + ")")
        redex = rec[:-len(n)-1] + f"(succ {n}))"
        reduct = f"(App (App (fn a (fn ih (succ ih))) {n}) {rec})"
        for term in (redex, reduct):
            cases.append((f"(type:check {term} Nat)", True))
            cases.append((f"(type:equal Nat {term} (succ {n}))", True))
    checks = r.execute("\n".join("!" + case for case, _ in cases))
    outputs = checks.stdout.splitlines()
    if checks.returncode or len(outputs) != len(cases):
        raise AssertionError((checks.returncode, checks.stderr, len(outputs)))
    for (term, ok), out in zip(cases, outputs):
        if not out.startswith(("[(Checked ", "[(Equal ") if ok else "[(Rejected "):
            raise AssertionError((term, out, ok))
        r.count += 1


def scoped_observations(r):
    # Revisit the same local datum on both sides of a signature change.
    # A successful scope check in the outer program cannot follow
    # the term to a Space where the same field binds nothing.
    switch = """
        (: Extra (AbtSignature Wrap (Fields body) (Bind1 body)))
        !(bind! &other (new-space))
        !(let* (($x (quote (Wrap (idx 0))))
                ($here (unify $a $x yes no))
                ($there (in &other (unify $b $x yes no)))
                ($back (unify $c $x yes no)))
           (Views $here $there $back))
    """
    r.check(switch, "()", "(Views yes no yes)")
    other = "!(add-atom &other (quote (: Other (AbtSignature Fold (Fields body) (Bind1 body)))))"
    r.check(switch.replace("!(let*", other + " !(let*"), "()", "()", "(Views yes no yes)")
    # A new binder holds for what the program said before it, too.
    r.check("""(= (deep) (fn x (Wrap x))) !((deep) 5)
        (: Extra (AbtSignature Wrap (Fields body) (Bind1 body))) !(deep)""",
            "(Wrap 5)", "(Error (= (deep) (fn x (Wrap x))) IllScopedTerm)")
    wrong = "(: Extra (AbtSignature Wrap (Fields body) (Bind1 other)))"
    r.check(f"(= (f $x) $x) !(f 1) {wrong} !(f 1)", "1", f"(Error {wrong} InvalidBindingSignature)")
    r.check(switch.replace("Wrap (idx 0)", "Wrap ok"), "()", "(Views yes yes yes)")

    r.check("""
        !(import! &self image)
        !(bind! &a (source:read metta "(= (square $x) (* $x $x))"))
        !(bind! &b (source:read metta "(= (square $y) (* $y $y))"))
        !(bind! &c (source:read metta "(= (k) (fn x x))"))
        !(bind! &d (source:read metta "(= (k) (fn y y))"))
        !(bind! &e (source:read metta "(= (square $x) (* $x $y))"))
        !(bind! &ka (image:scoped (module:install &a)))
        !(== &ka (image:scoped (module:install &b)))
        !(== &ka (image:scoped (module:install &e)))
        !(== (image:scoped (module:install &c)) (image:scoped (module:install &d)))
        !(module:scoped (module:install &d))
    """, *["()"] * 7, "True", "False", "True",
            "(ScopedRecords (Contextual 0 (= (k) (Lam (idx 0)))))")
    r.check("""
        !(import-as! &self clause-check check)
        !(import-as! &self saturation gc)
        !(gc:allow decreasing (Signature ((f 2) (a 0) (c 0)) ()) (f $x c) (f c $x))
        !(check:oriented decreasing ((f 2) (a 0) (c 0)) (f $x c) (f c $x))
        !(check:oriented decreasing ((f 2) (a 0) (c 0)) c c)
        !(check:oriented decreasing ((f 2) (a 0) (c 0)) a (f c a))
    """, "()", "()", "True", "True", "False", "False")
    r.check("""
        !(type:check (fn g (Code (Pi y Nat Nat)) (fn q (Code Nat)
           (Refl (App (Unquote g) (Unquote q)))))
           (Pi f (Code (Pi x Nat Nat)) (Pi u (Code Nat)
                (Id Nat (Unquote (CodeApp f u)) (App (Unquote f) (Unquote u))))))
        !(type:check (fn x (Code Nat) (Refl (Unquote x)))
           (Pi q (Code Nat) (Id Nat (Unquote (CodeApp (quote (fn n Nat (succ n))) q))
                              (Unquote q))))
    """, "(Checked (Pi (Code (Pi Nat Nat)) (Pi (Code Nat) "
            "(Id Nat (App (Unquote (idx 1)) (Unquote (idx 0))) "
            "(App (Unquote (idx 1)) (Unquote (idx 0)))))))",
            "(Rejected endpoints (type:check (Lam (Code Nat) (Refl (Unquote (idx 0)))) "
            "(Pi (Code Nat) (Id Nat (Unquote (CodeApp (quote (Lam Nat (succ (idx 0)))) "
            "(idx 0))) (Unquote (idx 0))))))")


def signals(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "signals.metta").read_text(),
            "()", "()", "Unit", "Nat", "True", "True",
            "(Rejected type-mismatch (type:infer (Ref stream-state "
            "(Ref stream::stream-project Bool (Ref tick)))))", "(Refl True)", "(Open 3)")
    r.check("""
        !(import! &self stream)
        !(import! &self stream (Unfold))
        !(stream:compare (Pi g (Pi n Nat Nat) (Pi n Nat Nat))
            (quote (Unfold (Pi g (Pi n Nat Nat) (Pi n Nat Nat)) Unit ()
                (fn u (Pair (fn g (Pi n Nat Nat) g) u))))
            (quote (Unfold (Pi g (Pi n Nat Nat) (Pi n Nat Nat)) Unit ()
                (fn u (Pair (fn g (Pi n Nat Nat) (fn z Nat (App g z))) u)))) 2)
    """, "()", "()", "(Cycle 0 1)")


def natural_receipts(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "receipts.metta").read_text(),
            *["()"] * 5, "(Accepted 14 5)", "WrongClaim", "(Rejected premise-mismatch)",
            "(Rejected endpoints (type:check (Refl zero) (Id Nat (Unquote "
            "(CodeApp (quote (Lam Nat (succ (idx 0)))) (quote zero))) "
            "(Fst (Pair (succ zero) zero)))))", "NoArticle", "()",
            "(InvalidSignature poison type-mismatch)", "(Accepted 14 5)")
    for i, k in product(range(4), repeat=2):
        def iterate(x, n):
            return "(succ " * n + x + ")" * n

        f = f"(fn n Nat {iterate('n', k)})"
        a, n = iterate("zero", i), iterate("zero", i+k)
        target = f"(Id Nat (App {f} {a}) (Unquote (CodeApp (quote {f}) (quote {a}))))"
        source = f"""
            !(import-as! &self receipts proof)
            !(bind! &r (proof:admit))
            !(bind! &p (quote (Refl {n})))
            !(bind! &T (quote {target}))
            !(let (Accepted $nodes $depth) (proof:replay &r &p &T (proof:request &p &T))
                (> $nodes $depth))
            !(case (proof:request (quote (Refl (succ {n}))) &T)
                (((Rejected endpoints $term) refused) ($bad unexpected)))
        """
        r.check(source, "()", "()", "()", "()", "True", "refused")


def advancing(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay/observations"
    source = (root / "advancing.metta").read_text()
    answers = (["Typed"] * 5 + ["Rejected", "Checked", "Rejected", "Checked", "Rejected",
               "(Normal Nat (succ (succ (succ (succ zero)))))", "Checked", "Rejected", "2",
               "Rejected"] + ["1"] * 4 + [
        ["(Proof (Via left (Given reading)) (left reading))",
         "(Proof (Via right (Given reading)) (right reading))"],
        "(Read 2 True True)", "(Read 4 True True)", "Included", "Included",
        "(Alternatives (Last 3 4) 1600 ((Estimate (lab left) (left direct reading) (STV 7/8 2/3)) "
        "(Estimate (lab right) (right direct reading) (STV 7/8 2/3))))",
        "Supported", "NotSupported", "1", "(Read 0 False False)",
        "(Alternatives (Last 3 4) 800 ((Estimate (lab) (direct) (STV 1 1/2))))", "NotSupported"])
    program = [source]
    for n, b, t in product((0, 1, 2, 6), ("left", "right"), (0, 1, 7)):
        program.append(f"!(station {n} {b} {t} (App (Fst (Ref result)) {n}))")
        answers.append(f"(Report {b} (Last {n} {n+1}) (Via {b} (Given reading)) (STV 3/4 1/2))")
        program.append(f"!(station {n} {b} {t} (Ref first-index {n+1}))")
        answers.append("Rejected")
    # Enumerate all remaining sources. Both relay proofs need the same
    # reading, so the set of sources can pay for at most one of them.
    for a, b, shared, direct in product((False, True), repeat=4):
        names = [name for name, kept in zip(("left", "right", "reading", "direct"),
                                            (a, b, shared, direct)) if kept]
        live = "(" + " ".join(names) + ")"
        count = (a + b) * shared
        program.append(f"!(view &paths {live})")
        answers.append(f"(Read {count} {bool(count)} {bool(count)})")
        program.append(f"!(rev:confirm (Last 3 4) 800 &pool {live} &west)")
        answers.append("Supported" if a and shared and direct else
                       "NotSupported" if count or direct else "NoEvidence")
        program.append(f"!(rev:confirm (Last 3 4) 800 &pool {live} "
                       "(Estimate (sort-atom (left right)) (sort-atom (reading left right)) "
                       "(STV 3/4 2/3)))")
        answers.append("NotSupported" if count or direct else "NoEvidence")
    r.check("\n".join(program), *answers, args=("--quiet",))


def universe_codes(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    payload = ("(Checked (Sigma Side (IndG Side (Params) (Lam (Sort 0)) "
               "(Cases (Case left Nat) (Case right (Id Nat zero zero))) (Indices) (idx 0))))")
    r.check((root / "universe_codes.metta").read_text(),
            "(Checked (Pi (Sort 0) (Pi (Pi (idx 0) (Sort 0)) (Pi (idx 1) "
            "(Pi (App (idx 1) (idx 0)) (Id (App (idx 2) (idx 1)) (idx 0) (idx 0)))))))",
            "Rejected", "(AtZero (Sort 1) (Refl (Refl zero)) (Answers ((Refl (Refl zero)))))",
            "(Routes False True (Sort 4) (Sort 4))",
            "(Rejected lift 2 4 1)", "(Rejected lift 1 0 1)",
            "(Rejected type-mismatch (type:check (Ann (Sort 0) (Sort 0)) (Sort 0) (Levels 0 0 0)))",
            "(Outside code)", "(Checked (Sigma Nat (Id Nat (idx 0) zero)))", "Rejected",
            "(Fibre (Equal (Sort 0)) (Checked (Id (Id Nat zero zero) (Refl zero) (Refl zero))) Rejected)",
            "(Checked (Sort 3))",
            "(Rejected type-mismatch (type:check (Sort 2) (Sort 2) (Levels 0 0 0)))",
            "(Rejected type-mismatch (type:check Nat (Ann (Sort 0) Nat) (Levels 0 0 0)))",
            "Residual", payload, payload, "Rejected", "(Checked (Id Nat zero zero))",
            args=("--quiet",))
    header = """
      !(import! &self level)
      !(import-as! &self mathematics math)
      !(bind! &m (math:freeze))
      !(bind! &b (quote (Levels 0 0 0)))
      (= (inspect-code $c)
        (case (level:decode &m $c &b)
          (((Decoded $same (Has $body (Sort $i))) (Got $i (== $c $same)))
           ($bad $bad))))
    """
    r.check(header + """
      !(inspect-code (quote (Universe -1)))
      !(inspect-code (quote (Parameter zero Nat)))
      !(inspect-code (quote (Product (Universe 2) (Universe 3))))
      !(inspect-code (quote (Parameter 0 $hole)))
      !(inspect-code (quote (NewCode zero)))
      !(inspect-code (quote (Product (Universe 0) (fn X (Parameter 0 X)))))
      !(inspect-code (quote (Product (Universe 1) (fn X (Parameter 0 X)))))
      !(inspect-code (quote (Product (Universe 0) (fn X (Parameter 0 (App X zero))))))
      !(inspect-code (quote (Identity (Parameter 0 Nat) zero (succ zero))))
      !(car-atom (level:check &m (quote (Identity (Parameter 0 Nat) zero (succ zero)))
                     (quote (Refl zero)) &b))
    """, "InvalidLevel", "InvalidLevel", "(Outside binder)", "OpenCode", "(Outside code)",
            "(Got 1 True)",
            "(Rejected type-mismatch (type:check (Pi (Sort 1) (Ann (Sort 0) (idx 0))) (Sort 2) (Levels 0 0 0)))",
            "(Rejected not-function (type:check (Pi (Sort 0) (Ann (Sort 0) (App (idx 0) zero))) "
            "(Sort 1) (Levels 0 0 0)))", "(Got 0 True)", "Rejected", args=("--quiet",))

    # Mixed levels and cumulative routes.
    for i in (0, 1, 2, 5, 23):
        program, expected = [header], []
        for j in (0, 1, 3, 5, 29):
            for op in ("Product", "Sum"):
                program.append(f"!(inspect-code (quote ({op} (Universe {i}) (fn a (Universe {j})))))")
                expected.append(f"(Got {max(i, j) + 1} True)")
            program.append(f"!(inspect-code (quote (Lift {i + 1} {j} (Universe {i}))))")
            expected.append(f"(Got {j} True)" if i < j else f"(Rejected lift {i+1} {j} {i+1})")
        r.check("\n".join(program), *expected, args=("--quiet",))


def raised_levels(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "levels.metta").read_text(),
            "()", "()", "(Rejected type-mismatch (type:infer (Ref identity (Sort 0) Nat)))",
            "(Answers (Nat))", "(Answers ((Typed (Sort 1))))",
            "(Answers ((Typed (List (Sort 0)))))",
            "(Answers ((Rejected type-mismatch (type:infer (List (Sort 1))))))",
            "InvalidLevel")
    r.check("""
        !(import! &self level)
        (: x (Definition (Code Nat) (quote zero)))
        !(level:instance 1)
        !(level:instance 1.5)
    """, "()", "ContainsQuotation", "InvalidLevel")
    r.check("""
        !(import! &self level)
        (: T (Definition (Sort 0) (Sort 1)))
        !(level:instance 2)
    """, "()", "(Unadmitted type-mismatch)")


def mutual_families(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "rose_tree.metta").read_text(),
            "()", "()", "()", "(Answers ((Typed (Syntax tree))))",
            "(Answers ((Rejected type-mismatch (type:infer (node leaf)))))",
            "(Answers ((Normal Nat (succ (succ (succ zero))))))",
            "(Unadmitted negative-occurrence)", "InvalidFields")
    r.check("""
        !(import-as! &self mutual block)
        !(bind! &spec (quote ((Data exp Expr ((literal (Nat)) (compute (Statement))))
                               (Data stmt Statement ((emit (Expr)) (done ()))))))
        !(bind! &m (module:install (block:elaborate Kind Syntax &spec)))
        !(module:query &m (quote (type:infer (compute (emit (literal zero))))))
        !(module:query &m (quote (type:infer (emit (compute done)))))
        !(module:query &m (quote (type:infer (compute (literal zero)))))
        !(block:elaborate Kind Syntax (quote ((Data exp Expr ()) (Data exp Another ()))))
        !(block:elaborate Kind Syntax (quote ((Data exp Expr ()) (Data stmt Expr ()))))
    """, "()", "()", "()", "(Answers ((Typed (Syntax exp))))",
            "(Answers ((Typed (Syntax stmt))))",
            "(Answers ((Rejected type-mismatch (type:infer (compute (literal zero))))))",
            "DuplicateSort", "DuplicateSort")


def family_laws(r):
    # A constructor always increments the index. Its recursive argument
    # can be direct, under a function, or on either side of a pair.
    # Derive the answer from depth, not the output of either evaluator.
    for field, kids, use in (
            ("(Sprig k)", "{prev}", "ih"),
            ("(Pi z Nat (Sprig k))", "(fn z {prev})", "(App ih zero)"),
            ("(Sigma p (Sprig k) (Sprig k))", "(Pair {prev} {prev})", "(Fst ih)"),
            ("(Sigma p (Sprig k) (Sprig k))", "(Pair {prev} {prev})", "(Snd ih)")):
        src = [f"""(: Sprig (Inductive 0 (Pi k Nat (Sort 0))
            (Constructors (tip (Sprig zero))
              (grow (Pi k Nat (Pi kids {field} (Sprig (succ k))))))))"""]
        start = ("(IndG Sprig (Params) (fn k (fn tree Nat)) "
                 f"(Cases (Case tip zero) (Case grow (fn k (fn kids (fn ih (succ {use}))))))")
        index, term = "zero", "tip"
        answers = []
        for _ in range(4):
            wrong = index
            term = f"(grow {index} {kids.format(prev=term)})"
            index = f"(succ {index})"
            rec = f"{start} (Indices {index}) {term})"
            via_j = f"(J Nat {index} (fn y (fn p Nat)) {rec} {index} (Refl {index}))"
            src.extend((f"!(type:normal {rec})", f"!{rec}",
                        f"!(type:equal Nat {via_j} {index})",
                        f"!(type:check {term} (Sprig {index}))",
                        f"!(case (type:check {term} (Sprig {wrong})) "
                        "(((Rejected type-mismatch $x) mismatch) ($other unexpected)))"))
            answers.extend((f"(Normal Nat {index})", index, "(Equal Nat)",
                            f"(Checked (Sprig {index}))", "mismatch"))
        r.check("\n".join(src), *answers)


def equation_methods(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "contract_reuse.metta").read_text(),
            *["()"]*9, "(Answers (zero))", "(Answers ((succ zero)))", "7",
            "(NotReviewed Unavailable)", "()", "()", "Unavailable",
            "(Explained 4 (Pair (Refl (succ (succ (succ (succ zero))))) "
            "(Ref right-zero (succ (succ (succ (succ zero)))))))", "()", "()", "endpoints",
            "()", "(NeedSuccessors 8)",
            "(Rebuilt (Pair (Refl (succ (succ (succ (succ zero))))) "
            "(Ref right-zero (succ (succ (succ (succ zero)))))))", "NotWitnessed", "BadArgument")
    r.check((root / "revised_recursion.metta").read_text(),
            *["()"]*5, "7", "different", "SameNumbers", "(NotReviewed Unavailable)",
            "(Executions 1 0 0 native)")
    source = (root / "compiled_recursion.metta").read_text()
    seven = "(Answers ({}))".format("(succ "*7 + "zero" + ")"*7)
    r.check(source, *["()"]*5, "matches", "different", seven, seven, "7", "4", "11", "4099",
            "BadArgument", "(Executions 4 0 0 native)", str(2**63+3),
            "(Executions 4 1 0 declined)")
    setup = source.split("!(aff:review")[0]
    r.check(setup + """
        !(bind! &false (let (Source $header $first $second) &doc
             (module:install (quote (Source $header $first $second
               (Record (: rec.double (Definition (Pi n Nat (Pi m Nat Nat)) (fn n (fn m m))))))))))
        !(module:query &false (quote (rec.double zero zero)))
        !(module:query &false (quote (Ref rec.double zero zero)))
        !(aff:prepare &false 3)
        !(aff:prepare &m -1)
        !(aff:prepare &m 1.5)
        !(aff:prepare &m 9223372036854775808)
        !(aff:apply &p 1.5)
        !(let (EquationMethod $s $h) &p (add-atom $s (quote (= (scan-nat $a $b $c $d) -42))))
        !(aff:apply &p 3)
        !(let (EquationMethod $s $h) &p
           (remove-atom $s (quote (= (scan-nat $a $b $c $d) -42))))
        !(aff:apply &p 3)
        !(bind! &comp (quote (Source (Record (: rec.z (Pi n Nat (Pi m Nat Nat))))
            (Record (= (rec.z zero $x) (Snd (Pair $x zero))))
            (Record (= (rec.z (succ $k) $b) $b)))))
        !(bind! &other (eqs:install &comp))
        !(module:query &other (quote (Ref rec.z zero (succ zero))))
        !(aff:prepare &other 3)
    """, *["()"]*6, "(Answers ((succ zero)))", "(Answers (zero))", "MismatchedDefinition",
            "BadArgument", "BadArgument", "NotPrepared", "BadArgument", "()", "Changed", "()",
            "11", "()", "()", "(Answers (zero))", "Outside")
    # The inner successors do not contribute when the previous call
    # discards its argument. Treating every update as a shift is wrong.
    r.check("""
        !(import-as! &self equations eqs)
        !(import-as! &self affine aff)
        !(bind! &doc (quote (Source
            (Record (: rec.double (Pi n Nat (Pi m Nat Nat))))
            (Record (= (rec.double zero $i) (succ zero)))
            (Record (= (rec.double (succ $k) $b) (succ (rec.double $k (succ (succ $b)))))))))
        !(bind! &m (eqs:install &doc))
        !(bind! &plan (aff:prepare &m 19))
        !(aff:apply &plan 3)
        !(aff:apply &plan 1000000)
        !(aff:stats &plan)
    """, *["()"]*5, "4", "1000001", "(Executions 2 0 0 native)")


def theory_changes(r):
    # Three Spaces compete for two compiled contexts. Edits to either
    # a returning caller or a visited theory must be seen on re-entry.
    missing = "(Residual unknown-definition (type:infer (Ref basis)))"
    r.check("""
        (= (where) home)
        !(bind! &cell (new-space))
        !(bind! &other (new-space))
        !(add-atom &cell (quote (= (where) away)))
        !(add-atom &other (quote (= (where) elsewhere)))
        !(in &cell (where))
        !(where)
        !(in &cell (where))
        !(add-atom &cell (quote (= (where) again)))
        !(in &cell (where))
        !(remove-atom &cell (quote (= (where) away)))
        !(in &cell (where))
        !(in &other (where))
        !(in &cell (where))
        !(in &cell (type:infer (Ref basis)))
        !(add-atom &cell (quote (: basis (Definition Nat zero))))
        !(in &cell (type:infer (Ref basis)))
        !(in &cell (type:normal (Ref basis)))
        !(remove-atom &cell (quote (: basis (Definition Nat zero))))
        !(in &cell (type:infer (Ref basis)))
        !(where)
        !(remove-atom &self (quote (= (where) home)))
        !(in &cell (where))
        !(where)
    """, *["()"]*4, "away", "home", "away", "()", ["again", "away"], "()",
            "again", "elsewhere", "again", missing, "()", "(Typed Nat)", "(Normal Nat zero)",
            "()", missing, "home", "()", "again", "(where)")


def observation_law(r):
    # For each omission, two programs agree at every other probe.
    probes = ((0,0), (0,1), (1,0), (1,1), (2,0))
    cases = (
        (("$x", "zero"), ("(succ zero)", "zero"), 0, 1),
        (("$x", "zero"), ("zero", "zero"), 1, 0),
        (("(succ $x)", "(rec.f $k (rec.f $k $x))"),
         ("(succ $x)", "(succ (succ (succ $k)))"), 2, 3),
        (("zero", "$x"), ("zero", "zero"), 1, 0),
        (("zero", "$k"), ("zero", "zero"), 1, 0),
    )

    def install(name, z, s):
        return f"""!(bind! &{name} (eqs:install (quote (Source
            (Record (: rec.f (Pi n Nat (Pi m Nat Nat))))
            (Record (= (rec.f zero $x) {z}))
            (Record (= (rec.f (succ $k) $x) {s}))))))"""

    def unary(value):
        return "(succ "*value + "zero" + ")"*value

    load = "!(import-as! &self equations eqs) !(import-as! &self affine aff)"
    for (n, x), (before, after, a, b) in zip(probes, cases, strict=True):
        r.check("\n".join((load, install("a", *before), install("b", *after),
                           "!(aff:compare &a &b)", "!(aff:compare &b &a)")),
                *["()"]*4, f"(Different {n} {x} {unary(a)} {unary(b)})",
                f"(Different {n} {x} {unary(b)} {unary(a)})")

    # The same unsupported body on both sides is not a proof of equality.
    r.check(load + install("m", "(Snd (Pair $x zero))", "$x") + "!(aff:compare &m &m)",
            "()", "()", "()", "(Unresolved (Outside Outside))")


def adaptive_recursion(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    source = (root / "adaptive_recursion.metta").read_text()
    # The call tree is full binary. With setup paid, each request costs
    # the smaller of the full tree and the loop. Check the first prefix
    # that crosses the setup price, including an exact tie.
    for price in (0, 3, 6, 9, 100):
        for inputs in ((2, 2, 2, 0, 5), (1, 0, 1, 0), (3, 1, 3, 2)):
            text = source.replace("start &m 3 6", f"start &m 3 {price}")
            text = text.replace("2 2 2 0 5", " ".join(map(str, inputs)))
            plain = [2**(n+1)-1 for n in inputs]
            ready = [n+2 for n in inputs]
            benefit = [max(0,a-b) for a,b in zip(plain,ready,strict=True)]
            buy = next((i for i in range(len(inputs)) if sum(benefit[:i+1]) > price), len(inputs))
            events, spent = [], 0
            for i, n in enumerate(inputs):
                if i < buy or plain[i] <= ready[i]:
                    route, cost = "Source", plain[i]
                elif i == buy:
                    route, cost = "Prepare", price + ready[i]
                else:
                    route, cost = "Scan", ready[i]
                events.append(f"(Visit {n} {3+2**n} {route} {cost})")
                spent += cost
            assert spent <= 2*min(sum(plain), price+sum(ready))
            r.check(text, *["()"]*6, f"(Batch ({' '.join(events)}) {spent})")
    # Neither a step without calls nor a linear one requires purchase.
    setup = source.split("!(bind! &session")[0]
    for step, value, charge in (("$k", 6, 1), ("(rec.double $k $b)", 4, 8)):
        text = setup.replace("(rec.double $k (rec.double $k $b))", step)
        r.check(text + """
            !(let (Served $y $how $fee $kept) (demand:ask (demand:start &m 3 0) 7)
                  (Visit $y $how $fee))""",
                *["()"]*5, f"(Visit {value} Source {charge})")
    r.check("""
        !(import-as! &self equations eqs)
        !(import! &self demand)
        !(bind! &doc (quote (Source
            (Record (: rec.double (Pi n Nat (Pi m Nat Nat))))
            (Record (= (rec.double zero $i) (succ $i)))
            (Record (= (rec.double (succ $k) $b) (rec.double $k (rec.double $k $b)))))))
        !(bind! &m (eqs:install &doc))
        !(bind! &trial (demand:start &m 3 6))
        !(demand:ask &trial -1)
        !(demand:start &m -1 0)
        !(demand:start &m 3 0.5)
        !(demand:quote 2 6 1000000)
        !(let (Served $y $how $fee $kept) (demand:ask &trial 5)
            (let (Demand $module $name $x $price $r (Ready (EquationMethod $local $h))) $kept
               (let $_ (add-atom $local (quote (= (scan-nat $a $b $c $d) -42)))
                 (demand:ask $kept 5))))
    """, *["()"]*5, "BadArgument", "BadArgument", "BadArgument", "1000009",
            "(Unserved Changed)")


def scoped_records(r):
    # Identical private patterns are variants. Duplicates are separate
    # occurrences. A different variable topology is not a variant.
    r.check("""
(= (wrap $v) (fn i (Pair $v i)))
(= (wrap $z) (fn j (Pair $z j)))
(= (wrap $v) (fn i (Pair i $v)))
!(count (reify (match &self (= (wrap $v) (fn x (Pair $v x))) found)))
!(count (reify (wrap a)))
!(remove-atom &self (quote (= (wrap $new) (fn y (Pair $new y)))))
!(count (reify (wrap a)))
!(count (reify (match &self (= (wrap $t) (fn z (Pair $t z))) found)))
!(count (transform:commit-one &self (take (= (wrap $p) (fn y (Pair $p y)))) (done)))
!(count (reify (match &self (done) yes)))
!(App (wrap a) b)
(= (relation $x $y) (Pair $x $y))
!(remove-atom &self (quote (= (relation $u $u) (Pair $u $u))))
!(relation a b)
!(remove-atom &self (quote (= (relation a b) (Pair a b))))
!(relation a b)
!(remove-atom &self (quote (= (relation $u $v) (Pair $u $v))))
!(relation a b)
    """, "2", "3", "()", "2", "1", "1", "1", "(Pair b a)", "()",
            "(Pair a b)", "()", "(Pair a b)", "()", "(relation a b)")
    # A variable from a specific capture cannot be invented by renaming.
    r.check("""
!(add-atom &self (capture ($x) (stored $x)))
!(remove-atom &self (quote (stored $y)))
!(count (reify (match &self (stored $v) present)))
!(add-atom &self (quote (stored $z)))
!(remove-atom &self (quote (stored $y)))
!(count (reify (match &self (stored $v) present)))
!(let $v (match &self (stored $x) $x)
    (remove-atom &self (capture ($v) (stored $v))))
!(count (reify (match &self (stored $v) present)))
    """, "()", "()", "1", "()", "()", "1", "()", "0")
    # Same type but different meaning. Old code reads live references.
    # An explicitly frozen module preserves its original interpretation.
    r.check("""
!(import! &self stage)
!(import-as! &self mathematics math)
(: measured (Definition (Pi i Nat Nat) (fn i (succ i))))
!(bind! &saved (stage:build (quote (Ref measured)) (quote (zero))))
!(bind! &world (math:freeze))
!(bind! &stamp (let (Staged $q $t) &saved (math:review &world (quote (type:normal (Unquote $q))))))
!(stage:run &saved)
!(remove-atom &self (quote (: measured (Definition (Pi i Nat Nat) (fn i (succ i))))))
!(stage:run &saved)
!(add-atom &self (quote (: measured (Definition (Pi i Nat Nat) (fn i i)))))
!(stage:run &saved)
!(math:recheck (math:freeze) &stamp)
!(math:recheck &world &stamp)
!(let (Staged $q $t) &saved (module:query &world (quote (type:normal (Unquote $q)))))
    """, *["()"]*5, "(Normal Nat (succ zero))", "()",
            "(NotStaged (Residual unknown-definition (type:check "
            "(CodeApp (quote (Ref measured)) (quote zero)) (Code Nat))))",
            "()", "(Normal Nat zero)", "ChangedSignature", "Replayed",
            "(Answers ((Normal Nat (succ zero))))")


def staged_lookup(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "staged_lookup.metta").read_text(),
            "()", "()", "()", "False",
            "(Normal (Code Bool) (quote (App (App (App (App (Ref vector-index::at-tuple) Bool) "
            "(succ (succ zero))) (App (App (App (Ref vectors::pack-vector) Bool) (succ (succ zero))) "
            "(vectors::Cons Bool (succ zero) True (vectors::Cons Bool zero False (vectors::Nil Bool))))) "
            "(Ref vector-index::next-index (succ zero) (Ref vector-index::first-index zero)))))",
            "(Normal (Id Bool False False) (Refl False))", "()",
            "(Ascribed (Pair (succ zero) vectors::end))", "(Normal Bool False)", "(Refused type-mismatch)",
            "(Typed (Pi (Code Nat) (Pi (Code (Id Nat zero (succ (Unquote (idx 0))))) empty::Void)))",
            "(Rejected type-mismatch (type:normal (Ref vector-index::exclude-length (quote zero) (quote (Refl zero)))))",
            "(Normal (Sigma Bool vectors::End) (Pair True vectors::end))")
    r.check("""
!(import! &self stage)
!(bind! &trial (stage:build (quote (fn a Nat (fn b Nat (Refl a)))) (quote ((succ zero) zero))))
!(stage:article 0 128 &trial)
!(stage:run &trial)
!(stage:review host:staging "tower" 0 128 &trial)
!(stage:run (Staged (quote (quote zero)) (quote (Id Nat zero zero))))
!(stage:run (stage:build (quote (fn f (Pi n Nat Nat) (App f zero))) (quote ((fn x (succ x))))))
!(stage:run (stage:build (quote (fn f (Pi n Nat Nat) (App f zero))) (quote ((fn x Bool x)))))
!(stage:run (stage:build (quote (fn f Nat zero)) (quote ((add-atom &self trap)))))
!(count (reify (match &self trap hit)))
!(stage:run (stage:build (quote (fn i Nat zero)) (quote (zero zero))))
!(type:infer (fn n Nat (quote n)))
    """, "()", "()",
            "(Stage 0 128 0 (CodeApp (CodeApp (quote (Lam Nat (Lam Nat (Refl (idx 1))))) "
            "(quote (succ zero))) (quote zero)) (quote (App (App (Lam Nat (Lam Nat "
            "(Refl (idx 1)))) (succ zero)) zero)) (Id Nat (succ zero) (succ zero)))",
            "(Normal (Id Nat (succ zero) (succ zero)) (Refl (succ zero)))", "Unavailable",
            "(NotStaged (Rejected type-mismatch (type:check (quote zero) (Code (Id Nat zero zero)))))",
            "(Normal Nat (succ zero))",
            "(NotStaged (Rejected domain (type:check (Lam Bool (idx 0)) (Pi Nat Nat))))",
            "(NotStaged (Residual unknown (type:check (add-atom &self trap) Nat)))",
            "0", "(NotStaged (NotFunction Nat))",
            "(Rejected stage-capture (type:infer (Lam Nat (quote (idx 0)))))")

    def nat(k):
        return "(succ "*k + "zero" + ")"*k

    def vec(items):
        if not items:
            return "(Nil Nat)"
        return f"(Cons Nat {nat(len(items)-1)} {nat(items[0])} {vec(items[1:])})"

    def index(n, i):
        if i == 0:
            return f"(Ref first-index {nat(n-1)})"
        return f"(Ref next-index {nat(n-1)} {index(n-1, i-1)})"

    # Every in-range position, two encodings, a bound carried by the
    # index and an equality term using J. Literal values repeat.
    for n in range(1, 7):
        items = [(n+2*i)%5 for i in range(n)]
        listing = vec(items)
        expected = ["()", "()"]
        source = ["""!(import! &self vectors (Cons Nil))
!(import! &self vector-index
   (at-vector first-index next-index run-stage-vector stage-vector))"""]
        for pos, k in enumerate(items):
            witness = index(n, pos)
            argv = f"(quote Nat) (quote {nat(n)}) (quote {listing}) (quote {witness})"
            value = nat(k)
            source.extend([f"!(Ref at-vector Nat {nat(n)} {listing} {witness})",
                           f"!(type:normal (Unquote (Ref stage-vector {argv})))",
                           f"!(type:normal (Ref run-stage-vector {argv}))"])
            expected.extend([value, f"(Normal Nat {value})",
                             f"(Normal (Id Nat {value} {value}) (Refl {value}))"])
        # An index with the wrong length cannot be spliced in even when
        # its represented number (zero) is still in range.
        bad = index(n+1, 0)
        source.append(f"""!(case (type:infer (Ref stage-vector (quote Nat)
            (quote {nat(n)}) (quote {listing}) (quote {bad})))
             (((Rejected $why $term) refused) ($other unexpected)))""")
        expected.append("refused")
        r.check("\n".join(source), *expected)


def family_review(r):
    root = Path(__file__).resolve().parents[2] / "examples" / "relay"
    r.check((root / "family_review.metta").read_text(),
            "()", "(Typed (Series gauge (succ zero)))",
            "(Rejected type-mismatch (type:infer (record gauge zero (ticks (succ zero)) (start gauge))))",
            "()", "()", "(NotSelected (Reading Instrument Series) (Instrument Reading Series))",
            "(NotSelected (Reading Missing) (Reading))", "Unavailable", "()",
            "(Normal (Series gauge (succ zero)) (record gauge zero (depth (succ zero)) (start gauge)))",
            "Unavailable", "()", "Unavailable", "Unavailable")
    r.check("!(import! &self formation) (: x (Definition Nat zero)) "
            "!(formation:source (quote (x x))) !(formation:source (quote ())) "
            "!(formation:source (quote (x)))",
            "()", "(NotSelected (x x) (x))", "(NotSelected () ())",
            "(Declarations (: x (Definition Nat zero)))")
    # Storing a universe requires a strict step. Merely abstracting
    # over it does not, even in a family in the lowest universe.
    for i, j in product(range(4), repeat=2):
        r.check(f"(: Stored (Inductive 0 (Sort {j}) (Constructors (wrap (Pi T (Sort {i}) Stored))))) "
                "!(type:induction Stored)",
                f"(Induction Stored (Inductive 0 (Sort {j}) (Constructors "
                f"(wrap (Pi (Sort {i}) Stored) (Fields Data)))))" if i < j else
                "(InvalidSignature Stored large-field)")
        r.check(f"(: Arg (Inductive 1 (Pi A (Sort {i}) (Sort {j})) "
                f"(Constructors (emptyArg (Pi A (Sort {i}) (Arg A)))))) !(type:induction Arg)",
                f"(Induction Arg (Inductive 1 (Pi (Sort {i}) (Sort {j})) "
                f"(Constructors (emptyArg (Pi (Sort {i}) (Arg (idx 0))) (Fields)))))")


def induction_review(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "induction_review.metta").read_text(),
            "()",
            "(Normal (Sigma Nat (Sigma Nat (Id Nat (idx 1) (succ zero)))) "
            "(Pair (succ zero) (Pair (succ (succ zero)) (Refl (succ zero)))))",
            "(Rejected type-mismatch (type:infer (counted Nat (succ zero) (begin Nat zero))))",
            *["()"] * 5, *["Unavailable"] * 3)
    r.check("!(import! &self formation) (: sample (Definition Nat zero)) "
            "!(formation:client sample) !(formation:client missing) "
            "!(formation:eliminate host:formation \"formation\" 128 "
            "(formation:source (quote (missing))) () ())",
            "()", "(Has zero Nat)", "(NotAClient (NotSelected (missing) ()))",
            "(NotSelected (missing) ())")


def policy_gates(r):
    root = Path(__file__).resolve().parents[2]
    fixture = (root / "examples/relay/gate_chain.metta").read_text()
    r.check(fixture, *["()"]*5, "policy::pass", "policy::veto", "Allowed", "(Blocked 2)", "(Blocked 1)",
            "()", "(Blocked 2)", "(WrongObjection type-mismatch)", "(WrongObjection type-mismatch)",
            "Allowed", "(Normal (Id policy::Vote policy::veto policy::veto) (Refl policy::veto))")
    # Repeat one identical denying gate. There are two valid witnesses.
    # The first result is a policy choice, not uniqueness of evidence.
    r.check("""
      !(import! &self lists (cons nil))
      !(import! &self policy)
      !(import! &self policy (here later veto Vote))
      !(bind! &a (quote (fn n veto)))
      !(bind! &nil (quote (nil (Pi s Nat Vote))))
      !(bind! &one (cons (Pi s Nat Vote) &a &nil))
      !(bind! &two (cons (Pi s Nat Vote) &a &one))
      !(policy:review Nat zero &two)
      !(policy:replay Nat zero &two (here Nat zero &a &one (Refl veto)))
      !(policy:replay Nat zero &two (later Nat zero &a &one (here Nat zero &a &nil (Refl veto))))
    """, *["()"]*7, "(Blocked 1)", "(Blocked 1)", "(Blocked 2)")
    src = (root / "lib/relay_gates.metta").read_text()
    step = "(Ref both (App g ctx) rest)"
    if src.count(step) != 1:
        raise AssertionError("policy mutation not applied")
    # Drop a real gate from the computation. Keep the theorem unchanged.
    r.check(src.replace(step, "rest") + "\n!(type:infer (Ref veto-holds))",
            "()", "()", "(InvalidSignature veto-holds type-mismatch)")


def path_transport(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    r.check((root / "universe_transfer.metta").read_text(),
            "()", "(Normal Nat (succ (succ (succ zero))))", "(succ (succ (succ zero)))",
            "(Normal (Id (Sort 2) Nat Nat) (Refl Nat))", "()",
            "(Pair (Checked (Id Nat (succ (succ (succ zero))) (succ (succ (succ zero))))) "
            "(Checked (Id (Id (Sort 2) Nat Nat) (Refl Nat) (Refl Nat))))",
            "Unavailable", "Unavailable")
    r.check((root / "path_transport.metta").read_text(),
            *["()"] * 6, "not-convertible", "()",
            "(Normal (Id (Id (Sort 2) Nat Nat) (Refl Nat) (Refl Nat)) (Refl (Refl Nat)))",
            "(Refused type-mismatch)", "Unavailable")
    for a, b in product(range(4), repeat=2):
        r.check(f"""!(import! &self path)
            !(case (path:lift (quote (Sort {a})) (quote (Sort {b})))
                (((Has $term $T) Lifted) ((Rejected $why $q) (Refused $why))))""",
                "()", "Lifted" if a <= b else "(Refused type-mismatch)")


def live_policy(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    # The theorem comes from a paused proof search. It mentions the live
    # caller. A helper edit interrupts its module and blocks publication.
    for syntax, suffix in (("sexpr", ".metta"), ("indent", ".indent.metta")):
        program = root / "observations" / ("proved_permission" + suffix)
        r.check(program.read_text(), "(Page () paused)", "Checked", "((Reply 21 42))", "42",
                "watching", "(Page () paused)", "((Reply 21 42))", "(Page (42) more)",
                "22", "Rejected", "(Page () (interrupted changed-theory))",
                "changed-theory", "((Request 21))", "cancelled", "Checked",
                "changed-theory", "unauthorized", "(Committed ((Reply 21 42)))", "((Reply 21 42))",
                args=("--quiet", "--syntax", syntax))

    # Capture failed lookups, transitive reads and an open equation
    # alongside the explicit call. Equations elsewhere leave it intact.
    ordinary = """(: scale (-> Nat Nat))
(= (scale $n) (+ $n $n))
(: twice (-> Nat Nat))
(= (twice $n) (scale $n))
!(bind! &hall (world:recorded (quote ((Active)))))
!(bind! &pass (world:grant &hall (quote (Requires (Has (Refl zero) (Id Nat (twice zero) zero)) (Rule (read (Active)) (Granted))))))
!(bind! &ticket (propose &pass))
!(preview &ticket)
"""
    for removed, keep in (("(= (unrelated 0) zero)", True), ("(= (scale $n) (+ $n $n))", False)):
        r.check("(= (unrelated 0) zero)\n" + ordinary + f"""
!(remove-atom &self (quote {removed}))
!(commit &pass &ticket)
!(world:facts &hall)""", "((Granted))", "(Committed ((Granted)))" if keep else "changed-theory",
                "((Active) (Granted))" if keep else "((Active))", args=("--quiet",))
    for edit in ("(= (unrelated $x) $x)",
                 "(= (twice $x) $x)",
                 "(= (scale $x) $x)",
                 "(= (+ $x $y) zero)",
                 "(= ($fn $x) $x)",
                 "(= (ctx $f $x) bad)",
                 "(= (Id $x $y $z) Nat)",
                 "(: (Strategy scale) (demand eager))"):
        keep = edit.startswith("(= (unrelated ")
        r.check(ordinary + f"""!(add-atom &self (quote {edit}))
!(commit &pass &ticket)
!(world:facts &hall)""", "((Granted))", "(Committed ((Granted)))" if keep else "changed-theory",
                "((Active) (Granted))" if keep else "((Active))", args=("--quiet",))

    r.check((root / "live_policy.metta").read_text(),
            *["()"]*5, "Allowed", "()", "()", "((Sent send))", "()", "()",
            "(Blocked 2)", "changed-theory", "((Waiting send))", "(NoGrant endpoints)",
            "()", "()", "Allowed", "changed-theory", "()", "unauthorized", "()", "()",
            "(Committed ((Sent send)))", "spent", "((Sent send))")

    base = """!(bind! &w (world:recorded (quote ((Coin) (Coin)))))
!(bind! &r (quote (Rule (take (Coin)) (Done a))))
!(bind! &p (quote (Has (Refl zero) (Id Nat zero zero))))"""
    r.check(base + """
        !(world:grant &w (Requires (quote (Has (Refl zero) (Id Nat zero (succ zero)))) &r))
        !(world:grant &w (Requires (quote (Has missing Nat)) &r))
        !(world:grant &w (Requires (quote (Checked Nat)) &r))
        !(world:grant &w (Requires (quote (Has $x Nat)) &r))
        !(add-atom &self (quote (: broken (Definition Nat True))))
        !(world:grant &w (Requires &p &r))
        !(world:history &w)""",
        "()", "()", "()", "(Rejected endpoints (Has (Refl zero) (Id Nat zero (succ zero))))",
        "(Residual unknown (Has missing Nat))", "invalid-premise", "invalid-premise", "()",
        "(InvalidSignature broken type-mismatch)", "(History (Event 1 () (Initial ((Coin) (Coin)))))")

    # A model of two independent clocks plus revocation. A raw grant has
    # no declared dependence on the outside theory. A spent ticket is final.
    for guarded, changed, revoked, stale in product((False, True), repeat=4):
        rule = "(Requires &p &r)" if guarded else "&r"
        lines = [base, f"!(bind! &g (world:grant &w {rule}))",
                 "!(bind! &t (propose &g))", "!(add-atom &self (quote (Note 0)))",
                 "!(add-atom &self (quote (= (square $x) (* $x $x))))"]
        want = ["()"] * 7
        if changed:
            lines.append("!(add-atom &self (quote (: x Nat)))")
            want.append("()")
        if revoked:
            lines.append("!(world:revoke &w &g)")
            want.append("revoked")
        if stale:
            lines.append("!(let $h (world:grant &w &r) (commit $h (propose $h)))")
            want.append("(Committed ((Done a)))")
        reason = ("revoked" if revoked else "changed-theory" if guarded and changed else
                  "stale" if stale else None)
        lines.extend(["!(commit &g &t)", "!(commit &g &t)", "!(world:facts &w)"])
        want.extend([reason or "(Committed ((Done a)))", reason or "spent",
                     "((Coin) (Coin))" if reason and not stale else "((Coin) (Done a))"])
        r.check("\n".join(lines), *want)

    r.check(base + """
        !(bind! &g (world:grant &w (Requires &p &r)))
        !(bind! &t (propose &g))
        !(bind! &other (new-space))
        !(in &other (commit &g &t))
        !(commit &g &t)""", *["()"] * 6, "changed-theory", "(Committed ((Done a)))")
    r.check(base + """
        !(let (Mailbox $key $addr) (mail:new) (let $_ (bind! &key $key) (bind! &addr $addr)))
        !(bind! &ticket (world:grant &w (Requires &p &r) (For &addr demo)))
        !(bind! &g (mail:open &key &ticket demo))
        !(bind! &t (propose &g))
        !(world:seal &w)
        !(add-atom &self (quote (: x Nat)))
        !(commit &g &t)
        !(world:history &w)""", *["()"] * 7, "sealed", "()", "changed-theory",
        "(History (Event 1 () (Initial ((Coin) (Coin)))) (Event 2 (1) (Granted (Requires Rule))) "
        "(Event 3 (1 2) (Proposed ((Done a)))) (Event 4 (1 3) (Refused changed-theory)))")

    # A single lapsed member, not the first, must stop a whole round.
    for budget, changed in product(("4", "(cover 2)"), (False, True)):
        request = base + f"""
            !(bind! &a (world:grant &w (quote (Transform ((step one) (transform mark (take (Coin)) (make (Done a)))) (observe Done)))))
            !(bind! &b (world:grant &w (Requires &p (quote (Transform ((step one) (transform mark (take (Coin)) (make (Done b)))) (observe Done))))))
            !(bind! &both (Joint {budget} &a &b))
            !(bind! &t (propose &both))
            !(preview &t)"""
        view = f"(Round {budget} (Observed (Done a) (Done b)))"
        expect = ["()"] * 7 + [view]
        if changed:
            request += """
                !(add-atom &self (quote (: x Nat)))
                !(propose &both)
                !(commit &both &t)
                !(world:facts &w)"""
            expect.extend(["()", "changed-theory", "changed-theory", "((Coin) (Coin))"])
        else:
            request += "\n!(commit &both &t)"
            expect.append(f"(Committed {view})")
        r.check(request, *expect)


def results_policy(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    fixture = (root / "agent_results.metta").read_text()
    draft, revise = "(Result draft)", "(Result revise)"

    def justified(name):
        return f"(Result (Pair {name} (Refl policy::pass)))"

    waiting = ("(Waiting zero (Residual unknown (type:check (missing zero) "
               "(App (Lam policy::Vote) zero))))")
    r.check(fixture, *["()"]*8, [draft, draft, revise],
            [justified("draft"), justified("draft"), justified("revise")],
            [justified("draft"), waiting], draft, draft, [draft] * 2 + ["(Result send)"] * 2,
            "(Normal policy::Vote policy::veto)", "Refuted", "()", "()", "()", "(Committed ((Chosen draft)))",
            f"(Page ({justified('draft')} {justified('revise')}) complete)",
            "(Refused endpoints)", "((Chosen draft))", "Unavailable", "Unavailable")
    # Fail has no reachable return. Even an impossible postcondition
    # therefore needs no proof of an answer and produces no answer.
    r.check("""!(import! &self effects (Fail handle))
!(import! &self results (certify-results))
        !(count (reify (handle unknown (quote (Ref certify-results Nat (fn i Nat) Nat
            (fn n (Id Nat zero (succ zero))) (Fail Nat (fn i Nat) Nat) ())))))""", "()", "()", "0")
    # Change either reply under a binder; the other case cannot cover it.
    prefix = fixture.split("(= (feedback")[0]
    original = "(Cases (Case pass draft) (Case veto revise))"
    if prefix.count(original) != 1:
        raise AssertionError("ambiguous response mutation")
    for action in ("draft", "revise"):
        changed = prefix.replace(original, original.replace(action, "send"))
        r.check(changed + "\n!(type:infer zero)", *["()"]*8, "(InvalidSignature reasons endpoints)")
    # A reply-independent decision also invalidates the unchanged refutation.
    corrected = prefix.replace("(Case veto send)", "(Case veto draft)")
    r.check(corrected + "\n!(type:infer zero)", *["()"]*8,
            "(InvalidSignature mixed-refutation type-mismatch)")


def observation_table(r):
    root = Path(__file__).resolve().parents[2] / "examples/relay"
    fixture = (root / "observation_table.metta").read_text()
    r.check(fixture, "()", "()", "()", "clear", "ask",
            "(Normal (Id Next clear clear) (Refl clear))",
            "(Normal (Id Next ask ask) (Refl ask))", "Unavailable")
    # Change just the default, retaining every stored report. A test
    # looking only at recorded keys could never see this difference.
    call = "(Ref map-table Nat Report Next (Ref respond) (Ref observations))"
    if fixture.count(call) != 1:
        raise AssertionError("ambiguous table mutation")
    altered = fixture.replace(call, f"(Pair clear (Snd {call}))")
    r.check(altered.split("(: exact")[0] + "!(Ref answer zero) !(Ref answer (succ zero))",
            "()", "()", "()", "clear", "clear")
    r.check(altered.split("!(Ref answer zero)")[0] + "!(type:infer zero)",
            "()", "()", "()", "(InvalidSignature exact type-mismatch)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default="./cetta")
    r = Relay(parser.parse_args().binary)
    functions(r)
    work(r)
    activation(r)
    successor_visits(r)
    model_pages(r)
    worlds(r)
    replay(r)
    dependent(r)
    elimination_levels(r)
    written_equations(r)
    earlier_fields(r)
    linked_fields(r)
    result_types(r)
    family_changes(r)
    observed_functions(r)
    strategies(r)
    staged_work(r)
    ownership(r)
    presentations(r)
    families(r)
    scientist(r)
    consultation(r)
    adaptive(r)
    reports(r)
    study_revisions(r)
    specialization(r)
    knowledge(r)
    transforms(r)
    delegated(r)
    rounds(r)
    resources(r)
    boundary(r)
    presentations_io(r)
    interactive(r)
    sources(r)
    checkpoints(r)
    dependent_services(r)
    join_counts(r)
    superposition(r)
    trinity(r)
    trinity_readings(r)
    layers(r)
    occurrences(r)
    sketches(r)
    sessions(r)
    ranks(r)
    waves(r)
    ambient(r)
    streams(r)
    coherent(r)
    charts(r)
    lotteries(r)
    journals(r)
    causal(r)
    methods(r)
    learning(r)
    learned_map(r)
    consent(r)
    contextual_closures(r)
    scoped_patterns(r)
    retrieval(r)
    proof_services(r)
    lexical_values(r)
    open_values(r)
    long_runs(r)
    stages(r)
    vector_bridge(r)
    scoped_identity(r)
    local_derivations(r)
    typing_articles(r)
    generalization(r)
    clause_programs(r)
    clause_models(r)
    portfolios(r)
    revision(r)
    conversions(r)
    recursive_paths(r)
    fusion(r)
    typed_channels(r)
    typed_views(r)
    communities(r)
    running_annotations(r)
    arrow_checks(r)
    ordinary_claims(r)
    theorem_search(r)
    induction_search(r)
    queens(r)
    pattern_equations(r)
    implicit_arguments(r)
    local_regions(r)
    signature(r)
    equations(r)
    linked_equations(r)
    returned_evidence(r)
    indexed_equations(r)
    revised_equations(r)
    inspections(r)
    private_offers(r)
    retained_reads(r)
    revalidation(r)
    review_laws(r)
    scoped_observations(r)
    signals(r)
    natural_receipts(r)
    advancing(r)
    raised_levels(r)
    universe_codes(r)
    mutual_families(r)
    family_laws(r)
    equation_methods(r)
    theory_changes(r)
    observation_law(r)
    adaptive_recursion(r)
    scoped_records(r)
    staged_lookup(r)
    family_review(r)
    induction_review(r)
    policy_gates(r)
    path_transport(r)
    live_policy(r)
    results_policy(r)
    observation_table(r)
    print(f"PASS: {r.count} native Relay observations")


if __name__ == "__main__":
    main()
