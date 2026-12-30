#!/usr/bin/env python3
"""Acting atoms, lexical scope, quotation and growth of the space."""
from argparse import ArgumentParser
from itertools import permutations
import os
from pathlib import Path
import random
import re
import subprocess


class Reader:
    def __init__(self, binary, work, standalone):
        self.command = [str(binary.resolve(strict=True))]
        if not standalone:
            self.command += ["--lang", "tcalc"]
        work.mkdir(parents=True, exist_ok=True)
        self.source = work.resolve() / "reflection.tcalc"
        self.runs = 0

    def run(self, source, step="one", observe="outcomes", shortcuts="checked", native=False,
            *, cycle=False, states=None):
        text = f"(step {step}) (observe {observe})\n{source}\n"
        self.source.write_text(text)
        env = dict(os.environ, CETTA_CHECK=f"tcalc.shortcuts={shortcuts}")
        store = ["--space-engine", "native"] if native else []
        p = subprocess.run([*self.command, *store, self.source], text=True, capture_output=True,
                           timeout=30, env=env)
        self.runs += 1
        if (p.returncode or p.stderr or "(finished true)" not in p.stdout or
                "(shortcuts disagreed)" in p.stdout or f"(cycle {str(cycle).lower()})" not in p.stdout or
                (states is not None and f"(states {states})" not in p.stdout)):
            raise AssertionError((text, p))
        return [s for s in p.stdout.splitlines() if s.startswith(("(state ", "(outcome ", "(outcome)"))]

    def unfinished_input(self, source):
        self.source.write_text("(step one)\n" + source + "\n")
        p = subprocess.run([*self.command, self.source], text=True, capture_output=True, timeout=30)
        self.runs += 1
        assert p.returncode == 0 and not p.stderr, (source, p)
        assert "(finished false)" in p.stdout and "(states 0)" in p.stdout, (source, p)
        assert "(outcome" not in p.stdout, (source, p)

    def proof(self, source, expected):
        self.source.write_text("(step one)\n" + source + "\n")
        p = subprocess.run([*self.command, self.source], text=True, capture_output=True, timeout=30)
        self.runs += 1
        assert p.returncode == 0 and not p.stderr, (source, p)
        assert [x.split()[1] for x in p.stdout.splitlines() if x.startswith("(proof ")] == [expected], (source, p)

    def expect(self, source, *outcomes, **options):
        got = self.run(source, **options)
        wanted = [f"(outcome {result})" if result else "(outcome)" for result in outcomes]
        assert sorted(got) == sorted(wanted), (source, options, wanted, got)

    def reject(self, source, reason):
        self.source.write_text("(step one)\n" + source + "\n")
        p = subprocess.run([*self.command, self.source], text=True, capture_output=True, timeout=30)
        self.runs += 1
        assert p.returncode and reason in p.stderr and "(outcome" not in p.stdout, (source, p)


def actions(r):
    waiting = "(await (take (water)) (make (tea)))"
    brew = f"(whenever (take (go)) (make {waiting}))"
    r.expect(f"{brew} (go) (water)", f"(tea) {brew}")
    r.expect(f"{brew} (water)", f"(water) {brew}")
    r.expect(f"{brew} (go) (go) (water) (water)", f"(tea) (tea) {brew}")
    cancel = f"(transform cancel (take {waiting}) (make (no)))"
    race = f"{waiting} (water) {cancel}"
    for step in ("one", "bag", "maximal", "round", "synchronous"):
        r.expect(race, "(no) (water)", "(tea)", step=step)
    r.expect(f"(await (take (go)) (make {waiting})) (go) (water) {cancel}", "(no) (water)", "(tea)")
    r.expect(f"(@ {waiting}) (water)", f"(@ {waiting}) (water)")
    r.expect(f"(* (@ {waiting})) (water)", "(tea)")
    r.expect("(go) (await (take (go)) (malformed) (make (tea)))",
             "(await (take (go)) (malformed) (make (tea))) (go)")
    guarded = """(await (take (a $x)) (read (b $x)) (tell (= $x 3))
       (check (< $x 4)) (count 1 (b $x)) (absent (c $x)) (query (b $x)) (make (y $x)))"""
    r.expect(f"{guarded} (a 3) (b 3)", "(b 3) (y 3)")
    for rest in ("(c 3)", "(b 3)"):
        result = r.run(f"{guarded} (a 3) (b 3) {rest}")
        assert len(result) == 1 and "(a 3)" in result[0] and "(await " in result[0], result


def regions(r):
    # One physical row can have several selections. Neither a positional
    # index nor a second copy in a compressed store may lose a witness.
    for native in ([False, True] if len(r.command) > 1 else [False]):
        def guard(clause, row, expected):
            source = f"(go q) {row} (transform test (take (go $x)) {clause} (make (yes)))"
            r.expect(source, f"{row} " + ("(yes)" if expected else "(go q)"), native=native)

        guard("(absent (box ($h $x $y)))", "(box (bag a q))", False)
        guard("(absent (box ($h $x $y)))", "(box (bag a b))", True)
        guard("(any (y. (box (bag $x y))))", "(box (bag a q))", True)
        guard("(any (y. (box (vec $x y))))", "(box (vec a q))", False)
        guard("(count 1 (y. (box (bag $x y))))", "(box (bag a q))", True)
        guard("(count 2 (y. (box (bag $x y))))", "(box (bag q q))", True)
        project = "(transform t (take (go $x)) (collect (y. (box (bag $x y))) $r) (make (yes $r)))"
        for rows, result in [("(box (bag q q))", "q q"), ("(box (bag a q)) (box (bag a q))", "a a")]:
            r.expect(f"{project} (go q) {rows}", f"{rows} (yes (bag {result}))", native=native)
    query = "(collect (x. (a x)) $rows)"
    atoms = "(go) (a 2) (a 1) (a 1)"
    got = "(a 1) (a 1) (a 2) (got (bag 1 1 2))"
    for intro in ("transform t", "await"):
        rule = f"({intro} (take (go)) {query} (make (got $rows)))"
        for step in ("one", "bag", "maximal", "round", "synchronous", "every", "unique"):
            r.expect(f"{rule} {atoms}", got, step=step)
        r.expect(f"{rule} (go)", "(got (bag))")
        for mode in ("fast", "reference"):
            r.expect(f"{rule} (a 1) (a 2) (go) (a 1)", got, shortcuts=mode)
            assert r.run(f"{rule} {atoms}", observe="final", shortcuts=mode) == [f"(state {got})"]
    if len(r.command) > 1:
        # Native Space supplies a cursor and compressed copy counts. It
        # has no internal probe plan. A projection must open its body.
        rule = f"(transform t (take (go)) {query} (make (got $rows)))"
        r.expect(f"{rule} {atoms}", got, native=True)
        r.expect(f"{rule} (go)", "(got (bag))", native=True)
        r.expect("(transform t (take (go)) (any (x. (a x))) (count 3 (x. (a x))) "
                 "(absent (stop)) (make (ok))) " + atoms, "(a 1) (a 1) (a 2) (ok)", native=True)
    r.expect(f"(transform t (take (go)) {query} (make (got $rows))) (go) (a 1) (a 2) "
             "(transform s (take (a 1)) (make (b)))", "(a 2) (b) (got (bag 1 2))", step="every")
    r.expect(f"(transform t (take (go)) {query} (collect (y. (b $rows y)) $s) (make (after $s))) "
             "(go) (a 1) (b (bag 1) 3)", "(a 1) (after (bag 3)) (b (bag 1) 3)")
    for present in (False, True):
        r.expect(f"(transform t (take (go)) {query} (check (/= $rows (bag))) (make (got $rows))) "
                 "(go)" + (" (a 1)" if present else ""), "(a 1) (got (bag 1))" if present else "(go)")
    # A query may test a solution but cannot force the space to supply one.
    r.expect("(transform t (take (go)) (any (a $u)) (make (yes))) (go) (a 1)", "(a 1) (go)")
    r.expect("(transform t (take (go)) (any (a 1)) (make (yes))) (go) (a $u)", "(a ?0) (go)")
    r.expect("(transform t (take (go)) (any (a 1)) (make (yes))) (go) (a $u) (a 1)", "(a 1) (a ?0) (yes)")
    r.expect("(await (take (go)) (any (x. (a x))) (count 2 (y. (a y))) (make (yes))) (go) (a 1) (a 2)",
             "(a 1) (a 2) (yes)")
    same = "(transform t (take (go)) (collect (x. (e x x)) $r) (make (got $r)))"
    r.expect(f"{same} (go) (e 1 $u)", "(e 1 ?0) (go)")
    r.expect(f"{same} (go) (e 1 $u) (solve $u) (transform s (take (solve $w)) (tell (= $w 1)))",
             "(e 1 1) (got (bag 1))")
    r.expect(f"(transform t (take (go)) {query} (make (got $rows))) (go) (a $u) (cell $u) "
             "(transform s (take (got $l) (cell $w)) (tell (= $w 7)) (make (after $l)))",
             "(a 7) (after (bag 7))")
    r.expect("(transform t (take (go)) (collect (x. (f (y. (@apply x y)))) $r) (make (got $r))) "
             "(go) (f (y. (g y y)))", "(f (y. (g y y))) (got (bag (v. (g v v))))")
    r.expect("(transform t (take (go)) (collect (x. (f (y. (g x)))) $r) (make (got $r))) "
             "(go) (f (y. (g y))) (f (y. (g 1)))", "(f (y. (g 1))) (f (y. (g y))) (got (bag 1))")
    # A bag of data must not start a receiver or drop a quotation.
    body = "(clauses (take (trap)) (make (sprung)))"
    give = f"(transform t (take (go)) {query} (make $rows)) (go)"
    r.expect(f"{give} (trap) (a await) (a {body})", f"(a {body}) (a await) (bag await {body}) (trap)")
    r.expect(f"{give} (a *) (a (@ (sprung)))", "(a (@ (sprung))) (a *) (bag * (@ (sprung)))")
    r.reject("(transform t (collect (x. (a 1)) $r))", "must occur")
    r.reject("(transform t (collect (x. (y. (a x y))) $r))", "one outer binder")
    r.reject("(transform t (read (seen $r)) (collect (x. (a x)) $r))", "binds a new local")
    r.reject("(transform t (collect (x. (a $r x)) $r))", "binds a new local")


def members(r):
    select = "(transform select (take (choose (bag $x (@rest $r)))) (make (got $x $r)))"
    subject = "(choose (bag 1 2 3))"
    answers = ("(got 1 (bag 2 3))", "(got 2 (bag 1 3))", "(got 3 (bag 1 2))")
    for step in ("one", "bag", "maximal", "synchronous", "round"):
        r.expect(f"{select} {subject}", *answers, step=step)
    # All three alternatives need the same occurrence.
    r.expect(f"{select} {subject}", subject, step="every")
    r.expect("(transform t (take (bag $x (@rest $r))) (make (got $x $r))) (bag 1 2 3)", *answers)
    r.expect("(transform t (take (all (vec $x (@rest $r)))) (make (got $x $r))) (all (vec 1 2 3))",
             "(got 1 (vec 2 3))")
    r.expect("(transform t (take (go)) (check (= (vec 1 2) (vec 2 1))) (make (wrong))) (go)", "(go)")
    # A finite fan-out from a single snapshot. Equal subscriptions each
    # receive a copy. A rule guarded by absence of an earlier reply cannot
    # distinguish them.
    send = """(transform send (take (notice $n)) (collect (x. (listens x)) $all)
                (make (deliver $n $all)))
        (transform each (take (deliver $n (bag $x (@rest $r))))
                (make (told $x $n) (deliver $n (bag (@rest $r)))))
        (transform end (take (deliver $n (bag)))) (notice hello)"""
    for native in ([False, True] if len(r.command) > 1 else [False]):
        r.expect(f"{select} {subject}", *answers, native=native)
        r.expect("(transform pick (take (which $x) (all (bag $x (@rest $r)))) (make (got $x $r))) "
                 "(which 3) (all (bag 1 2 3))", "(got 3 (bag 1 2))", native=native)
        r.expect(send, "", native=native)
        listeners = "(listens ann) (listens bob) (listens bob)"
        r.expect(f"{send} {listeners}", f"{listeners} (told ann hello) (told bob hello) (told bob hello)",
                 native=native)
        for op, value, accepted in [("=", "2 1", True), ("=", "1 1", False), ("/=", "2 1", False),
                                    ("/=", "2 1 1", True)]:
            want = f"(want (bag {value}))"
            r.expect(f"(transform test (take (want $w)) (collect (x. (a x)) $r) (check ({op} $r $w)) "
                     f"(make (ok))) (a 1) (a 2) {want}", "(a 1) (a 2) " + ("(ok)" if accepted else want),
                     native=native)


def names(r):
    issue = "(transform issue (take (go)) (fresh $n) (make (b $n)))"
    # Neither a variable, a printable label nor a pair of exposed fields.
    for bad in ("(take (b 0))", "(take (b ν[0]))", "(take (b ($head $serial)))",
                "(take (b $n)) (tell (= $n 7))"):
        r.expect(f"{issue} (go) (transform wrong {bad} (make (bad)))", "(b ν[0])")
    r.reject("(transform bad (take (go $x)) (fresh $x))", "fresh binds a new local")
    r.reject("(transform bad (fresh $x) (fresh $x))", "fresh binds a new local")
    r.reject("(transform bad (fresh 1))", "name reservation")
    r.expect("(transform t (take (go)) (fresh $n) (make (result $n ν[0]))) (go)",
             r"(result ν[0] \ν[0])")
    pair = "(transform pair (take (go)) (fresh $x) (fresh $y) (make (p $x $y $x)))"
    for step in ("one", "bag", "maximal", "synchronous", "round", "every", "unique"):
        r.expect(f"{pair} (go)", "(p ν[0] ν[1] ν[0])", step=step)
        if step != "unique":
            r.expect(f"{issue} (go) (go) (go)", "(b ν[0]) (b ν[1]) (b ν[2])", step=step)
    # In a closed search a dead private name cannot affect the next step.
    # A projection exposes representation order, so its ledger stays concrete.
    forks = f"""{issue} (go)
      (transform skip (take (go)) (make (k)))
      (transform forget (take (b $x)) (make (k)))
      (transform final (take (k)) (fresh $x) (make (result $x)))"""
    rollback = "(transform bad (take (go)) (fresh $x) (absent (go)) (make (bad $x)))"
    for native in ([False, True] if len(r.command) > 1 else [False]):
        assert r.run(forks, native=native) in (["(outcome (result ν[0]))"], ["(outcome (result ν[1]))"])
        concrete = forks.replace("(take (k))", "(take (k)) (collect (x. (b x)) $old)")
        r.expect(concrete, "(result ν[0])", "(result ν[1])", native=native)
        jobs = " ".join(f"(start {i})" for i in range(6))
        assign = "(transform issue (take (start $i)) (fresh $n) (make (reply $i $n)))"
        [answer] = r.run(f"{jobs} {assign}", native=native, states=64)
        pairs = re.findall(r"\(reply (\d+) ν\[(\d+)\]\)", answer)
        assert len(pairs) == 6 and all(sorted(p) == list("012345") for p in zip(*pairs)), answer
        loop = ("(s) (transform issue (take (s)) (fresh $n) (make (tmp $n))) "
                "(transform drop (take (tmp $n)) (make (s)))")
        assert r.run(loop, native=native, cycle=True, states=2) == []
        aliases = ("(s) (transform same (take (s)) (fresh $n) (make (pair $n $n))) "
                   "(transform other (take (s)) (fresh $n) (fresh $m) (make (pair $n $m)))")
        r.expect(aliases, "(pair ν[0] ν[0])", "(pair ν[0] ν[1])", native=native)
        r.expect(f"{rollback} {issue} (go)", "(b ν[0])", native=native)
        r.expect(f"{issue} (go) (transform test (take (b $v)) (collect (x. (b x)) $s) (make (res $s)))",
                 "(res (bag ν[0]))", native=native)
        r.expect(f"{issue} (go) (go) (transform test (take (b $x) (b $y)) (check (/= $x $y)) (make (apart)))",
                 "(apart)", native=native)
    # A reply cannot be consumed by the other request's waiting continuation.
    mail = """(transform send (take (go $x)) (fresh $n)
          (make (ask $x $n) (await (take (answer $n $y)) (make (got $x $y)))))
        (transform server (take (ask $x $n)) (make (answer $n (for $x)))) (go 1) (go 2)"""
    for mode in ("fast", "checked", "reference"):
        r.expect(mail, "(got 1 (for 1)) (got 2 (for 2))", shortcuts=mode)
    # Opening the head cannot turn a bag into an ordered tuple.
    ordered = """(transform send (take (start $i)) (fresh $n) (make (row $i $n) (name $n)))
        (transform test (take (run)) (absent (start $x)) (collect (x. (name x)) $r) (make (choose $r)))
        (transform see (take (choose ($head $x $y))) (read (row $i $x)) (make (first $i)))
        (start a) (start b) (run)"""
    for form in ("(take (choose ($head $x $y)))",
                 "(take (choose $r)) (tell (= $r ($head $x $y)))",
                 "(take (choose $r)) (tell (= $s $r) (= ($head $x $y) $s))",
                 "(take (choose $r)) (tell (= ($head $x $y) $s) (= $s $r))"):
        for head in ("$head", "bag"):
            results = r.run(ordered.replace("(take (choose ($head $x $y)))", form).replace("$head", head))
            choices = {(re.search(r"\(first (\w)\)", s)[1], re.search(r"\(row (\w) ν\[0\]\)", s)[1])
                       for s in results}
            assert choices == {(a, b) for a in "ab" for b in "ab"}, results
    r.expect("""(transform join (take (go $r $s))
              (tell (= $r (bag $x $y)) (= $s (bag $a $b))) (make (pair $x $a)))
              (go (bag a b) (bag c d))""", *(f"(pair {x} {y})" for x in "ab" for y in "cd"))
    r.expect("""(transform see (take (go $r)) (tell (= $r ($h $x $y)))
              (check (= $x b)) (make (pair $x $y $r))) (go (bag a b))""", "(pair b a (bag a b))")
    r.expect("""(transform see (take (go $r)) (tell (= $r ($h $x $y)))
              (make (pair $x $y))) (go (vec a b))""", "(pair a b)")
    for test, expected in (("(absent (choose ($head $x $y)))", 0), ("(any (y. (choose (bag $x y))))", 4)):
        guarded = ordered.replace("(take (choose ($head $x $y)))", "(take (choose $r)) " + test)
        assert sum("(first " in state for state in r.run(guarded)) == expected
    for op in ("take", "read"):
        open_head = f"(transform pick (take (go)) ({op} (row ($h $x $y))) (make (at $h $x))) (go)"
        for head, choices in (("bag", "ab"), ("vec", "a"), ("tuple", "a")):
            row = f"(row ({head} a b))"
            tail = f" {row}" if op == "read" else ""
            r.expect(f"{open_head} {row}", *(f"(at {head} {x}){tail}" for x in choices))


def mobility(r):
    # A returned collection is available when the continuation is applied.
    # Before then its remainder is a neutral application below a binder.
    r.expect("""(collection row bag (rest bag))
              (transform ask (take (go)) (make (reply (r. (@ (out (row a (@rest (@apply r unit)))))))))
              (transform give (take (reply $k)) (make (* (@apply $k (e. (bag c b)))))) (go)""",
             "(out (row a b c))")
    r.expect("""(transform go (take (k $k $i)) (tell (= $i (z. a))) (make (* $k)))
              (k (@ (res (x. (m (@apply $u x))))) $u)""", "(res (x. (m a)))")
    r.expect("""(transform expand (take (a)) (make (b (s. s) $u $v (x. (@apply $v x)))))
              (a) (q $z)""", "(b (s. s) ?0 ?1 (x. (@apply ?1 x))) (q ?2)")
    # The received text must stand on its own, in a fresh arena.
    code = "(await (take (send water $x)) (make (cup $x)))"
    carrier = f"(send install (@ {code}))"
    installer = "(await (take (send install $p)) (make (* $p)))"
    trace = r.run(f"{carrier} {installer} (send water spring)", observe="run")
    assert len(trace) == 3 and trace[-1] == "(state (cup spring))", trace
    sent = r.run(f"{carrier} (send water spring)")
    assert len(sent) == 1 and "(send install (@" in sent[0] and "(send water spring)" in sent[0], sent
    r.expect(f"{sent[0][9:-1]} {installer}", "(cup spring)")
    r.expect(trace[1][7:-1], "(cup spring)")
    r.expect(f"{installer} {carrier} (send ice spring)",
             "(await (x. (clauses (take (send water x)) (make (cup x))))) (send ice spring)")
    peek = "(transform inspect (take (await $body)) (make (code (@apply $body 8))))"
    r.expect(f"{code} {peek}", "(code (clauses (take (send water 8)) (make (cup 8))))")
    renamed = code.replace("$x", "$y")
    for copies, expected in [(code, "(cup a) (send water a)"), (code + renamed, "(cup a) (cup a)")]:
        r.expect(f"{copies} (send water a) (send water a)", expected)
    same = r.run(f"(space set) {code} {renamed}")
    assert len(same) == 1 and same[0].count("(await ") == 1, same
    different = r.run(f"(space set) {code} {renamed.replace('cup', 'glass')}")
    assert len(different) == 1 and different[0].count("(await ") == 2, different
    r.expect("""(await (take (one $a)) (make (await (take (two $b))
      (make (await (take (three $c)) (make (answer $a $b $c)))))))
      (one x) (two y) (three z)""", "(answer x y z)")
    # The inner x binds only its own occurrence. The free x received
    # at the outer step is still free in the product under a third binder.
    nested = """(await (take (one $a)) (make (await (x. (clauses
      (take (two x)) (make (answer $a x (x. $a))))))))
      (one x) (two y)"""
    r.expect(nested, "(answer x y (x_1. x))")
    # Open the returned function on a different name. The free x must survive.
    r.expect(nested + " (transform open (take (answer $a $b $k)) "
             "(make (result $a $b (@apply $k probe))))", "(result x y x)")
    # Local scope spans the entire fixed transform, in either order.
    take = "(take (go $x))"
    make = "(make (await (take (msg $x)) (make (ok $x))))"
    for clauses in (take + make, make + take):
        r.expect(f"(transform send {clauses}) (go 1) (msg 1)", "(ok 1)")
        r.expect(f"(transform send {clauses}) (go 1) (msg 2)", "(await (take (msg 1)) (make (ok 1))) (msg 2)")
    # Shorthand binds a local at any clause, once per firing. An explicit
    # zero-parameter body leaves the free variable in the ambient frame.
    r.expect("(await (take (water)) (make (tea $u))) (water)", "(tea ?0)")
    r.expect("(await (take (go)) (absent (a $x)) (make (ok))) (go) (b 1)", "(b 1) (ok)")
    r.expect("(await (take (go)) (absent (a $x)) (make (ok))) (go) (a 1)",
             "(a 1) (await (x. (clauses (take (go)) (absent (a x)) (make (ok))))) (go)")
    loose = "(await (clauses (take (water)) (make (tea $u)))) (water)"
    r.expect(loose, "(await (clauses (take (water)) (make (tea ?0)))) (water)")
    r.expect(f"{loose} (p $u) (transform fill (take (p green)))", "(tea green)")
    # A cached closed copy must not activate the unfilled occurrence.
    r.expect(f"{loose} (await (take (water)) (make (tea green))) (water)",
             "(await (clauses (take (water)) (make (tea ?0)))) (tea green) (water)")


def quotation(r):
    r.expect("""(normal-cancel (@ (* $x)) $x) (normal-cancel (* (@ $x)) $x)
       (transform u (take (m (x. (@ (@apply $f x))))) (make (got (@apply $f 7))))
       (m (y. (z y)))""", "(got (* (z 7)))")
    r.expect("(transform u (take (m (@ (k $x)))) (make (out $x))) (m (k a))", "(m (k a))")
    r.expect("(transform u (take (m (@ (k $x)))) (make (out $x))) (m (@ (k a)))", "(out a)")
    r.expect("(transform u (take (m (@ $x)) (p $x)) (make (out $x))) (m a) (p (* a))", "(out (* a))")
    r.expect("(transform u (take (m (@ $x)) (p $x)) (make (out $x))) (m a) (p a)", "(m a) (p a)")
    r.expect("(transform u (take (@ $x)) (make (got $x))) (a) (halt (got (* (a))))", "(got (* (a)))")
    r.expect("(await (take (m (* $x))) (make (got $x))) (m 9)", "(got (@ 9))")
    r.expect("(m (x. (@ (* x)))) (transform u (take (m (v. v))) (make (ok)))", "(ok)")
    # Resolve a cancellation in an integer operand, including each
    # position of an authored sum. A received expression is still data.
    for source in ("await", "transform compare"):
        for operand, limit in (("(* $n)", 4), ("(+ (* $n) 1)", 5), ("(+ 1 (* $n))", 5)):
            action = f"({source} (take (a $n)) (check (< {operand} {limit})) (make (good)))"
            r.expect(f"{action} (a (@ 3))", "(good)")
            refused = r.run(f"{action} (a (@ 4))")
            assert len(refused) == 1 and "(a (@ 4))" in refused[0], refused
        r.expect(f"({source} (take (a $n)) (check (< $n 4)) (make (good))) (a (+ 1 2))",
                 "(a (+ 1 2))" if source.startswith("transform") else
                 "(a (+ 1 2)) (await (n. (clauses (take (a n)) (check (< n 4)) (make (good)))))")
    r.expect("(transform test (take (m (x. (@apply $f x)))) (check (< (@apply $f 2) 3)) (make (good))) (m (x. x))",
             "(good)")
    # A variable in head position reads ordinary pairs only. Neither
    # a read, a tell nor a check can turn a number into a pair.
    for head, undo in (("@", "*"), ("*", "@")):
        for extra in ("", "(read (op $h))", f"(tell (= $h {head}))", f"(check (= $h {head}))"):
            action = f"(transform test (take (val ($h $x))) {extra} (make (got $h $x)))"
            for step in ("one", "bag", "maximal", "round", "synchronous", "every", "unique"):
                r.expect(f"(op {head}) (val 7) {action}", f"(op {head}) (val 7)", step=step)
            r.expect(f"(op {head}) (val ({head} (cup a))) {action}",
                     f"(op {head}) (val ({head} (cup a)))")
        r.expect(f"(val 7) (transform see (take (val ({head} $x))) (make (out $x)))", f"(out ({undo} 7))")
        r.expect(f"(val ({head} (cup a))) (transform see (take (val ({head} ($h $x)))) (make (out $h $x)))",
                 "(out cup a)")
        r.expect(f"(op {head}) (transform pair (take (op $h)) (make ($h ({undo} a))))",
                 f"(\\{head} ({undo} a))")
        r.expect(f"(\\{head} ({undo} a)) (transform see (take ($h $x)) (make (out $h $x)))",
                 f"(out {head} ({undo} a))")
        # Receiving an ordinary name cannot manufacture a special
        # operation inside a transform being made.
        r.expect(f"(op {head}) (val 7) (transform send (take (op $h)) "
                 "(make (await (take (val ($h $x))) (make (ok $x)))))",
                 f"(await (x. (clauses (take (val (\\{head} x))) (make (ok x))))) (val 7)")
    r.expect("(val (cup a)) (transform see (take (val ($h $x))) (make (out $h $x)))", "(out cup a)")
    r.expect("(val (* 2 3)) (transform see (take (val ($h $x $y))) (make (out $h $x $y)))", "(out * 2 3)")
    r.expect("(context box 0) (rewrite u (a (@ $x)) ~> (ok $x)) (box (a 7))", "(box (ok (* 7)))")
    code = "(x. (~> (a (@ x)) (ok x)))"
    r.expect(f"(context box 0) {code} (box (a 7))", f"(box (ok (* 7))) {code}")
    # Independent normal form for a unary word is its signed exponent.
    rng = random.Random(72)
    def wrap(seq, x):
        for op in seq:
            x = f"({op} {x})"
        return x
    for _ in range(32):
        p, q = (rng.choices("@*", k=rng.randrange(1, 14)) for _ in range(2))
        d = q.count("@") - q.count("*") - p.count("@") + p.count("*")
        expected = wrap(("@" if d >= 0 else "*") * abs(d), "(a)")
        r.expect(f"(m {wrap(q, '(a)')}) (transform test (take (m {wrap(p, '$x')})) (make (got $x)))",
                 f"(got {expected})")


def rewrites(r):
    code = "(x. (~> (a x) (b x)))"
    r.expect(f"{code} (a 7) (a 8)", f"(b 7) (b 8) {code}")
    r.expect(f"(@ {code}) (a 7)", f"(@ {code}) (a 7)")
    r.expect(f"(transform clear (take {code})) {code} (a 7)", "(a 7)", "(b 7)")
    r.expect(f"{code} (box (a 7))", f"(box (a 7)) {code}")
    r.expect(f"(context box 0) {code} (box (a 7)) (transform clear (take {code}))",
             "(box (a 7))", "(box (b 7))")
    # The first branch makes a contextual rewrite, the other does not.
    # Visits to the latter must not see the former's cached action.
    go = f"(context box 0) (go) (box (a 7)) (transform go (take (go)) (make {code}))"
    r.expect(go + " (transform decline (take (go)))", "(box (a 7))", f"(box (b 7)) {code}")
    r.expect(go + " (rewrite finish (b 7) ~> (done))", f"(box (done)) {code}")
    r.expect("(await (take (go $v)) (make (x. (~> (a x) (b x $v))))) (go x) (a 7) (a 8)",
             "(b 7 x) (b 8 x) (x_1. (~> (a x_1) (b x_1 x)))")
    # A quoted rewrite travels before it starts to act.
    r.expect(f"(send (@ {code})) (a 7) (await (take (send $x)) (make (* $x)))",
             f"(b 7) {code}")


def weakening(r):
    def bind(names, body):
        for name in reversed(names):
            body = f"({name}. {body})"
        return body

    # Compare every nonempty thinning and permutation through rank four
    # against membership of the referenced slot, below another binder.
    for width in range(1, 5):
        names = "abcd"[:width]
        for length in range(1, width + 1):
            for spine in permutations(names, length):
                pattern = bind(names, f"(@apply $p {' '.join(spine)})")
                for slot in names:
                    value = bind(names, f"(nested (m. (pair m {slot})))")
                    source = f"""(transform fit (take (test {pattern})) (make (fits)))
                       (transform miss (take (test $x)) (absent (test {pattern})) (make (miss)))
                       (test {value})"""
                    answer = "(outcome (fits))" if slot in spine else "(outcome (miss))"
                    assert r.run(source, native=len(r.command) > 1) == [answer], (spine, slot)


def applications(r):
    # The complement of a pattern respects the same dependency list as
    # its positive matcher. A deeper binder can shadow the omitted slot.
    for body, uses in [("x", True), ("(q x)", True), ("(q (z. x))", True),
                       ("(h e x)", True), ("a", False), ("e", False), ("(q (x. x))", False)]:
        r.expect(f"""(transform fits (take (call (e. (new (x. (@apply $p e)))))) (make (fits)))
                     (transform miss (take (call $subject))
                       (absent (call (e. (new (x. (@apply $p e)))))) (make (miss)))
                     (call (e. (new (x. {body}))))""", "(miss)" if uses else "(fits)")
    # A quoted continuation in a sibling field cannot give p access to
    # y. With x instead, absence must fail and leave the input untouched.
    miss = """(transform miss (take (test $k $t))
              (absent (test $k (x. (y. (@apply $p x))))) (make (miss)))"""
    for mode in ("fast", "checked", "reference"):
        for op in ("@", "*"):
            for slot in ("x", "y"):
                row = f"(test ({op} resume) (x. (y. (data {slot}))))"
                r.expect(f"{miss} {row}", "(miss)" if slot == "y" else row, shortcuts=mode,
                         native=len(r.command) > 1)
    # Beta reduction can reveal the inverse, the declaration itself, or
    # a duplicate in a set. No spelling can determine the answer early.
    r.expect("(msg 3) (transform t (take (msg (* (@apply (x. (@ 3)) 1)))) (make (good)))", "(good)")
    r.expect("(msg 4) (transform t (take (msg (* (@apply (x. (@ 3)) 1)))) (make (good)))", "(msg 4)")
    r.expect("(msg (x. (* (@apply (y. (@ y)) x)))) (await (take (msg (z. z))) (make (good)))", "(good)")
    r.expect("(space set) (m (x. (* (@apply (y. (@ y)) x)))) (m (z. z))", "(m (z. z))")
    receiver = "(await (take (msg x)) (make (good)))"
    r.expect(f"(@apply (x. {receiver}) 3) (msg 3)", "(good)")
    r.expect(f"(* (@apply (x. (@ {receiver})) 3)) (msg 3)", "(good)")
    r.expect(f"(@apply (x. (@ {receiver})) 3) (msg 3)", "(@ (await (take (msg 3)) (make (good)))) (msg 3)")
    for op, value in [("=", 3), ("/=", 4)]:
        question = f"(transform t (take (h $h) (msg $x)) (check ({op} (* (@apply $h 1)) $x)) (make (good)))"
        for x in (3, 4):
            r.expect(f"(h (x. (@ 3))) (msg {x}) {question}",
                     "(good)" if x == value else f"(h (x. (@ 3))) (msg {x})")
    for when in ("before-tells", "after-tells"):
        for constraints in ("(= (f $h) (f @))", "(= $h $y) (= (f $y) (f @))"):
            r.expect(f"(ask {when}) (msg 3) (transform t (take (msg ($h (* $x)))) "
                     f"(tell {constraints}) (make (good $x)))", "(msg 3)")


def sequences(r):
    for head in ("await", "whenever"):
        for suffix in ("", " (make b)", " (read c) (make b) (make b)"):
            r.expect(f"(@ ({head} (take a){suffix})) (transform inspect "
                     f"(take (@ ({head} (take a) (@rest $cs)))) (make (tail $cs)))",
                     f"(tail (clauses{suffix}))")
        r.expect(f"(@ ({head} (take a))) (transform wrong "
                 f"(take (@ ({head} (take b) (@rest $cs)))) (make (tail $cs)))",
                 f"(@ ({head} (take a)))")
    r.expect("(@ (await (take a) (read c) (make b) (make b))) (a) c "
             "(transform arm (take (@ (await (take a) (@rest $cs)))) "
             "(make (await (take (a)) (@rest $cs))))", "b b c")
    r.expect("(@ (await (x. (clauses (take (msg x)) (make (ok x)))))) (msg 5) "
             "(transform arm (take (@ (await (x. (clauses (take (msg x)) (@rest (@apply $cs x))))))) "
             "(make (await (y. (clauses (take (msg y)) (@rest (@apply $cs y)))))))", "(ok 5)")
    receiver = "(await (take (msg $x)) (make (ok $x)))"
    r.expect(receiver + " (transform inspect (take (await (y. (clauses (take (msg y)) "
             "(@rest (@apply $cs y)))))) (make (tail (@apply $cs 7))))", "(tail (clauses (make (ok 7))))")
    # The suffix refers to the receiver's binder. It cannot escape.
    r.expect(receiver + " (transform inspect (take (await (y. (clauses (take (msg y)) "
             "(@rest $cs))))) (make (tail $cs)))", "(await (x. (clauses (take (msg x)) (make (ok x)))))")
    program = (Path(__file__).resolve().parents[2] / "examples/ordered_receivers.tcalc").read_text()
    program = program.replace("(step one)", "")
    for winner, other in (("a", "b"), ("b", "a")):
        request = program.replace("(first a)", f"(first {winner})")
        for step in ("one", "bag", "maximal", "round", "synchronous"):
            r.expect(request, f"(await (take (token)) (make (won {other}))) (won {winner})", step=step)
    blocked = program.replace("(take (token)) (make (won a))", "(take (missing)) (make (won a))")
    [outcome] = r.run(blocked)
    assert "(token)" in outcome and "(job b (@" in outcome and "(finished)" in outcome, outcome
    r.expect("(token) (await (take (token)) (make (won a))) (await (take (token)) (make (won b)))",
             "(await (take (token)) (make (won b))) (won a)", "(await (take (token)) (make (won a))) (won b)")


def definitions(r):
    scope = """(result-sort A T) (result-sort F T) (congruence F 0 T)
        (result-sort "~>" E) (congruence "~>" 0 T) (congruence "~>" 1 T)
        (result-sort Eq E) (congruence Eq 0 T) (congruence Eq 1 T)
        (equation e (at E (Eq $a $b) = ("~>" $a $b)))"""
    for sig in ("", "(object-signature)"):
        quoted = '(@ (Eq (F (A)) (A)))'
        r.expect(f"{scope} {sig} {quoted} (F (A))", f"{quoted} (F (A))")
    for op in ('"~>"', 'Eq'):
        decl = f"(x. ({op} (F x) x))"
        r.expect(f"{scope} {decl} (F (A))", f"(A) {decl}")
        r.expect(f"{scope} {decl} (A)", f"(A) {decl}")
        r.proof(f"{scope} {decl} (prove T (F (A)) ~> (A))", "proved")
        r.proof(f"{scope} {decl} (prove T (A) ~> (F (A)))", "refused")
    for typed in ("", "(object-signature)"):
        r.proof(f"{scope} {typed} (@apply (x. (Eq (F x) x)) (A)) (prove T (F (A)) ~> (A))", "proved")
        # Formation precedes beta reduction even when the operand is
        # erased. A partial signature can disprove a declared sort
        # mismatch, but cannot disprove an unknown constructor.
        erased = f"{scope} {typed} (result-sort V U) (@apply (x. (Eq (F (A)) (A)))"
        for arg, verdict in (("(F (A))", "proved"), ("(F (V))", "refused"),
                             ("(Bad)", "refused" if typed else "unfinished")):
            r.proof(f"{erased} {arg}) (prove T (F (A)) ~> (A))", verdict)
    # No equation or fixed rewrite exists yet. The declared domains
    # already constrain a term erased on the way to a stored rewrite.
    code = '("~>" (A) (B))'
    signature = """(result-sort A T) (result-sort B T) (result-sort F T)
        (congruence F 0 T) (result-sort V U) (result-sort "~>" Code)
        (congruence "~>" 0 T) (congruence "~>" 1 T)"""
    for typed in ("", "(object-signature)"):
        sig = f"{signature} {typed}"
        for arg, good in (("(F (A))", True), ("(F (V))", False)):
            declaration = f"(@apply (x. {code}) {arg})"
            value = f"(@apply (x. (A)) {arg})"
            r.proof(f"{sig} {declaration} (prove T (A) ~> (B))", "proved" if good else "refused")
            r.expect(f"{sig} (go) (transform t (take (go)) (make {declaration})) (A)",
                     f"{code} (B)" if good else "(A) (go)")
            r.expect(f"{sig} (go) (transform t (take (go)) (make {value})) {code}",
                     f"{code} (B)" if good else f"{code} (go)")
            for text, expected in ((f"{code} {value}", f"{code} (B)"),
                                   (f"{code} (note {value})", f"{code} (note (A))"),
                                   (f"(y. {declaration}) (A)", f"(B) (y. {code})")):
                if good:
                    r.expect(f"{sig} {text}", expected)
                else:
                    r.unfinished_input(f"{sig} {text}")
    # Two distinct definitions of the same constructor do not justify
    # choosing either reading, whatever representative the search sees.
    defs = """(result-sort "a" "T") (result-sort "b" "T") (result-sort "c" "T")
        (result-sort "Alias" "Code") (result-sort "~>" "Code")
        (congruence "~>" 0 "T") (congruence "~>" 1 "T") (object-signature)
        (equation "B" (at "Code" ("Alias") = ("~>" ("a") ("b"))))"""
    more = '(equation "C" (at "Code" ("Alias") = ("~>" ("a") ("c"))))'
    r.expect(defs + ' ("Alias") ("a")', '("Alias") ("b")')
    for atom in ('("Alias")', '("~>" ("a") ("c"))'):
        r.expect(f'{defs} {more} {atom} ("a")', '("Alias") ("a")')
        for side in ('b', 'c'):
            r.proof(f'{defs} {more} {atom} (prove "T" ("a") ~> ("{side}"))', "refused")
    r.expect(f'{defs} {more} ("Alias") ("a") (go) (transform ok (take (go)) (make (done)))',
             '("Alias") ("a") (done)')


def growth(r):
    rng = random.Random(5507)
    for _ in range(24):
        # One token per position enforces the same linear use outside.
        n = rng.randint(1, 5)
        inputs = [rng.randrange(3) for _ in range(n)]
        data = " ".join(f"(s {i})" for i in inputs)
        actions = [f"(take (s {i})) (make (v {rng.randrange(5)}))" for i in inputs]
        fixed = " ".join(f"(transform r{j} (take (token {j})) {a}) (token {j})" for j, a in enumerate(actions))
        inside = " ".join(f"(await {a})" for a in actions)
        reference = r.run(f"{fixed} {data}", shortcuts="reference")
        actual = r.run(f"{inside} {data}")
        assert actual and sorted(actual) == sorted(reference), (actions, data, reference, actual)
    # A new subscriber needs a different domain at the same head.
    # Putting it beside the space from the start is an independent check.
    common = "(item 1 a first) (item 2 a no) (item 2 b yes) (transform fixed (take (item 1 a $x)) (make (old $x)))"
    add = "(go 2) (transform add (take (go $u)) (make (await (take (item $u b $p)) (make (hit $p)))))"
    fixed = "(transform hit (take (item 2 b $p)) (make (hit $p)))"
    reference = r.run(common + fixed, shortcuts="reference")
    assert reference == ["(outcome (hit yes) (item 2 a no) (old first))"]
    for mode in ("fast", "checked", "reference"):
        assert r.run(common + add, shortcuts=mode) == reference
    r.expect("""(whenever (take (msg $x)) (make (got $x))) (msg a) (msg b)
      (transform delete (take (whenever $t)) (make (gone)))""",
      "(gone) (got a) (got b)", "(gone) (got a) (msg b)",
      "(gone) (got b) (msg a)", "(gone) (msg a) (msg b)")
    # Force many growths of every appendable array. The fixed prefix
    # contains guards and the first late arrival contains the first binder.
    count = 80
    later = " ".join(f"(await (take (s {i})) (check (= {i} {i})) (make (s {i+1})))" for i in range(count))
    start = "(transform first (take (go)) (check (= 1 1)) (make (s 0) " + later + ")) (go)"
    fixed = " ".join(f"(transform r{i} (take (s {i})) (check (= {i} {i})) (make (s {i+1})))" for i in range(count))
    assert r.run(start) == r.run(f"(s 0) {fixed}", shortcuts="reference") == [f"(outcome (s {count}))"]
    r.expect("""(transform first (take (go)) (make (await
      (take (fn (x. (@apply $f x)))) (make (@apply $f a)))))
      (go) (fn (k. (answer k)))""", "(answer a)")
    # A read-only prefix is not a license to stay in the growing-set evaluator.
    delayed = "(space set) (seed) (water) (transform i (read (seed)) (make (await (take (water)) (make (tea)))))"
    r.expect(delayed, "(await (take (water)) (make (tea))) (seed) (tea)", step="every")
    for mode in ("checked", "reference"):
        end = r.run(start, observe="final", shortcuts=mode)
        assert end == [f"(state (s {count}))"], end

    # One new program per step, with the old ones gone. Compare against
    # a fixed receiver and against rebuilding every plan at each arrival.
    n = 64
    depth = "(s " * n + "z" + ")" * n
    seed = f"(left {depth}) (tick z)"
    send = "(take (left (s $n)) (tick $k)) (make (left $n) (msg $k))"
    receive = "(take (msg $k)) (make (tick (s $k)))"
    chain = f"{seed} (transform next {send} (make (await {receive})))"
    fixed = f"{seed} (transform next {send}) (transform back {receive})"
    expected = [f"(outcome (left z) (tick {depth}))"]
    assert r.run(fixed, shortcuts="reference") == expected
    for mode in ("fast", "checked", "reference"):
        assert r.run(chain, shortcuts=mode) == expected

    # Install twelve rules, consume them all, then bring back the last
    # and two copies of the first. The live space has only six atoms.
    code = [f"(await (take (never {i})) (make (hit {i})))" for i in range(12)]
    pool = " ".join(code)
    again = f"""(seed) {pool}
      (transform prune (take (seed) {pool}) (make (spawn)))
      (transform spawn (take (spawn))
        (make {code[-1]} {code[0]} {code[0]} (never 0) (never 0) (never 11)))"""
    for step in ("one", "bag", "maximal", "round", "synchronous", "every", "unique"):
        expected = r.run(again, step=step, shortcuts="reference")
        if step not in ("every", "unique"):
            assert expected == ["(outcome (hit 0) (hit 0) (hit 11))"]
        for mode in ("fast", "checked"):
            assert r.run(again, step=step, shortcuts=mode) == expected

    # Reactivate competing receivers in reverse registration order.
    # One message can satisfy just one occurrence, even for equal code.
    for guard in ("", " (check (= 1 1))", " (absent (stop))"):
        codes = [f"(await (take (mail)){guard} (make (hit {i})))" for i in range(12)]
        pool = " ".join(codes)
        for last in (0, 11):
            race = f"""(seed) {pool}
              (transform prune (take (seed) {pool}) (make (spawn)))
              (transform spawn (take (spawn)) (make {codes[last]} {codes[0]} (mail)))"""
            reference = r.run(race, shortcuts="reference")
            possible = {f"(outcome {codes[0]} (hit {last}))", f"(outcome {codes[last]} (hit 0))"}
            assert len(reference) == len(possible) and set(reference) == possible, reference
            for mode in ("fast", "checked"):
                assert r.run(race, shortcuts=mode) == reference

    # Only the code present on this branch can act. Its check observes
    # the whole state, even when it runs before the self probe.
    forks = """(seed) (mail)
      (transform yes (take (seed)) (make (await (take (mail)) (make (answer)))))
      (transform no (take (seed)) (make (hold) (await (take (mail))
        (absent (hold)) (make (wrong)))))"""
    reference = r.run(forks, shortcuts="reference")
    assert len(reference) == 2 and "(outcome (answer))" in reference, reference
    assert any("(hold)" in out and "(mail)" in out and "(await " in out for out in reference)
    for mode in ("fast", "checked"):
        assert r.run(forks, shortcuts=mode) == reference


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--standalone", action="store_true")
    args = parser.parse_args()
    reader = Reader(args.binary, args.work, args.standalone)
    for check in (actions, regions, members, names, mobility, quotation, weakening, applications, rewrites,
                  sequences, definitions, growth):
        check(reader)
        print(f"{check.__name__} passed ({reader.runs} runs so far)")


if __name__ == "__main__":
    main()
