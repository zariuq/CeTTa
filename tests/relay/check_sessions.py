"""Compare live, atomic offers with a sequential interpreter of finite requests."""
from itertools import product
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]

SETUP = """
!(import! &self lists (cons nil))
!(import! &self effects (AskFor Choose Fail Program Return))
!(import! &self session)
!(import! &self session (Access look spend))
!(import! &self hedberg (Found))
!(import! &self policy)
!(import! &self policy (decide pass veto Vote))
(= (station $client $choices)
   (let* (($Q (quote (Access Nat))) ($gates (quote (nil (Pi s Nat Vote))))
          ($ok (quote (fn x (Id Vote (Ref decide Nat x $gates) pass)))))
      (case (policy:audit $Q Nat $gates $client)
        (((Found $t $proof) (quote (Session Nat (fn i Vote) Nat $ok $choices $client $proof)))
         ($bad $bad)))))
(= (plans $session $facts)
   (let* (($w (world:new $facts))
          ($g (session:grant $w task $session)))
      (if (== $g NoListedPath) NoListedPath
         (case (propose $g)
           ((no-match no-match)
            ($options (let* (($items (cdr-atom $options)) ($v (superpose $items))) (preview $v))))))))
"""


def nat(n):
    return "(succ " * n + "zero" + ")" * n


def options(menu):
    rows = "(nil Vote)"
    for answer in reversed(menu):
        rows = f"(cons Vote {answer} {rows})"
    return f"(fn k {rows})"


REPLY = "(Access Nat) (fn q Vote) Nat"
CLIENT = f"(Program {REPLY})"


def emit(p):
    if isinstance(p, int):
        return f"(Return {REPLY} {nat(p)})"
    if p is None:
        return f"(Fail {REPLY})"
    tag, *items = p
    if tag == "choose":
        return f"(Choose {REPLY} {emit(items[0])} {emit(items[1])})"
    key, yes, no = items
    if yes == no:
        next_term = emit(yes)
    else:
        next_term = (f"(IndG Vote (Params) (fn answer {CLIENT}) "
                     f"(Cases (Case pass {emit(yes)}) (Case veto {emit(no)})) (Indices) v)")
    return f"(AskFor {REPLY} ({tag} Nat {nat(key)}) (fn v {next_term}))"


def answers(p, stock, menu):
    # A missing reply makes the path unavailable, but does not renumber
    # later alternatives. No table of read and take demands is built here.
    if isinstance(p, int):
        yield p, stock
    elif p is None:
        return
    elif p[0] == "choose":
        for child in p[1:]:
            yield from answers(child, stock, menu)
    else:
        mode, k, yes, no = p
        for vote in menu:
            child = yes if vote == "pass" else no
            key = k, vote
            if stock is None or key not in stock:
                yield from answers(child, None, menu)
            else:
                remaining = list(stock)
                if mode == "spend":
                    remaining.remove(key)
                yield from answers(child, remaining, menu)

def fact(key):
    k, vote = key
    return f"(Reply task {nat(k)} {vote})"


def dialogue(r, p, menu, stocks):
    base = SETUP + f"!(bind! &p (station (quote {emit(p)}) (quote {options(menu)})))\n"
    expected, queries = [], []
    for stock in stocks:
        rows = list(answers(p, stock, menu))
        visible = [f"(Observed (Returned task {i} {nat(x)}))"
                   for i, (x, rest) in enumerate(rows) if rest is not None]
        expected.append(visible or ("no-match" if rows else "NoListedPath"))
        state = " ".join(map(fact, stock))
        queries.append(f"!(plans &p (quote ((Start task) {state})))")
    r.check(base + "\n".join(queries), *expected, args=("--quiet",))


def imports(r):
    # Both the path-only reader and older clients see one declaration.
    libraries = ("(import! &self trail)", "(import! &self occurs (first-at Occurs position-of))",
                 "(import! &self lists (cons nil))", "(import! &self empty (Void))",
                 "(import! &self hedberg)", "(import! &self direction (Direction Left))",
                 "(import! &self adaptive)")
    for order in (libraries, reversed(libraries)):
        prefix = "".join(f"!{line}\n" for line in order)
        r.check(prefix + """
!(type:infer Left)
!(type:infer Void)
!(type:check (first-at Nat zero (nil Nat)) (Occurs Nat zero (cons Nat zero (nil Nat))))
!(map-atom (quote (Direction Void Occurs position-of)) $x
     (size-atom (collapse (match &self (: $x $t) $t))))
""", "(Typed direction::Direction)", "(Typed (Sort 0))",
                "(Checked (occurs::Occurs Nat zero (lists::cons Nat zero (lists::nil Nat))))",
                "(1 1 1 1)", args=("--quiet",))


def sessions(r):
    imports(r)
    examples(r)
    revised(r)
    reduced(r)
    reuse(r)
    votes = "pass", "veto"
    stocks = [[(0, v) for v, n in zip(votes, ns) for _ in range(n)]
              for ns in product(range(3), repeat=2)]
    for first, last in product(("look", "spend"), repeat=2):
        second = last, 0, 0, 1
        dialogue(r, (first, 0, second, second), votes, stocks)
    # A branch skips the second key. A failure is not a successful return.
    choices = (("spend", 0, 0, ("spend", 1, 1, None)),
               ("look", 1, ("choose", 1, 1), ("spend", 0, 2, 0)))
    for p in choices:
        for i in range(2):
            dialogue(r, p, votes,
                     [[k for k, live in zip(product(range(2), votes), flags) if live]
                      for flags in product(range(2), repeat=4) if flags[0] == i])
    dialogue(r, ("look", 0, 1, 0), ("pass", "pass"), [[], [(0, "pass")]])
    dialogue(r, ("look", 0, 0, 1), (), [[], [(0, "pass")]])
    dialogue(r, ("choose", 0, None), (), [[]])
    dialogue(r, None, votes, [[]])


def examples(r):
    r.check((ROOT / "examples/relay/second_opinion.metta").read_text(),
            "hedberg::Excluded",
            "((transform route-0 (take (Start task) (Reply task zero policy::pass)) (read) "
            "(make (Returned task 0 use-first))) "
            "(transform route-1 (take (Start task) (Reply task zero policy::veto) (Reply task (succ zero) policy::pass)) "
            "(read) (make (Returned task 1 use-other))) "
            "(transform route-2 (take (Start task) (Reply task zero policy::veto) (Reply task (succ zero) policy::veto)) "
            "(read) (make (Returned task 2 wait-here))))",
            "no-match", "((Start task) (Reply task zero policy::veto))",
            "(Committed ((Reply task (succ zero) policy::pass)))", "(Observed (Returned task 1 use-other))",
            "revoked", "revoked", "((Start task) (Reply task zero policy::veto) (Reply task (succ zero) policy::pass))",
            "unauthorized", "(Committed (Observed (Returned task 1 use-other)))",
            "((Returned task 1 use-other))",
            "(Question (session::spend Nat zero) (Menu policy::Vote (lists::cons policy::Vote policy::pass (lists::cons policy::Vote policy::veto (lists::nil policy::Vote)))))",
            "use-first",
            "(Question (session::spend Nat (succ zero)) (Menu policy::Vote (lists::cons policy::Vote policy::pass (lists::cons policy::Vote policy::veto (lists::nil policy::Vote)))))",
            "use-other", "wait-here", "(Outside decision)",
            "(Committed (Observed (Returned task selected use-other)))", "no-match", args=("--quiet",))
    r.check((ROOT / "examples/relay/checked_measurement.metta").read_text(),
            "Typed",
            "(Transform ((step one) (transform route-0 (take (Start lab) (Reply lab reading "
            "(Pair (succ zero) (Pair zero (Refl (succ zero)))))) "
            "(read (Reply lab ready policy::pass)) (make (Returned lab 0 (succ zero))))) (observe Returned))",
            "(Committed (Observed (Returned lab 0 (succ zero))))",
            "((Reply lab ready policy::pass) (Returned lab 0 (succ zero)))",
            "Rejected", "no-match",
            "((Start lab) (Reply lab ready policy::pass) (Reply lab reading (Pair zero (Pair zero (Refl zero)))))",
            "(Committed (Observed (Returned lab 0 (Pair (succ zero) (Pair zero (Refl (succ zero)))))))",
            "Checked", args=("--quiet",))

    # A proposal is not permission. A change to the checked signature
    # or the message bag between selection and publication is visible.
    ready = ["(Start task)", "(Reply task zero pass)"]
    code = SETUP + f"""
!(bind! &p (station (quote {emit(("spend", 0, 0, 1))}) (quote {options(("pass", "veto"))})))
!(bind! &w (world:new (quote ({" ".join(ready)}))))
!(bind! &g (session:grant &w task &p))
!(bind! &t (let (Offers $one) (propose &g) $one))
"""
    r.check(code + """
!(add-atom &self (: later-note (Definition Nat zero)))
!(commit &g &t)
!(world:facts &w)
""", "changed-theory", "((Start task) (Reply task zero policy::pass))", args=("--quiet",))
    r.check(code + """
!(bind! &other (world:grant &w (quote (Rule (take (Reply task zero pass)) (Different)))))
!(commit &other (propose &other))
!(commit &g &t)
!(world:facts &w)
""", "(Committed ((Different)))", "stale", "((Start task) (Different))", args=("--quiet",))

    r.check((ROOT / "examples/relay/two_grounds.metta").read_text(),
            "policy::pass", "policy::pass", "zero", "(succ zero)", "zero", "zero", "Checked", args=("--quiet",))

PROJECT = """
!(import! &self outcome)
!(import! &self frontier)
(= (num-replies $facts $n $v)
   (size-atom (filter-atom $facts $entry (== $entry (quote (Reply task $n $v))))))
(= (project $facts)
   (let ((Returned task outcome $answer))
     (filter-atom $facts $entry (== (car-atom $entry) Returned))
     (Outcome $answer
       (num-replies $facts zero pass) (num-replies $facts zero veto)
       (num-replies $facts (succ zero) pass) (num-replies $facts (succ zero) veto))))
(= (summarize $session $facts)
   (case (outcome:compile task $session)
     (((Requires $premise (Transform $body $projection))
       (let* (($w (world:new $facts))
              ($g (world:grant $w (quote (Requires $premise (Transform $body (observe Reply Returned)))))))
          (case (propose $g)
            ((no-match no-match)
             ($offered (let* (($items (cdr-atom $offered)) ($p (superpose $items))
                              ($view (preview $p)))
                            (project (cdr-atom $view))))))))
      ($bad $bad))))
"""


def measures(r, program, menu, stocks):
    text = SETUP + PROJECT + f"!(bind! &p (station (quote {emit(program)}) (quote {options(menu)})))\n"
    expected = []
    for stock in stocks:
        rows = list(answers(program, stock, menu))
        visible = set()
        for value, rest in rows:
            if rest is not None:
                count = [rest.count(x) for x in product(range(2), ("pass", "veto"))]
                visible.add(f"(Outcome {nat(value)} {' '.join(map(str, count))})")
        expected.append(sorted(visible) or ("no-match" if rows else "NoListedPath"))
        state = " ".join(map(fact, stock))
        text += f"!(summarize &p (quote ((Start task) {state})))\n"
    for compiler in ("outcome", "frontier"):
        source = text.replace("outcome:compile", f"{compiler}:compile")
        r.check(source, *expected, args=("--quiet",))


def reduced(r):
    votes = "pass", "veto"
    stocks = [[(0, v) for v, n in zip(votes, ns) for _ in range(n)]
              for ns in product(range(3), repeat=2)]
    for mode in ("look", "spend"):
        weak = (mode, 0, 0, 0)
        measures(r, ("choose", weak, 0), votes, stocks)
        measures(r, ("choose", 0, weak), votes, stocks)
    measures(r, ("choose", ("spend", 0, 0, 1),
                 ("spend", 0, ("spend", 0, 0, 1), 0)), votes, stocks)
    measures(r, ("choose", 0, 1), (), [[]])
    measures(r, ("look", 0, 1, None), ("pass", "pass"), stocks)


def revised(r):
    # Execute the example with file-relative module resolution.
    run = subprocess.run([r.binary, "--lang", "relay", "--quiet",
                          str(ROOT / "examples/relay/reply_revision.metta")],
                         capture_output=True, text=True, timeout=30, check=True)
    expected = ["(BadReply type-mismatch)", "(Waiting 1)", "False", "use-other",
                "ChangedReply", "(Waiting 1)", "wait-here"]
    if run.stdout.splitlines() != [f"[{value}]" for value in expected]:
        raise AssertionError((run.stdout, run.stderr))
    r.count += len(expected)
    r.check("""
!(include "examples/relay/open_measurement.metta")
!(import! &self direction (Left))
!(import! &self depth (Depth))
!(import! &self session)
!(import! &self trail)
!(import! &self frontier)
!(session:compile trial (survey))
!(frontier:compile trial (survey))
!(let (SelectedPath (Pair $events (Pair (Pair $n $k) $proof)) $claim)
     (trail:plan (session:with-reasons (survey)) &sample)
     (car-atom (type:check $proof (Depth $n $k))))
!(trail:advance &c (quote (Give zero $reason)))
!(trail:advance &c (quote (Give True (Pair zero (Refl True)))))
!(let (Complete $path $qs $r) (trail:finish (trail:replay &m (survey) &old-trail)) (== $path &sample))
!(let (Stopped $why $cut $more) &shifted (== (trail:history $cut) (trail:history &later)))
!(let (History $xs) &old-trail
   (let (Stopped $why $cut $more) (trail:replay &m (survey) (quote (History (Left)))) $why))
!(trail:replay &m (survey) (quote (History ($bad))))
!(let (History ((Used $q1 $v1 $e1) (Used $q2 $v2 $e2))) &old-trail
    (let $whole (trail:resume &c (quote ((Give $v1 $e1) (Give $v2 $e2))))
         (== (trail:history $whole) &old-trail)))
!(let (TrailCursor $m $s $p ((Used $q2 $v2 $e2) $rest)) &final
   (trail:finish (quote (TrailCursor $m $s $p ((Used bogus $v2 $e2) $rest)))))
""", "(Outside menu)", "(Outside menu)", "Checked", "(Outside reply)",
            "(BadReply type-mismatch)", "True", "True", "ChangedProgram",
            "(Outside history)", "True", "ChangedHistory", args=("--quiet",))


def reuse(r):
    r.check("""
!(import! &self relay (first))
!(import! &self lists (cons nil))
!(import-as! &self mathematics math)
!(import! &self effects (Return))
!(import! &self session (Access))
!(import! &self frontier)
!(import! &self policy (pass Vote))
(= (old-document $tail)
   (let* (($defs (filter-atom (cdr-atom (type:declarations)) (: $label $body) (not (== $label Nat))))
          ($reverse (foldl-atom $defs () $acc $e (cons-atom (Record $e) $acc))))
     (cons-atom Source (foldl-atom $reverse $tail $a $r (cons-atom $r $a)))))
!(== (math:document ()) (old-document ()))
!(== (math:document ((Record first) (Record next))) (old-document ((Record first) (Record next))))
!(bind! &trial (quote (Session Nat (fn i Vote) Nat (fn n (Id Nat n zero))
     (fn key (cons Vote pass (nil Vote)))
     (Return (Access Nat) (fn v Vote) Nat zero) (Refl zero))))
!(bind! &cache (math:freeze))
!(bind! &request (frontier:compile-in &cache task &trial))
!(== &request (frontier:compile task &trial))
!(bind! &w (world:new (quote ((Start task)))))
!(bind! &g (world:grant &w &request))
!(bind! &ticket (let (Offers $p) (propose &g) $p))
!(add-atom &self (not-a-declaration))
!(== &request (frontier:compile-in &cache task &trial))
!(add-atom &self (: mark (Definition Nat zero)))
!(frontier:compile-in &cache task &trial)
!(remove-atom &self (: mark (Definition Nat zero)))
!(== &request (frontier:compile-in &cache task &trial))
!(commit &g &ticket)
!(bind! &new (world:grant &w &request))
!(let (Offers $p) (propose &new) (commit &new $p))
""", "True", "True", "True", "True", "ChangedDeclarations", "True", "changed-theory",
            "(Committed (Observed (Returned task outcome zero)))", args=("--quiet",))
    r.check((ROOT / "examples/relay/open_measurement.metta").read_text(),
            "(DepthReport 7 2)", "Rejected", "Rejected", "(Published 7 2)", "(Remaining 7)",
            "(Question (session::look Instrument size) (Provide (Sigma Nat (Sigma Nat (Id Nat (succ (idx 0)) (idx 1))))))",
            "(Outside position)", "(BadReply endpoints)", "(WaitingForHeight 7)", "BadReply", "True",
            "(AtChange ChangedQuestion 1)", "(Reconsidered 7 2)",
            args=("--quiet",))
