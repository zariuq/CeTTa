"""Suspension is neither failure nor a complete bag. Test the public drivers."""
import argparse
from pathlib import Path
import re
import subprocess


def saved_work(binary):
    """Compare the returned data and checked graph sizes independently of timing."""
    root = Path(__file__).resolve().parents[2] / "benchmarks/relay"
    def run(file, *args):
        trial = subprocess.run([binary, "--quiet", "--lang", "relay", root / file, *map(str, args)],
                               capture_output=True, text=True, timeout=30, check=True)
        if trial.stderr or len(trial.stdout.splitlines()) != 1:
            raise AssertionError(trial)
        return re.sub(r"\(Work [1-9]\d* \(ElapsedNs \d+\)\)", "work", trial.stdout.strip())

    tests = 0
    last_bytes = 0
    for n in (0, 8, 32):
        result = run("reopen.metta", n)
        if result != (f"[(Trial {n} (Initial work) (Repair work) (Fresh work) "
                      f"(Calls (Kept {n}) (New 1)) (SameRecord True) (Occurrences 2) (SameRows True))]"):
            raise AssertionError(result)
        report = run("optional_history.metta", n, "both")
        if report != (f"[(HistoryCost {n} (Plain work) (Recorded work) (Explain work) "
                      f"(SameRows True) (Occurrences 2) (Events {n+5}) "
                      "(Replay (Replayed (Result (succ zero))) (Replayed (Result (succ zero)))))]"):
            raise AssertionError(report)
        actions = run("optional_history.metta", n, "actions")
        events = 2 * n + 2
        usage = re.search(rf"\(HistoryUsage {events} ([1-9]\d*)\)", actions)
        if not usage or int(usage[1]) <= last_bytes:
            raise AssertionError(actions)
        last_bytes = int(usage[1])
        if actions != (f"[(Transactions {n} (Run Checked ((Pulse)) work (HistoryUsage 0 0) Off) "
                       f"(Run Checked ((Pulse)) work {usage[0]} (Events {events} (Ancestors {events}))))]"):
            raise AssertionError(actions)
        compact = run("retained_replies.metta", n)
        sizes = re.fullmatch(
            rf"\[\(Retained {n} \(Bytes \(Full (\d+)\) \(Selected (\d+)\)\) "
            r"\(Build work\) \(Repair work\) \(Projection True\) \(SameRecord True\) \(SameRows True\)\)\]",
            compact)
        if not sizes or (int(sizes[1]) > int(sizes[2])) != (n != 0):
            raise AssertionError(compact)
        tests += 4
    return tests


def direct_example(binary, name, expected, *args):
    """Run the actual client in a fresh session without loading any guest definition."""
    file = Path(__file__).resolve().parents[2] / "examples/relay" / name
    result = subprocess.run([binary, "--quiet", "--lang", "relay", *args, file],
                            capture_output=True, text=True, check=True)
    if result.stderr or result.stdout.splitlines() != expected:
        raise AssertionError((name, expected, result))


def everyday(binary):
    note = Path(__file__).resolve().parents[2] / "examples/relay/math/residues.json"
    direct_example(binary, "everyday.metta", [
        "[(if (visible north) lit dark)]", "[(Residual unknown (type:infer (visible north)))]",
        "[(Page () paused)]", "[lit]", "[dark]",
        "[2]", "[(Sample 2 (LookingFor 5))]", "[True]", "[(size unknown)]",
        "[(Readings True False (7 10 10) 24)]", "[(Summary 3 (8 8 5) 8 True)]", "[yes]",
        r'["{\"modulus\": 3, \"domain\": [0, 1, 2]}\n"]',
    ], "--relay-fs", "note", str(note))


def scoped_demand(binary):
    diagonal = "[(Pair red red), (Pair blue blue)]"
    draws = "[(Pair red red), (Pair red blue), (Pair blue red), (Pair blue blue)]"
    direct_example(binary, "scoped_demand.metta", [
        draws, diagonal, diagonal, "[(Pair 1 3), (Pair 2 4)]",
        "[(Pair 1 3), (Pair 1 4), (Pair 2 3), (Pair 2 4)]",
        "[(Summary held held), (Summary held held)]", "[(Pair (+ 1 2) (+ 1 2))]",
        "[0]", "[1]", "[1]", "[(Pair red red)]", "[1]", "[(Pair red red)]", "[3]", draws,
        "[(AtEntry 1 7)]", "[(AtEntry 0 7)]", "[(AtEntry 0 7)]",
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    tests = saved_work(binary)

    def check(source, expected, *flags, waiting=False, repl=False):
        nonlocal tests
        args = ["--repl"] if repl else ["-e", source]
        result = subprocess.run([binary, "--quiet", "--lang", "relay", *flags, *args],
                                input=f":begin\n{source}\n:end\n:quit\n" if repl else None,
                                text=True, capture_output=True, timeout=15)
        if (result.returncode != int(waiting and not repl) or
                result.stdout.splitlines() != expected or
                ("suspended" in result.stderr) != waiting):
            raise AssertionError((source, expected, result))
        tests += 1

    check("""
!(bind! &hall (world:recorded (quote ((Waiting)))))
!(bind! &watch (world:history &hall usage))
!(world:history (quote forged) usage)
!(== &watch (world:history &hall usage))
!(bind! &g (world:grant &hall (quote (Rule (take (Waiting)) (Arrived)))))
!(world:history &g usage)
!(bind! &before (world:history &hall usage))
!(let (HistoryUsage $old $bytes) &watch
   (let (HistoryUsage $new $more) &before (Compare $old $new (> $more $bytes))))
!(let $_ (world:history &hall) (== &before (world:history &hall usage)))
!(let $copy (world:fork &hall)
   (let (HistoryUsage $events $size) (world:history $copy usage) $events))
""", ["[unauthorized]", "[True]", "[unauthorized]", "[(Compare 1 2 True)]", "[True]", "[1]"])
    pending = "(let 3 (+ $x 1) $x)"
    mixed = f"!(+ 1 2)\n!(amb one one {pending})\n!(+ 4 5)"
    for repl in (False, True):
        check(mixed, ["[3]", "[one, one]", "[9]"], waiting=True, repl=repl)
    check(mixed, ["3", "9"], "--count-only", waiting=True)
    check(f"!{pending} !(+ 4 5)", ["[9]"], waiting=True)
    check(f"!(count (collapse (amb one {pending}))) !(+ 4 5)", ["[9]"], waiting=True)
    check("!(count (collapse (empty)))", ["[0]"])
    check("!(if (mystery 1) (println! yes) (println! no)) !(if False wrong right)",
          ["[(if (mystery 1) (println! yes) (println! no))]", "[right]"])
    check('!(answers:values (reify (format-args "{} {}" (a b))))', ['[("a b")]'])
    # Grounded heads can match literal and variable equations. Retain
    # their interleaving and duplicates even in an indexed program.
    check("""(= (f $x) named)
(= (7 $x) seven)
(= ($head $arg) wildcard)
(= (7 $x) seven)
(= ("a" $x) text)
!(7 a)
!("a" b)
!(f z)
!(False 3)
!((+ 3 4) a)
!(8 2)""",
          ["[seven, wildcard, seven]", "[text, wildcard]", "[wildcard, named]",
           "[wildcard]", "[seven, wildcard, seven]", "[wildcard]"])
    check("""(= (f $x) named)
(= (7 $x) seven)
(= ("a" $x) text)
(= (True $x) yes)
!(7 a)
!("a" b)
!(f z)
!(True 3)
!((+ 3 4) a)
!(8 2)
!(format-args "{}:{}" (quote (7 2)))""",
          ["[seven]", "[text]", "[named]", "[yes]", "[seven]", "[(8 2)]", '["7:2"]'])
    check("""(= (f $x) named)
(= ($h x) ($h z))
(= (7 z) ok)
!(7 x)
!(f x)
!(7 y)
!(let $y 7 ($y x))""",
          ["[ok]", "[named, named]", "[(7 y)]", "[ok]"])
    check("""(= (f $x) (seen $x))
(= (7 $v) (shown $v))
!(let $h (amb 7 f) ($h 2))
!(7 (fn x x))""",
          ["[(shown 2), (seen 2)]", "[(shown (Lam (idx 0)))]"])
    check('!(reify (format-args "{}" (&self)))',
          ['[(Error (format-args "{}" (<space 1>)) ReadOnlyEffect)]'])
    check("!(reify (println! bad))", ["[(Error (println! bad) ReadOnlyEffect)]"])
    for given, rest in [(2, "2"), (4, "")]:
        check(f"!(let* (($h (search (amb one {pending}))) ($p (take $h 8)) "
              f"($n (work:input $h $x {given})) ($q (take $h 8))) (Result $p $n $q))",
              [f"[(Result (Page (one) waiting) 1 (Page ({rest}) complete))]"])
    snapshot = f"""!(let* (($h (search {pending})) ($_ (take $h 1))
        ($view (work:obligations $h))
        (((Conditional $y (Matches 3 (+ $y 1)))) $view)
        ($wrong (work:input $h $y 2)) ($_ (unify $y 101))
        ($right (work:input $h $x 2)) ($p (take $h 1)))
        (Result $view $wrong $right $p (work:obligations $h)))"""
    check(snapshot, ["[(Result ((Conditional 101 (Matches 3 (+ 101 1)))) 0 1 (Page (2) complete) ())]"])
    check(f"!(let* (($h (work:live {pending})) ($_ (take $h 1))) (work:obligations $h))",
          ["[(Protected)]"])
    check(f"!(let* (($h (search {pending})) ($_ (take $h 1)) ($_ (work:cancel $h)))"
          " (work:obligations $h))", ["[cancelled]"])
    check(f"!(let* (($h (search {pending})) ($_ (take $h 1)) ($h2 (work:transfer $h)))"
          " (work:obligations $h))", ["[moved]"])

    bag = "(collapse (amb 2 1 1))"
    ordered = f"(serialize canonical {bag})"
    dependent = "(serialize canonical (reify (chain (unify $r red) $_ 7)))"
    for left, right, expected in [
        (bag, bag, True),
        (bag, "(collapse (amb 1 2 1))", True),
        (bag, "(collapse (amb 1 2 2))", False),
        (bag, "(collapse (amb 1 2))", False),
        (bag, ordered, False),
        (ordered, ordered, True),
        ("(collapse (empty))", "(collapse (empty))", True),
        ("(reify (let a $x ok))", "(reify (let a $x ok))", True),
        ("(reify (let a $x ok))", "(reify (let b $x ok))", False),
        ("(reify (quote ($x $x)))", "(reify (quote ($x $y)))", False),
        (f"(reify {bag})", "(reify (collapse (amb 1 2 1)))", True),
        (f"(reify {bag})", "(reify (collapse (amb 1 2)))", False),
        (f"(Pair {bag} 8)", "(Pair (collapse (amb 1 2 1)) 8)", True),
        (f"(Pair {bag} 8)", "(Pair (collapse (amb 1 2 1)) 9)", False),
        (f"(Box (Pair {bag} {ordered}))", f"(Box (Pair {bag} {bag}))", False),
        ("(Box (reify (let a $x ok)))", "(Box (reify (let a $x ok)))", True),
        ("(Box (reify (let a $x ok)))", "(Box (reify (let b $x ok)))", False),
        (f"(Pair {bag} {bag})", "(Pair (collapse (amb 1 2 1)) (collapse (amb 1 2)))", False),
    ]:
        check(f"!(== {left} {right})", [f"[{expected}]"])
    check('!(== (collapse x) (quote (NativeHandle "tmetta-answers" 1)))', ["[False]"])
    check("""
        !(== (Box (collapse x)) (Box (quote (NativeHandle "tmetta-answers" 1))))
        !(let $s (search a) (== (Pair $s (collapse (amb a a))) (Pair $s (collapse (amb a a)))))
        !(== (Pair (search a) (collapse a)) (Pair (search a) (collapse a)))
        !(let $x (collapse (amb a b)) (let $y (collapse (amb b a))
            (== (quote (fn p (Pair p $x))) (quote (fn q (Pair q $y))))))
    """, ["[False]", "[True]", "[False]", "[True]"])
    check(f"!(foldl-atom {bag} 0 $n $i (+ (* $n 10) $i))", ["[112]"])
    check("!(Result (map-atom (collapse (empty)) $i $i))", ["[(Result ())]"])
    check("!(foldl-atom (collapse (empty)) start $n $i $i)", ["[start]"])
    for expr, value in [
        ("(map-atom SEQ $i (got $i))", "((got 1) (got 1) (got 2))"),
        ("(filter-atom SEQ $i True)", "(1 1 2)"),
        ("(foldl-atom SEQ 0 $a $i (+ $a $i))", "4"),
        ("(cons-atom 3 SEQ)", "(3 1 1 2)"),
        ("(decons-atom SEQ)", "(1 (1 2))"),
        ("(union-atom SEQ (quote (b)))", "(1 1 2 b)"),
        ("(union-atom (quote (b)) SEQ)", "(b 1 1 2)"),
        ("(sort-atom SEQ)", "(1 1 2)"),
        ("(unique-atom SEQ)", "(1 2)"),
        ("(intersection-atom SEQ (quote (1 2)))", "(1 2)"),
        ("(subtraction-atom (quote (1 2 3)) SEQ)", "(3)"),
        ("(min-atom SEQ)", "1.0"),
        ("(max-atom SEQ)", "2.0"),
        ('(format-args "{} {} {}" SEQ)', '"1 1 2"'),
    ]:
        check("!" + expr.replace("SEQ", ordered), [f"[{value}]"])
        if expr.startswith(("(map-atom ", "(filter-atom ", "(foldl-atom ")):
            check("!" + expr.replace("SEQ", bag), [f"[{value}]"])
            raw, cause = "(reify (let a $x ok))", "ConstrainedAnswerProjection"
        else:
            raw, cause = bag, "ExpectedAnswerSequence"
        for handle, reason in [(raw, cause), (dependent, "ConstrainedAnswerProjection")]:
            term = expr.replace("SEQ", handle)
            check("!" + term, [f"[(Error {term} {reason})]"])
    check(f"!(map-atom (answers:values {bag}) $x $x)", ["[(1 1 2)]"])
    # A ground value can still restrict a shared variable. Counting
    # records in the bank and counting compatible pairs are distinct.
    for wanted, joint, survivors in [("a", 1, 2), ("b", 0, 1)]:
        check(f"!(let* (($l (reify (let a $x ok))) ($r (reify (let {wanted} $x ok))))"
              " (Count (count $l) (count $r) (count (reify (let $one (reflect $l) (reflect $r))))))",
              [f"[(Count 1 1 {joint})]"])
        check("!(let $r (reify (amb (let a $x ok) (let a $x ok) (let b $x ok)))"
              f" (let {wanted} $x (View (count $r) (count (reify (reflect $r))))))",
              [f"[(View 3 {survivors})]"])
    # A caller's earlier Need history is not a new commitment of this
    # bag. A force in just one member, or a cell returned as data, is.
    check("!(let $r (delay $c 9 ok) (answers:values (reify (amb 1 1))))", ["[(1 1)]"])
    check("!(delay $c 9 (answers:values (reify (quote &sample))))", ["[(&sample)]"])
    check("!(delay $c (amb r b) (let $b (reify (amb 1 1)) (let $x (force $c)"
          " (pair $x (answers:values $b) (force $c)))))", ["[(pair r (1 1) r), (pair b (1 1) b)]"])
    check("!(delay $c (amb 1 2) (let $x (force $c) (answers:values (reify (force $c)))))",
          ["[(1), (2)]"])
    check("!(delay $c (amb red blue) (let $bs (reify (force $c))"
          " (let $p (reflect $bs) (pair $p (force $c)))))",
          ["[(pair blue blue), (pair red red)]"])
    for body in ("$c", "(Pair hi $c)", "(fn x $c)", "(amb 1 (force $c))",
                 "(let $x (force $c) same)", "(delay $d 19 ok)", "(unify $x a (Closed a) bad)"):
        result = subprocess.run([binary, "--quiet", "--lang", "relay", "-e",
                                 f"!(delay $c (amb a b) (answers:values (reify {body})))"],
                                text=True, capture_output=True, timeout=15)
        if result.returncode or result.stderr or not result.stdout.endswith(" ExpectedClosedValues)]\n"):
            raise AssertionError((body, result))
        tests += 1
    check(f"!(let $s {dependent} (chain (index-atom $s 0) $_ $r))", ["[red]"])
    check('!(map-atom (quote (NativeHandle "tmetta-answers" 1)) $x $x)',
          ['[(NativeHandle "tmetta-answers" 1)]'])
    check("!(map-atom (search (amb 1 2)) $x $x)",
          ["[(Error (map-atom (search (amb 1 2)) $x $x) ExpectedSequence)]"])
    example = Path(__file__).resolve().parents[2] / "examples/relay/unfinished.metta"
    # A constructor may repeat an index in the target. All its occurrences
    # must agree before the caller can see either solution.
    memory = (example.parent / "observations/owned_memory.metta").read_text()
    right = example.parent / "observations/right.metta"
    indented = right.with_suffix(".indent.metta")
    for path, style in ((right, "sexpr"), (indented, "indent")):
        result = subprocess.run([binary, "--quiet", "--lang", "relay", "--syntax", style, path],
                                capture_output=True, text=True, timeout=30, check=True)
        if result.stdout != "[(Finished right)]\n" or result.stderr:
            raise AssertionError((path, result))
        tests += 1
    controls = Path(__file__).with_name("ownership_cases.metta")
    result = subprocess.run([binary, "--quiet", "--lang", "relay", controls],
                            capture_output=True, text=True, timeout=30, check=True)
    if result.stderr or result.stdout.splitlines() != [
            "[Equal]", "[Equal]", "[Rejected]", "[(Finished crossed)]", "[(Finished rebind)]",
            "[(Finished deep)]", "[(Finished empty)]", "[(Finished nested)]", "[(Rejected cell-lent)]",
            "[(Rejected unreturned-loan)]", "[(Rejected unknown-cell)]", "[(Rejected unknown-loan)]",
            "[(Rejected duplicate-name)]", "[(Rejected unknown-loan)]", "[(Rejected invalid-value)]",
            "[(Rejected invalid-value)]", "[(Rejected invalid-value)]", "[(Rejected unfreed-cell)]",
            "[(Rejected cell-lent)]", "[(ownership:check missing)]", "[(run-memory missing)]",
            "[(Distinct (Cells 1 0) (Cells 0 1))]",
            "[(EqualValues (Cells 1 1) (Cells 1 1))]"]:
        raise AssertionError((controls, result))
    tests += 1
    empty = "(lists::nil (State Unit))"
    checked = f"(Checked (Prog Unit {empty} {empty}))"
    expected_memory = [
        f"[(FromGoal Unit {empty} {checked} (Replay {checked}))]",
        "[(DifferentMemories Variable Variable Residual)]",
        "[(Theorems (ExecClosed Checked) (ReachesEmpty Checked) (NoReachableStuck Checked) "
        "(FrameSound Checked) (SeparateCommute Checked))]",
        "[(Execution (ClosedRight (Normal vectors::End vectors::end)) (Order1 (Cells 3 5)) (Order2 (Cells 3 5)))]",
        "[(MistakesRefused (FreedTooEarly (Rejected type-mismatch)) (ChangedWhileLent (Rejected type-mismatch)) "
        "(Forgotten (Rejected type-mismatch)) (WrongLoan (Rejected type-mismatch)) (ShadowLeak (Rejected type-mismatch)))]",
    ]
    check(memory, expected_memory)
    # Repair just the faulty operation in each example. In particular
    # the wrong loan differs by one name, with both cells still freed.
    prefix, mistakes = memory.split("!(MistakesRefused", 1)
    free = "(free Name (cons (owned p) nil) nil nil p drop0 done)"
    back = "(back p l (fn y (cons y nil)) slot0"
    write = "(write p first-at 1"
    repairs = [
        (free, f"{back} {free})"),
        (f"{write} {back}", f"{back} {write}"),
        ("q drop0 done", f"q drop0 {free}"),
        ("(back p lq", "(back p lp"),
        ("(new 1 (fn p (free Name (cons (owned p) (cons (owned p) nil)) (cons (owned p) nil) nil p drop0",
         "(new 1 (fn q (free Name (cons (owned q) (cons (owned p) nil)) (cons (owned p) nil) nil q drop0"),
    ]
    fixed = " ".join(mistakes.split())
    for before, after in repairs:
        if before not in fixed:
            raise AssertionError(f"missing ownership example for {before}")
        fixed = fixed.replace(before, after, 1)
    check(prefix + "!(Repaired " + fixed, [
        *expected_memory[:-1],
        "[(Repaired (FreedTooEarly Checked) (ChangedWhileLent Checked) (Forgotten Checked) "
        "(WrongLoan Checked) (ShadowLeak Checked))]",
    ])
    goal_cases = """!(import! &self vectors (Vec Cons Nil))
        !(let $t (type:check (Cons $A $n True Nil) (Vec Bool 1)) (FromGoal $A $n $t))
        !(let $t (type:check (Cons $A $n True Nil) (Vec Bool 2)) (WrongLength (get-metatype $A) (get-metatype $n) (car-atom $t)))
        !(let $t (type:check (Cons $A $n zero Nil) (Vec Bool 1)) (WrongElement (get-metatype $A) (get-metatype $n) (car-atom $t)))
        !(let $t (type:check (Cons $A $n $v Nil) (Vec Bool 1)) (UnknownElement (get-metatype $A) (get-metatype $n) (get-metatype $v) (car-atom $t)))
        !(let $t (type:check (Nil $A) (Vec Bool 0)) (Empty $A $t))
        !(let $t (type:check (Cons $A $n True (Nil $A)) (Vec Bool 1)) (Same $A $n $t))
        !(let $t (type:check (fn B (Nil $A)) (Pi B (Sort 0) (Vec B 0))) (Scope (get-metatype $A) (car-atom $t)))
        !(let $t (type:check (Cons $A $A True Nil) (Vec Bool 1))
             (Repeated (get-metatype $A) (car-atom $t)))"""
    results = [
        "[(FromGoal Bool zero (Checked (vectors::Vec Bool (succ zero))))]",
        "[(WrongLength Variable Variable Residual)]",
        "[(WrongElement Variable Variable Residual)]",
        "[(UnknownElement Variable Variable Variable Residual)]",
        "[(Empty Bool (Checked (vectors::Vec Bool zero)))]",
        "[(Same Bool zero (Checked (vectors::Vec Bool (succ zero))))]",
        "[(Scope Variable Residual)]", "[(Repeated Variable Residual)]",
    ]
    check(goal_cases, results)
    indented = subprocess.run([binary, "--quiet", "--lang", "relay", "--print-syntax", "indent", "-e", goal_cases],
                              check=True, capture_output=True, text=True, timeout=15)
    check(indented.stdout, results, "--syntax", "indent")
    everyday(binary)
    tests += 1
    # Value order is different from the order on serialized syntax.
    check("""!(import! &self relay (sort))
        !(sort (quote (5/7 -1.5 0 4/7 -4/3 1 -11)))
        !(sort (quote (1234567890123456789010 -3 0 -305 -11 -1234567890123456789010 1/2 4/7 5/7 1/2 2 3)))
        !(sort (quote (a you bye h b bc)))
        !(sort (quote ((price 1 y) (price 0 z) (price 1 a))))
        !(sort (serialize canonical (collapse (amb 3 2 -7 0))))
        !(size-atom (sort ()))
        !(sort-atom (quote (-1 0)))
        !(sort unknown)
        !(let* (($h (search (sort (3 $x -2)))) ($a (take $h 1)) ($n (work:input $h $x -4)))
           (Visit $a $n (take $h 1)))""", [
        "[(-11 -1.5 -4/3 0 4/7 5/7 1)]",
        "[(-1234567890123456789010 -305 -11 -3 0 1/2 1/2 4/7 5/7 2 3 1234567890123456789010)]",
        "[(a b bc bye h you)]", "[((price 0 z) (price 1 a) (price 1 y))]",
        "[(-7 0 2 3)]", "[0]", "[(0 -1)]", "[(sequence:sort unknown)]",
        "[(Visit (Page () waiting) 1 (Page ((-4 -2 3)) complete))]",
    ])
    controls = "!(import! &self relay (once forall if))\n"
    check(controls + """
        (= (loop) (loop))
        !(once (amb 3 (loop)))
        !(once (amb (reify (let a $x (+ $n 1))) 4))
        !(once (amb (case (+ $n 1) (($x $x))) 5))
        !(amb (once (amb a b)) (once (amb 2 3)) z)
        !(let $s (search (amb (once (amb (loop) 9)) 10)) (take $s 9 2000))
        !(let $s (search (once (amb (+ $x 1) (+ $y 1))))
            (let* (($p (take $s 9)) ($n (work:input $s $x 10)))
              (R $p $n (take $s 9) (work:input $s $y 4))))
        !(let $_ (once (amb (unify $x red) (unify $x blue))) $x)
        !(count (collapse (once (amb (empty) (empty)))))
        !(count (collapse (once (amb (empty) yes yes))))
    """, ["[3]", "[4]", "[5]", "[a, 2, z]", "[(Page (10 9) complete)]",
          "[(R (Page () waiting) 1 (Page (11) complete) 0)]", "[red]", "[0]", "[1]"])
    check(controls + """
        !(forall (amb 1 2) (fn v (< v 2)))
        !(forall (amb 1 2) (fn v (empty)))
        !(forall (empty) (fn v False))
        !(let $y 7 (forall (amb 1 2) (fn v (< v $y))))
        !(if True (quote (+ 1 2)))
        !(if False (run (println! wrong)) 8)
        !(if False (println! wrong))
        !(let $x (quote (+ 3 4)) (if True $x))
        !(let $x (quote (+ 3 4)) (once $x))
    """, ["[False]", "[False]", "[True]", "[True]", "[(+ 1 2)]", "[8]",
          "[(+ 3 4)]", "[(+ 3 4)]"])
    check(controls + "!(forall (amb 1 (+ $x 1)) (fn v (> v 0))) !(+ 4 5)",
          ["[9]"], waiting=True)
    check(controls + """
        !(forall (amb 1 2) (fn n (amb True (off n))))
        !(forall (amb 1 2) (fn n (if (== n 1) False (off n))))
        !(bind! &later (forall (amb 1 2) above-zero))
        !(let $q &later (get-metatype $q))
        (= (above-zero $n) (> $n 0))
        !(let $q &later (run $q))
    """, ["[True]", "[False]", "[Expression]", "[True]"])
    scoped_demand(binary)
    tests += 1
    check(example.read_text(), [
        "[(Waiting (succ zero) Nat ((zero zero)))]",
        "[(Answered (succ zero) (((succ zero) (succ zero)) (zero zero)))]",
        "[Invalidated]", "[Invalidated]", "[(InvalidWorld zero Conflict)]",
        "[(BadReply zero type-mismatch)]",
        "[(Answered zero ()), (Waiting zero Nat ())]",
        "[(Answered zero ((zero zero)))]",
        "[(Answered zero ()), (Answered zero ((zero zero)))]",
        "[(Answered zero ()), Invalidated]",
        "[(Answered zero ()), (Answered zero ((zero zero)))]",
        "[(Answered zero ()), (Answered zero ((zero zero)))]",
    ])
    prelude = example.read_text().split("!(open:view", 1)[0]
    check(prelude + "!(open:view (open:resume ((zero zero) ((succ (succ zero)) zero)) (paused)))",
          ["[(Waiting (succ zero) Nat ((zero zero)))]"])
    check(prelude + "!(open:resume () (Answered zero ()))", ["[NotPending]"])
    check(prelude + """
!(open:revise () (Answered zero ((zero zero))))
!(open:revise ((zero zero) (zero (succ zero))) (Answered zero ((zero zero))))
!(open:revise ((zero zero) (zero zero)) (Answered zero ((zero zero))))
!(open:revise () (Answered zero (malformed)))
!(open:revise ((zero $hole)) (Answered zero ()))
!(open:revise ((zero (succ zero))) (paused))
!(open:view (open:revise ((zero zero)) (paused)))
""", ["[Invalidated]", "[Invalidated]", "[(Answered zero ((zero zero)))]",
      "[InvalidTable]", "[InvalidTable]", "[Invalidated]", "[(Waiting (succ zero) Nat ((zero zero)))]"])
    check(prelude + "!(open:resume () (Pending (quote (Return Nat (fn n Nat Nat) Nat zero)) ()))",
          ["[NotPending]"])
    check(prelude + "!(open:run ((zero $hole)) (demand))", ["[InvalidTable]"])
    check(prelude + "!(open:run ((zero zero) malformed) (demand))", ["[InvalidTable]"])
    check(Path(__file__).with_name("saved_requests.metta").read_text(),
          ["[(Cases 729 (Errors ()))]"])
    short = example.parent / "observations/retained_replies.metta"
    result = subprocess.run([binary, "--quiet", "--lang", "relay", short],
                            capture_output=True, text=True, timeout=30, check=True)
    if result.stderr or result.stdout.splitlines() != [
        "[(Same True True True)]", "[(NeedsContinuation zero)]", "[(Earlier True True)]",
        "[(Answered (succ zero) ((zero (succ zero)))), (NeedsContinuation (succ zero))]",
        "[MissingCode]", "[(Answer (succ zero)), (Question (succ zero))]", "[(Question zero)]",
        "[(Answer (succ zero)), (NeedsContinuation (succ zero))]",
        "[(Answer (succ zero)), (Answer (succ zero))]", "[True]",
    ]:
        raise AssertionError(("selective requests", result))
    tests += 1
    check("""!(import! &self open)
!(open:retain () (Answered zero ()))
!(open:retain (quote ($open)) Failed)
!(open:save () (quote zero) Bad)
!(open:save () (quote zero) ())
!(count (reify (open:view () (Fork Failed Failed))))
!(count (reify (open:view () (Fork Failed (Returned Empty)))))
!(open:view () (Fork (Returned zero) (Returned zero)))
!(open:view (bad) Failed)
!(open:resume () (Question zero))
""", ["[(Outside saved)]", "[InvalidKeys]", "[InvalidKeys]", "[(NotAProgram Nat)]",
      "[0]", "[1]", "[(Answer zero), (Answer zero)]", "[InvalidTable]", "[NotPending]"])
    graph = example.parent / "observations/reply_history.metta"
    result = subprocess.run([binary, "--quiet", "--lang", "relay", graph],
                            capture_output=True, text=True, timeout=30, check=True)
    if result.stderr or result.stdout.splitlines() != [
        "[(History (Event 1 () (Saw zero (succ zero))) (Event 2 (1) direction::Left) "
        "(Event 3 (2) (Result (succ zero))) (Event 4 (1) direction::Right) "
        "(Event 5 (4) (Saw (succ zero) zero)) (Event 6 (5) Failed))]",
        "[(1 2 3)]", "[(1 4 5 6)]", "[(Replayed Failed)]",
        "[(Prefix ((Saw zero (succ zero)) direction::Right) (Awaiting (succ zero)))]",
        "[(Replayed (Result (succ zero)))]", "[(ChangedOutcome (Result (succ zero)))]",
    ]:
        raise AssertionError(("saved request history", result))
    tests += 1
    check("""!(import! &self history)
!(history:path (quote (History (Event 1 (1) Failed))) 1)
!(history:path (quote (History (Event 1 () Failed) (Event 2 (1) Failed))) 2)
!(history:path (quote (History (Event 1 () Failed) (Event 2 (1 1) Failed))) 2)
!(history:path (quote (History (Event 1 () (Saw zero zero)))) 1)
!(history:path (quote (History (Event 1 () Failed))) 2)
!(history:graph (Answered zero ()))
""", ["[InvalidParents]", "[WrongEvent]", "[MultipleParents]", "[NotLeaf]",
      "[UnknownEvent]", "[(Outside saved)]"])
    common = (example.parent / "observations/shared_frontier.metta").read_text()
    check(common + """
!(let $other ((zero (succ zero)) ((succ zero) (succ (succ zero))))
   (agree (front $other) $other))
!(agree &a &right)
""", [
        "[(Waiting (succ zero) Nat ((zero (succ zero)))), (Answered (succ zero) ((zero (succ zero))))]",
        "[(Answers 1 (SameAsFresh True))]", "[(Answers 2 (SameAsFresh True))]",
        "[(FromFinished 1 (SameAsFresh False))]",
        "[(Surprise (SameCut True) (SameRows True) (SameRecord True) (BackAgain True))]",
        "[(Compare True True True)]",
        "[(CheckedReuse (Checked RequestReplay) (Checked RequestReplay) (NotDerived RequestReplay))]",
        "[(Certificate True True (Checked RequestReplay) (Rejected article))]",
        "[True]", "[False]",
    ])
    check("""!(import! &self open)
!(open:common () ())
!(open:common ((zero zero)) ((zero (succ zero))))
!(open:common ((zero zero)) ())
!(open:common () ((zero zero) (zero (succ zero))))
!(open:common ((zero zero) (zero (succ zero))) ())
!(open:common ((zero zero) (zero zero)) ((zero zero)))
!(open:common ((zero $hole)) ())
!(open:common () (malformed))
""", ["[(Common ())]", "[(Common ())]", "[(Common ())]", "[Conflict]", "[Conflict]",
      "[(Common ((zero zero) (zero zero)))]", "[InvalidTable]", "[InvalidTable]"])
    three = "(succ (succ (succ zero)))"
    check(example.with_name("chair_request.metta").read_text(), [
        "[(Waiting zero Nat ())]",
        f"[(Waiting {three} (Id Nat {three} {three}) ((zero {three})))]",
        "[Invalidated]", f"[(BadReply {three} endpoints)]",
        f"[(Answered {three} (({three} (Refl {three})) (zero {three})))]",
    ])
    chair = example.with_name("chair_request.metta").read_text().split("!(bind! &initial", 1)[0]
    check(chair + """
!(bind! &a ((zero (succ zero)) ((succ zero) (Refl (succ zero)))))
!(bind! &b ((zero (succ (succ zero))) ((succ (succ zero)) (Refl (succ (succ zero))))))
!(bind! &wrong ((zero (succ (succ zero))) ((succ (succ zero)) (Refl (succ zero)))))
!(bind! &idrecord (open:save &a (ask-seat)))
!(bind! &bad (open:repair &wrong &idrecord))
!(open:view (open:rows (open:cut &b &idrecord)))
!(open:rows &bad)
!(open:rows (open:repair &b &bad))
!(== (open:repair &b &bad) (open:save &b (ask-seat)))
!(open:view (open:rows (open:repair ((zero (succ zero))) &idrecord)))
!(open:view (open:rows (open:cut ((zero (succ zero)) (zero zero)) &idrecord)))
!(open:repair () (Answered zero ()))
!(open:rows (Answered zero ()))
""", [
        "[(Waiting zero Nat ())]", "[(BadReply (succ (succ zero)) endpoints)]",
        "[(Answered (succ (succ zero)) (((succ (succ zero)) (Refl (succ (succ zero)))) (zero (succ (succ zero)))))]",
        "[True]", "[(Waiting (succ zero) (Id Nat (succ zero) (succ zero)) ((zero (succ zero))))]",
        "[(InvalidWorld zero Conflict)]", "[(Outside saved)]", "[(Outside saved)]",
    ])
    check("""
!(import! &self open)
!(import! &self effects (AskFor Choose Return Fail))
!(bind! &type (quote (fn n Nat Nat)))
!(bind! &lose (let $R &type (quote (Fail Nat $R Nat))))
!(bind! &ask (let* (($R &type) ($no &lose)) (quote (AskFor Nat $R Nat zero (fn x $no)))))
!(bind! &once (let* (($R &type) ($no &lose))
    (quote (AskFor Nat $R Nat zero (fn x (Choose Nat $R Nat $no $no))))))
!(bind! &twice (let* (($R &type) ($q &ask)) (quote (Choose Nat $R Nat $q $q))))
!(bind! &h1 (open:save ((zero zero)) &once))
!(bind! &h2 (open:save ((zero zero)) &twice))
!(Before (== (reify (open:rows &h1)) (reify (open:rows &h2))) (== &h1 &h2))
!(After (count (reify (open:rows (open:repair () &h1))))
        (count (reify (open:rows (open:repair () &h2)))))
!(== (open:repair () &h1) (open:save () &once))
!(== (open:repair () &h2) (open:save () &twice))
""", ["[(Before True False)]", "[(After 1 2)]", "[True]", "[True]"])
    fan = example.with_name("limit_fan.metta").read_text()
    check(fan, ["[(Typed Ord)]", "[(Normal Nat zero)]", "[(Normal Nat (succ (succ zero)))]"])
    check(example.with_name("membership.metta").read_text(), [
        "[(Normal Nat (succ (succ zero)))]", "[(Normal vectors::End vectors::end)]",
        "[(Refl (succ (succ zero)))]",
        "[(Refl (Pair (succ (succ zero)) vectors::end))]",
        "[(Refl (Pair (succ (succ zero)) vectors::end))]",
        "[(Rejected type-mismatch (type:infer (Ref set-reading::the Nat (Ref InOrd) 3 3 vectors::end)))]",
        "[(Normal Nat (succ (succ (succ zero))))]", "[Equal]", "[(Equal Nat)]",
        "[(Rejected not-convertible (type:equal (Ref RecordAt) (Ref first) (Ref second)))]",
        "[Typed]",
        "[(Rejected endpoints (type:check (Refl (Ref first)) (Id (Ref RecordAt) (Ref first) (Ref second))))]",
        "[(Normal (Sigma Nat Label) (Pair (succ (succ zero)) left))]",
        "[(Normal (Sigma Nat Label) (Pair (succ (succ zero)) right))]",
        "[(Normal Nat (succ (succ zero)))]", "[(Normal Nat (succ (succ zero)))]",
        "[(Refl (succ (succ zero)))]", "[Typed]", "[(Normal vectors::End vectors::end)]",
        "[(Rejected endpoints (type:check (Lam (Lam (Lam (Refl (Snd (idx 2)))))) "
        "(Ref set-laws::Respects (Ref Marked vectors::End) vectors::End (Ref erase-tag vectors::End) "
        "Label (Lam (Snd (idx 0))))))]",
        "[(Normal vectors::End vectors::end)]",
        "[(Rejected type-mismatch (type:infer (Ref set-laws::classical-at Nat (Ref vector-index::Below 3) "
        "(Ref below-decision 3) 3 (Lam (App (idx 0) vectors::end)))))]",
        "[2]",
        "[(Rejected endpoints (type:check (Lam (Lam (Refl (idx 1)))) (Ref set-reading::Subsingleton Label)))]",
        "[(Rejected endpoints (type:check (Pair (Lam (Pair zero left)) (Lam (Refl (idx 0)))) "
        "(Ref set-laws::Section (Ref Marked Nat) Nat (Ref erase-tag Nat))))]",
        "[(Rejected type-mismatch (type:infer (Ref set-laws::classical-at Nat (Ref vector-index::Below 4) "
        "(Ref below-decision 3) 2 (Lam (App (idx 0) vectors::end)))))]",
    ])
    check("""
        (: Index (Definition (Sort 0) (Sigma n Nat (Id Nat n 2))))
        !(type:check (Pair 2 (Refl 2)) (Ref Index))
        !(type:check (Pair 1 (Refl 2)) (Ref Index))
        !(type:check (Pair 2 2) (Ref Index))
    """, ["[(Checked (Sigma Nat (Id Nat (idx 0) (succ (succ zero)))))]",
          "[(Rejected endpoints (type:check (Pair 1 (Refl 2)) (Ref Index)))]",
          "[(Rejected type-mismatch (type:check (Pair 2 2) (Ref Index)))]"])
    check(example.with_name("natural_indices.metta").read_text(), [
        "[(Elaborated (vectors::Vec Bool (succ (succ (succ zero)))) (Sort 0))]",
        "[(NeedsExpansion 1 3 2)]", "[(Needs 1 Nat)]",
        "[(Rejected type-mismatch (type:infer (vectors::Vec 3 (succ (succ zero)))))]",
        "[(Rejected type-mismatch (type:infer (vectors::Vec Bool -1)))]",
        '["(vectors::Cons Bool 0 True (vectors::Nil Bool)) : (vectors::Vec Bool 1)"]',
        "[(Elaborated (Indexed Nat (succ (succ zero))) (Sort 0))]",
        "[(Rejected type-mismatch (type:infer (Indexed Bool 2)))]",
        "[(Rejected type-mismatch (type:infer (Indexed Nat (quote 2))))]",
        "[(Elaborated (lists::List Nat) (lists::cons Nat zero (lists::nil Nat)))]",
        "[(Checked (lists::List Bool))]",
        "[(Residual (Equations (IsType $parameter)) (type:infer (lists::nil $parameter)))]",
        "[(Rejected type-mismatch (type:check (lists::cons zero lists::nil) (lists::List Bool)))]",
        "[(Typed (Sort 0))]",
        "[(Normal (Sort 0) (vectors::Vec Bool (succ (succ (succ zero)))))]",
        "[(Rejected endpoints (type:check (Refl 3) (Id Nat 3 (+ 2 2))))]",
        "[(Checked (Pi Nat (Id Nat (idx 0) (idx 0))))]",
        "[(Typed (lists::List (Sort 0)))]",
        "[(Normal (lists::List (Sort 0)) (lists::cons (Sort 0) Nat "
        "(lists::cons (Sort 0) Bool (lists::nil (Sort 0)))))]",
        "[(Rejected type-mismatch (type:infer (lists::cons (Sort 0) (Sort 0) lists::nil)))]",
        "[(Typed (Sort 0))]",
        "[(Rejected type-mismatch (type:infer (vectors::Vec Bool True)))]",
        "[(Typed (lists::List (Sort 0)))]",
        "[(Rejected expected-type (type:infer (lists::nil True)))]",
        "[(Refused 2 not-convertible), (Proved 3 (Checked (Id Nat "
        "(succ (succ (succ (succ (succ (succ zero)))))) "
        "(succ (succ (succ (succ (succ (succ zero))))))))), (Refused 4 not-convertible)]",
        "[(Refused True type-mismatch)]",
        "[(Typed (Sort 0))]", "[(Equal Nat)]",
        "[(Rejected not-convertible (type:equal Nat (+ 18446744073709551616 7) 7))]",
        "[(Reading IndG Written Written (Rejected article))]",
        "[(Pending search)]",
        "[(Elaborated (vectors::Vec Bool (succ (succ zero))) (vectors::Cons Bool (succ zero) "
        "True (vectors::Cons Bool zero False (vectors::Nil Bool))))]",
        "[(Checked (vectors::Vec Nat (succ (succ zero))))]",
        "[(Rejected type-mismatch (type:check (vectors::Cons 1 (vectors::Cons 2 vectors::Nil)) "
        "(vectors::Vec Nat 3)))]",
        "[(Rejected type-mismatch (type:infer (vectors::Cons True (vectors::Cons zero vectors::Nil))))]",
        "[(Typed (Pi Nat (Pi (vectors::Vec Bool (idx 0)) (vectors::Vec Bool (succ (idx 1))))))]",
        "[(Refused 0 type-mismatch), (Typed (vectors::Vec Nat (succ (succ (succ (succ zero))))))]",
    ])
    # Functions may leave trailing arguments under the expected Pi
    # binders. Insert leading implicit fields only after moving the
    # whole supplied spine into that scope.
    check("""!(import! &self vectors (Vec Cons Nil))
!(import! &self lists (List cons nil))
!(type:elaborate (Ann (Pi n Nat Nat) succ))
!(type:equal (Pi n Nat Nat) succ (fn n (succ n)) (Levels 0 0 0))
!(type:normal (App (Ann (Pi n Nat Nat) succ) 2))
!(type:check (Vec Bool) (Pi n Nat (Sort 0)))
!(type:elaborate (Ann (Pi xs (Vec Nat 0) (Vec Nat 1)) (Cons zero)))
!(type:elaborate (Ann (Pi x Nat (Pi xs (List Nat) (List Nat))) cons))
!(car-atom (type:check (Cons True) (Pi xs (Vec Nat 0) (Vec Nat 1))))
!(let (Residual (Equations (Under (List Nat) (fn t (Has $slot Nat)))) $q)
        (type:check (cons $x) (Pi tail (List Nat) (List Nat)))
    (let $_ (unify $slot zero) (run $q)))
(: Step (Definition (Sort 0) (Pi n Nat Nat)))
!(type:check succ (Ref Step) (Levels 0 0 0))
!(car-atom (type:check succ (Pi x Nat (Sort 0)) (Levels 0 0 0)))
!(type:normal (J Nat 2 (fn y (fn p Nat)) 7 2 (Refl 2)))
!(type:normal (IndG Nat (Params) (fn _ Nat) (Cases (Case succ (fn n (fn ih (+ ih 2)))) (Case zero 3)) (Indices) 4))
!(type:check (IndG Vec (Params Nat) (fn n (fn xs Nat))
   (Cases (Case Nil 0) (Case Cons (fn n (fn x (fn xs (fn ih (+ 1 ih)))))))
   (Indices 2) (Cons 1 (Cons 2 Nil))) Nat)
!(type:equal Nat (IndG Vec (Params Nat) (fn n (fn xs Nat))
   (Cases (Case Nil 0) (Case Cons (fn n (fn x (fn xs (fn ih (+ 1 ih)))))))
   (Indices 2) (Cons 1 (Cons 2 Nil))) 2)""", [
        "[(Elaborated (Pi Nat Nat) (Ann (Pi Nat Nat) (Lam (succ (idx 0)))))]",
        "[(Equal (Pi Nat Nat))]", "[(Normal Nat (succ (succ (succ zero))))]",
        "[(Checked (Pi Nat (Sort 0)))]",
        "[(Elaborated (Pi (vectors::Vec Nat zero) (vectors::Vec Nat (succ zero))) "
        "(Ann (Pi (vectors::Vec Nat zero) (vectors::Vec Nat (succ zero))) "
        "(Lam (vectors::Cons Nat zero zero (idx 0)))))]",
        "[(Elaborated (Pi Nat (Pi (lists::List Nat) (lists::List Nat))) "
        "(Ann (Pi Nat (Pi (lists::List Nat) (lists::List Nat))) "
        "(Lam (Lam (lists::cons Nat (idx 1) (idx 0))))))]",
        "[Rejected]", "[(Checked (Pi (lists::List Nat) (lists::List Nat)))]",
        "[(Checked (Pi Nat Nat))]", "[Rejected]",
        "[(Normal Nat " + "(succ "*7 + "zero" + ")"*7 + ")]",
        "[(Normal Nat " + "(succ "*11 + "zero" + ")"*11 + ")]",
        "[(Checked Nat)]", "[(Equal Nat)]",
    ])
    # Two positions alternate. A non-injective function in the index
    # cannot be inverted even when the expected type is known.
    check("""
        (: Walk (Inductive 0 (Pi i Nat (Pi j Nat (Sort 0)))
           (Constructors (start (Walk zero zero))
             (grow (Pi i Nat (Pi j Nat (Pi w (Walk i j) (Walk (succ j) i))))))))
        !(type:elaborate (grow (grow (grow start))))
        !(type:check (grow (grow (grow start))) (Walk 2 1))
        !(type:check (grow (grow (grow start))) (Walk 1 2))
        (: mask (Definition (Pi n Nat Nat) (fn n zero)))
        (: Hidden (Inductive 0 (Pi i Nat (Sort 0))
           (Constructors (hide (Pi i Nat (Hidden (Ref mask i)))))))
        !(type:check hide (Hidden 0))
        !(type:check (hide 7) (Hidden 0))
    """, ["[(Elaborated (Walk (succ (succ zero)) (succ zero)) "
          "(grow (succ zero) (succ zero) (grow (succ zero) zero (grow zero zero start))))]",
          "[(Checked (Walk (succ (succ zero)) (succ zero)))]",
          "[(Rejected type-mismatch (type:check (grow (grow (grow start))) (Walk 1 2)))]",
          "[(Rejected arity (type:check hide (Hidden 0)))]", "[(Checked (Hidden zero))]"])
    check("""
        !(import! &self vectors (Vec Cons Nil))
        !(let (Residual (Equations (Under Nat (fn i (Has $tail (Vec Nat $n))))
                                   (Under Nat (fn i (Has $n Nat)))) $q)
              (type:infer (fn x Nat (Cons x (Cons x $xs))))
           (let* (($_ (unify $n zero)) ($_ (unify $tail (quote Nil)))) (run $q)))
        !(let (Residual (Equations (Has $x Nat)) $q) (type:infer (Cons $a (Cons zero Nil)))
           (let $_ (unify $x zero) (run $q)))
        !(type:infer (Cons True))
    """, ["[(Typed (Pi Nat (vectors::Vec Nat (succ (succ zero)))))]",
          "[(Typed (vectors::Vec Nat (succ (succ zero))))]",
          "[(Rejected arity (type:infer (vectors::Cons True)))]"])
    for n in (1, 2, 6, 12, 24, 48):
        prefix = "(Cons zero " * n
        vector = prefix + "Nil" + ")" * n
        length = "(succ " * n + "zero" + ")" * n
        check(f"""
            !(import! &self vectors (Vec Cons Nil))
            !(type:infer {vector})
            !(car-atom (type:check {vector} (Vec Nat {n + 1})))
            !(let (Residual (Equations (Has $tail (Vec Nat $n)) (Has $n Nat)) $q)
                (type:infer {prefix}$xs{")" * n})
                (let* (($_ (unify $n zero)) ($_ (unify $tail (quote Nil)))) (run $q)))
        """, [f"[(Typed (vectors::Vec Nat {length}))]", "[Rejected]",
              f"[(Typed (vectors::Vec Nat {length}))]"])
    # Compare evaluation with Python integers and with ordinary typed
    # conversion through Ann, which goes through the full eliminator.
    calls, verdicts = [], []
    for i in range(13):
        for j in range(7):
            term = f"(+ (succ {i}) (+ {j} {i}))"
            total = 2 * i + j + 1
            for value in (total, total - 1):
                for t in (term, f"(Ann Nat {term})"):
                    question = f"(type:equal Nat {t} {value})"
                    calls.append("!" + question)
                    verdicts.append("[(Equal Nat)]" if value == total else
                                    f"[(Rejected not-convertible {question})]")
    check("\n".join(calls), verdicts)
    for width in (31, 32, 33, 63, 64, 65, 103):
        digits = "(succ " * width + "zero" + ")" * width
        check(f"!(type:normal (Ann Nat {width}))", [f"[(Normal Nat {digits})]"])
    check("""
        !(import! &self vectors (Vec))
        !(let (Induction $n $description) (type:induction (Vec Bool 33)) $n)
        !(type:equal Nat (+ 1 -1) zero)
        !(type:equal Nat (+ 1 mystery) 1)
        !(type:equal Nat (+ 1 (quote 2)) 3)
        !(type:equal Nat (+ 1 True) 2)
        !(type:equal Nat (+ 1 0.0) 1)
        !(type:normal (+ 18446744073709551616 7))
        !(import! &self lists (List cons nil))
        !(let (Residual (Equations (IsType $A)) $q) (type:infer (nil $n))
            (let $_ (unify $A (Sort 0)) (run $q)))
    """, ["[(vectors::Vec Bool 33)]",
          "[(Rejected type-mismatch (type:equal Nat (+ 1 -1) zero))]",
          "[(Residual unknown (type:equal Nat (+ 1 mystery) 1))]",
          "[(Rejected type-mismatch (type:equal Nat (+ 1 (quote 2)) 3))]",
          "[(Rejected type-mismatch (type:equal Nat (+ 1 True) 2))]",
          "[(Rejected type-mismatch (type:equal Nat (+ 1 0.0) 1))]",
          "[(Normal Number 18446744073709551623)]", "[(Typed (lists::List (Sort 0)))]"])
    check("""
        (: Switch (Inductive 0 (Sort 0) (Constructors (+ (Pi n Nat (Pi m Nat Switch))))))
        !(type:equal Nat (+ 1 1) 2)
        !(type:check (+ 1 1) Switch)
    """, ["[(Rejected type-mismatch (type:equal Nat (+ 1 1) 2))]", "[(Checked Switch)]"])
    check("""
        !(import! &self lists (List cons nil))
        !(let (Residual (Equations (Has $x $A) (IsType $A)) $q) (type:infer (cons $u nil))
            (let* (($_ (unify $A Nat)) ($_ (unify $x zero))) (run $q)))
        !(let (Residual (Equations (Under Nat $eq) (Under Nat (fn i (Has $k Nat)))) $q)
            (type:check (fn i (Refl i)) (Pi i Nat (Id Nat i (+ $n i))))
            (let $v (amb 0 1) (let $_ (unify $k $v) (run $q))))
    """, ["[(Typed (lists::List Nat))]",
          "[(Checked (Pi Nat (Id Nat (idx 0) (idx 0)))), (Rejected endpoints "
          "(type:check (Lam (Refl (idx 0))) (Pi Nat (Id Nat (idx 0) (+ 1 (idx 0))))))]"])
    check("""
        (: Crate (Inductive 1 (Pi T (Sort 1) (Sort 1))
           (Constructors (wrap (Pi T (Sort 1) (Pi t T (Pi B (Sort 0) (Crate T))))))))
        (: (Levels Crate) (FromParameter 0))
        !(type:infer (wrap (Sort 1) (Sort 0) Bool))
        !(type:infer (wrap (Sort 1) (Sort 0) (Sort 0)))
    """, ["[(Typed (Crate (Sort 1)))]",
          "[(Rejected type-mismatch (type:infer (wrap (Sort 1) (Sort 0) (Sort 0))))]"])
    box = """(: Box (Inductive 1 (Pi A (Sort 0) (Sort 0))
               (Constructors (pack (Pi A (Sort 0) (Pi a A (Box A)))))))\n"""
    check(box + """
        !(type:infer (pack (Sort 0) Bool))
        (: (Levels Box) (FromParameter 0))
        !(type:infer (pack Bool))
        !(type:infer (pack (Sort 3) (Sort 2)))
        !(type:infer (pack (Sort 0) (Sort 0)))
        !(type:infer (fn A (Sort 0) (fn x A (pack x))))
        !(type:normal (IndG Box (Params (Sort 0)) (fn b Nat)
             (Cases (Case pack (fn t zero))) (Indices) (pack (Sort 0) Bool)))
    """, ["[(Rejected type-mismatch (type:infer (pack (Sort 0) Bool)))]",
          "[(Typed (Box (Sort 0)))]", "[(Typed (Box (Sort 3)))]",
          "[(Rejected type-mismatch (type:infer (pack (Sort 0) (Sort 0))))]",
          "[(Typed (Pi (Sort 0) (Pi (idx 0) (Box (idx 1)))))]", "[(Normal Nat zero)]"])
    check(box + "(: (Levels Box) (FromParameter 1)) !(type:infer Box)",
          ["[(InvalidSignature (Levels Box) level-parameter)]"])
    check("(: Bad (Inductive 0 (Sort 0) (Constructors (mk (Pi f (Pi b Bad Nat) Bad)))))"
          " !(type:infer Bad)", ["[(InvalidSignature Bad negative-occurrence)]"])
    jobs = example.with_name("before_sending.metta").read_text()
    receipt = ("[(Meeting (Page () waiting) (Done J2 42) (Done J1 42) ((Sent J2 42)) "
               "(Committed ((Sent J2 42))) ((Slot) (Tool old)) (Committed ((Tool new))) "
               "stale revoked unauthorized (Committed ((Sent J1 42))) spent "
               "((Tool new) (Sent J1 42)))]")
    check(jobs, [receipt])
    # Reverse the actual arrivals while leaving both reply values unchanged.
    def swap(text, a, b):
        return text.replace(a, "TEMP").replace(b, a).replace("TEMP", b)
    check(swap(jobs, "$x 42", "$y 42"), [swap(receipt, "J1", "J2")])
    print(f"PASS: {tests} Relay open observations and sequence projections")


if __name__ == "__main__":
    main()
