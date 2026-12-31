"""An ordinary Relay read, its checked meaning and its Transform request.

Both endpoints execute ordinary Relay. Use --direct to choose a second
build for the comparison. By default one executable runs both endpoints.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from ordinary_checks import nat_sexp, parse_sexps

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/tcalc"))
from guest_derivations import forms

SOURCE = ROOT / "langdef/definitions/Relay.module"
EXAMPLE = ROOT / "examples/relay/observations/standing_readings.metta"
RECEIVER = EXAMPLE.with_name("deliver_readings.metta")
JOIN = EXAMPLE.with_name("standing_join.metta")
TAKE = EXAMPLE.with_name("standing_take.metta")
PROBE = EXAMPLE.with_name("standing_probe.metta")
JOIN_CASES = Path(__file__).with_name("standing_join_cases.metta")
MANIFEST = ROOT / "lib/relay/modules.metta"
GUEST = ROOT / "lib/relay_guest.metta"
GSLT = ROOT / "lib/relay/gslt_source.metta"
GUEST_FILES = (GSLT, GUEST)
REQUEST = EXAMPLE.read_text().split("!(bind! &ordinary", 1)[0]
DATA = Counter({("north", 8): 1, ("east", 8): 1, ("south", 5): 1})


def invoke(binary, args, cwd=ROOT):
    p = subprocess.run([binary, *args], cwd=cwd, text=True, capture_output=True, timeout=120)
    if p.returncode or p.stderr:
        raise AssertionError((p.returncode, p.stdout[-300:], p.stderr[:300]))
    return p.stdout


def relay(binary, code, *opts, cwd=ROOT):
    return invoke(binary, ["--quiet", "--lang", "relay", *opts, "-e", code], cwd).splitlines()


def local_guest(folder):
    # A program can supply a module beside its own source. Use exactly
    # this checkout's guest definition with the selected compiler host.
    [line] = [s for s in MANIFEST.read_text().splitlines() if s.startswith("(module guest ")]
    (folder / "modules.metta").write_text(line + "\n")
    for path in GUEST_FILES:
        (folder / path.name).symlink_to(path)


def check(binary, code, *expect):
    got = relay(binary, code, "--relay-text", "source", SOURCE)
    if got != [f"[{s}]" for s in expect]:
        raise AssertionError((expect, [s[:200] for s in got]))
    return len(got)


def presentations(binary):
    sexpr, indented = EXAMPLE.read_text(), EXAMPLE.with_suffix(".indent.metta").read_text()
    n = 0
    for args in (("--print-syntax", "atoms"), ()):
        opts = ("--relay-text", "source", SOURCE, *args)
        a = relay(binary, sexpr, *opts)
        b = relay(binary, indented, "--syntax", "indent", *opts)
        if not a or a != b:
            raise AssertionError((a[:3], b[:3]))
        if not args and a != [
            "[(Readings (6 9 9) True False)]", "[(NeedsExpansion 22 21)]", "[(Outside program)]",
            "[(Delivery ((Published north 9)) revoked unauthorized ((Sample north 8)) "
            "(Committed ((Published north 9))) ((Published north 9)))]",
        ]:
            raise AssertionError(a)
        n += 1
    for pair in (JOIN, TAKE):
        expected = relay(binary, pair.read_text(), "--print-syntax", "atoms")
        for syntax, file in (("indent", pair.with_suffix(".indent.metta")), ("sexpr", pair)):
            if not expected or relay(binary, file.read_text(), "--syntax", syntax,
                                     "--print-syntax", "atoms") != expected:
                raise AssertionError((syntax, file.name, "changed join"))
            n += 1
    return n


def policies(binary):
    return check(binary, """
!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
(= (ask (Guest $id $ops $eval) $claim)
   (case ($eval (quote (Query Check $claim 60000)))
     (((Checked $ok) Yes) ((NotDerived $no) No) ($other $other))))
(= (decisions $name)
  (let* (((Book $open) &book) ($lang ($open (Open $name))))
    (map-atom (quote (
      (apart True False)
      (apart False True)
      (apart True True)
      (apart zero (succ zero))
      (apart (Fn (fn x (Return x))) (Fn (fn y (Return y))))
      (apart (Fn (fn x (Return x))) (Fn (fn y (Return zero))))
      (apart (Fn (fn x (Return x))) zero)
      (apart (Held (Return zero)) (Held Fail))
      (apart (Pair zero True) (Pair zero False))
      (run EmptyTable Start (Guard True False (Return zero)) (NoneLeft Start))
      (lookup (Bind True zero (Bind False (succ zero) EmptyTable)) False (succ zero))
      (missing (Bind True zero EmptyTable) False)
      (missing (Bind True zero EmptyTable) True)
      (lookup (Bind True zero (Bind True (succ zero) EmptyTable)) True zero)
      (run EmptyTable Start (Plus (Return (succ zero)) (Return (succ zero)))
           (Answer (succ (succ zero)) Start))
      (run EmptyTable Start (Plus (Return (succ zero)) (Return (succ zero))) (Answer zero Start))
      (run EmptyTable Start (Plus (Return zero) (Return True)) (Answer True Start))
      (run EmptyTable Start (Plus (Return zero) (Return True))
           (Answer (Held (AddValues zero True)) Start))
      (run EmptyTable Start (Plus (Return (succ zero)) (Return zero))
           (Answer (Held (AddValues (succ zero) zero)) Start))
      (run EmptyTable Start (Plus (Return True) Fail) (NoneLeft Start))
      (run EmptyTable Start (CasesNat (succ True) Fail (fn a (Return a)) (fn u Fail))
           (Answer True Start))
      (nonNumber HeadOnly (succ True))
      (nonNumber WholeNumeral (succ True))
      (nonNumber WholeNumeral (Fn (fn x (Return x))))
      (nonNumber HeadOnly (Rec (fn f (fn x (Return x)))))
      (nonNumber WholeNumeral (Held (Return zero)))
      (nonNumber WholeNumeral (succ (succ zero)))
      (run EmptyTable Start (Plus (Choose (Return zero) (Return zero)) (Return (succ zero)))
           (Both (Answer (succ zero) Start) (Answer (succ zero) Start)))
      (run EmptyTable Start (Plus (Return (succ zero)) (AskFor zero (fn x (Return x))))
           (Wait zero (fn x (Inside (Return x) (BindFrame (fn b (AddValues (succ zero) b)) Here))) Start))))
      $q (ask $lang $q))))
!(decisions "Ordinary")
!(decisions "ArgumentFirst")
""", *["(Yes Yes No Yes No Yes Yes Yes Yes Yes Yes Yes No No Yes No No Yes No Yes Yes "
       "No Yes Yes Yes Yes No Yes Yes)"] * 2)


def boundaries(binary):
    return check(binary, REQUEST + """
(wrong x unsupported)
(open $x 2)
(nested a (succ zero))
(negative c -1)
(= (probe $q)
   (case (guest:project (Space &self (warmer)) $q 35)
      (((Projection $worker $t) Ready) ($other $other))))
!(probe (quote (match &self (temperature $a $b) (warmer $b))))
!(probe (quote (transform &self (take (temperature $a $b)) (warmer $b))))
!(probe (quote (transform &self (temperature $a $b) (warmer $a))))
!(probe (quote (transform &self (temperature $a $a) (warmer $a))))
!(probe (quote (transform &self (temperature x $b) (warmer $b))))
!(probe (quote (transform &other (temperature $a $b) (warmer $b))))
!(probe (quote (transform &self (unknown $a $b) (warmer $b))))
!(probe (quote (transform &self (wrong $a $b) (warmer $b))))
!(probe (quote (transform &self (open $a $b) (warmer $b))))
!(probe (quote (transform &self (negative $a $b) (warmer $b))))
!(probe (quote (transform &self (nested $a $b) (warmer $b))))
!(probe (quote (transform &self (temperature $a $b) (let $n 2 (+ $b $n)))))
!(probe (quote (transform &self (temperature $a $b) (fn v (+ $b v)))))
!(probe (quote (transform &self ($head $a $b) (warmer $b))))
!(let $r (probe $q) (Probe (get-metatype $q) $r))
!(let $r (probe (quote (match &self $h $q))) (Probe (get-metatype $h) $r))
!(guest:program (Equations ()) (quote (+ (+ 1 1) 3)) 4)
!(guest:program (Equations ()) (quote (+ 1 4)) -1)
!(car-atom (guest:program (Equations ()) (quote (+ 1.0 4)) 10))
!(car-atom (guest:program (Equations ()) (quote (+ -2 4)) 10))
!(guest:program (Equations ()) (quote (+ 1000000000000 1)) 8)
""", "Ready", "Ready", "(Outside program)", "(Outside pattern)", "(Outside pattern)",
          "(Outside query)", "Ready", *["(Outside column)"] * 4, "Ready", "Ready", "(Outside pattern)",
          "(Probe Variable (Outside query))", "(Probe Variable (Outside pattern))",
          "(NeedsExpansion 5 4)", "(Outside budget)", "Untranslated", "Untranslated",
          "(NeedsExpansion 1000000000001 8)")


def joined_boundaries(binary):
    return check(binary, """
!(import! &self guest)
(a north 1)
(a north 1)
(a south 3)
(b north 2)
(b north 2)
(flag north True)
(flag north True)
(flag south False)
(report north (Pair True 3))
(unbound north (Pair 1 $unknown))
(negative north (Pair 2 -1))
(huge north (Pair 1000000000000 False))
(= (probe $q $budget)
   (case (guest:project (Space &self ()) $q $budget)
     (((Projection $worker $t) Ready) ($other $other))))
!(probe (quote (transform &self (, (a $p $x) (b $p $y)) (+ $x $y))) 20)
!(probe (quote (transform &self (, (a $p $x) (b $p $y)) (+ $x $y))) 21)
!(probe (quote (match &self (, (a $p $x) (b $other $y)) (+ $x $y))) 600)
!(probe (quote (match &self (, (a $p $x) (b $p $x)) 0)) 600)
!(probe (quote (match &self (, (a p $x) (b p $y)) 0)) 600)
!(probe (quote (match &self (, (a $p $x) (b $p $y)) (+ $x $z))) 600)
!(probe (quote (match &self (, (a $p $x) (b $p $y)) $p)) 600)
!(probe (quote (transform &self (, (read (a $p $x)) (read (b $p $y))) (Pair $x $y))) 600)
!(probe (quote (transform &self (, (take (a $p $x)) (b $p $y)) (Pair $x $y))) 600)
!(probe (quote (transform &self (, (a $p $x) (take (b $p $y))) (Pair $x $y))) 17)
!(probe (quote (transform &self (, (take (a $p $x)) (take (a $p $y))) (Pair $x $y))) 10)
!(probe (quote (match &self (, (take (a $p $x)) (b $p $y)) (Pair $x $y))) 600)
!(probe (quote (match &self (read (a $p $x)) $x)) 600)
!(probe (quote (match &self (flag $p $x) (if $x 1 0))) 1)
!(probe (quote (match &self (report $p $x) $x)) 2)
!(probe (quote (transform &self (, (a $p $x) (unbound $p $y)) $x)) 42)
!(probe (quote (transform &self (, (negative $p $x) (a $p $y)) $y)) 42)
!(probe (quote (transform &self (huge $p $x) $x)) 42)
!(probe (quote (match &self (, (a $p $p) (b $p $y)) $y)) 42)
!(probe (quote (transform &self (, (a $p $x) (flag $p $on)) (if $on $x 0))) 10)
!(guest:readings "" "" 0)
!(guest:readings "" "" -1)
!(guest:readings "" (quote Raw) 2)
!(guest:readings "" "" 2 Other)
""", "(NeedsExpansion 21 20)", "Ready", *["(Outside pattern)"] * 3,
          "(Outside program)", "(Outside program)", "Ready", "Ready", "(NeedsExpansion 18 17)",
          "Ready", "(Outside pattern)", "(Outside pattern)",
          "Ready", "(NeedsExpansion 3 2)", "(Outside column)", "(Outside column)",
          "(NeedsExpansion 1000000000000 42)", "(Outside pattern)", "(NeedsExpansion 12 10)",
          "(Pending budget)", "(Outside budget)", "(Outside document)", "(Outside observation)")


def projection_cuts(binary):
    # A pause can fall between collecting the source facts and running
    # the join. Compare whole documents against independent fresh reads.
    code = """
!(import! &self guest)
!(bind! &s (new-space))
!(add-atom &s (a north 1))
!(add-atom &s (b north 2))
(= (probe)
   (let (Projection $fn $text)
     (guest:project (Space &s ()) (quote (transform &self (, (a $p $x) (b $p $y)) (Pair $x $y))) 64)
     $text))
(= (reading $page)
   (case $page
     (((Page ($text) $end) (Snapshot (== $text &entry) (== $text &fresh)))
      ($other $other))))
!(bind! &entry (probe))
!(bind! &job (work:live (probe)))
!(bind! &first (take &job 1 CUT))
!(EDIT)
!(bind! &fresh (probe))
!(let $result (if (== &first (Page () paused)) (take &job 1) &first)
   (Cut (== &entry &fresh) (reading $result)))
"""
    seen = set()
    n = 0
    for edit in ("!(add-atom &s (a north 1))", "!(remove-atom &s (b north 2))", ""):
        for cut in (1, 1220, 1260, 1400, 1800, 6000):
            [got] = relay(binary, code.replace("CUT", str(cut)).replace("!(EDIT)", edit))
            if not edit:
                assert got == "[(Cut True (Snapshot True True))]", (edit, cut, got)
            else:
                # The edit may precede the first read or follow the
                # last one. Any mix of two revisions must be refused.
                allowed = {"[(Cut False invalidated)]", "[(Cut False (Snapshot False True))]",
                           "[(Cut False (Snapshot True False))]"}
                assert got in allowed, (edit, cut, got)
                seen.add(got)
            n += 1
    assert {"[(Cut False invalidated)]", "[(Cut False (Snapshot False True))]"} <= seen, seen
    return n


def arithmetic(binary):
    from ordinary_guest import eval_program, frontier_answers, verify_program_ast

    cases = [(f"(+ {i} {j})", [i + j]) for i in range(4) for j in range(4)]
    cases.extend([
        ("(+ (amb 1 1) (amb 2 3))", [3, 3, 4, 4]),
        ("(let $v (amb 1 2) (+ $v $v))", [2, 4]),
        ("(App (fn x (+ 2 x)) 5)", [7]),
        ("(App (App (fn x (fn y (+ x y))) 3) 2)", [5]),
        ("(+ (empty) 3)", []),
        ("(+ 4 (empty))", []),
        ("(amb 5 (+ True 0))", [5, ("Held", ("AddValues", True, "zero"))]),
        ("(+ (amb 1 1) True)", [("Held", ("AddValues", nat_sexp(1), True))] * 2),
        ("(+ (succ True) False)", [("Held", ("AddValues", ("succ", True), False))]),
        ("(let $v (+ True 0) 7)", [7]),
        ("(+ (Pair 0 0) 1)", [("Held", ("AddValues", ("Pair", "zero", "zero"), nat_sexp(1)))]),
        ("(if True 2 (+ True 0))", [2]),
    ])
    program = """!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
!(bind! &ord (let (Book $open) &book ($open (Open "Ordinary"))))
!(bind! &arg (let (Book $open) &book ($open (Open "ArgumentFirst"))))
(= (reading (Guest $id $ops $eval) $p)
  (let* (((Inferred $name $claim $proof) ($eval (quote (Query Infer (run EmptyTable Start $p) 300000))))
         ($answer (index-atom $claim 4)))
    (if (== (Checked $id) ($eval (quote (Query (Replay $proof) $claim 300000)))) $answer Unchecked)))
(= (test (Program $p)) (Trial $p (reading &ord $p) (reading &arg $p)))
"""
    for expr, _ in cases:
        program += f"!(test (guest:program (Equations ()) (quote {expr}) 40))\n"
    program += """
!(test (guest:program (Equations (quote ((= (+ $x $y) $x)))) (quote (+ 4 5)) 9))
"""
    rows = relay(binary, program, "--relay-text", "source", SOURCE)
    for (expr, values), row in zip([*cases, ("custom +", [4])], rows, strict=True):
        [(trial, p, a, b)] = parse_sexps(row[1:-1])
        verify_program_ast(p)
        if trial != "Trial" or a != eval_program(p) or b != eval_program(p, arg_first=True):
            raise AssertionError((expr, row))
        want = Counter(nat_sexp(x) if type(x) is int else x for x in values)
        if Counter(frontier_answers(a)) != want or Counter(frontier_answers(b)) != want:
            raise AssertionError((expr, row, want))
    return len(rows)


def requests(binary, cwd=ROOT):
    # The Relay library writes the entire piece to put in the Space.
    # No rule, operand or continuation is supplied by the test driver.
    code = REQUEST.replace("&query 22", "&query 40") + """
!(let (Projection $worker $text) &plan $text)
(= (emit $query)
   (let (Projection $p $t) (guest:project (Space &self (warmer)) $query 40) $t))
!(emit (quote (match &self (temperature $a $b) (warmer $b))))
!(emit (quote (transform &self (take (temperature $a $b)) (warmer $b))))
!(emit (quote (transform &self (unknown $a $b) (warmer $b))))
!(emit (quote (transform &self (temperature $a $b) (let $n 2 (+ $n $b)))))
!(emit (quote (transform &self (temperature $a $b) (App (fn y (+ $b y)) 1))))
!(emit (quote (transform &self (temperature $a $b) (let $b 3 (warmer $b)))))
!(emit (quote (transform &self (temperature $a $b) (amb $b $b))))
!(emit (quote (transform &self (temperature $a $b) (+ False $b))))
!(add-atom &self (temperature north 8))
!(emit &query)
!(emit (quote (transform &self (take (temperature $a $b)) (warmer $b))))
"""
    names = ("warm", "match", "take", "empty", "bind", "capture", "shadow", "twice", "bad",
             "duplicate", "consume")
    rows = relay(binary, code, cwd=cwd)
    jobs = {}
    for name, row in zip(names, rows, strict=True):
        [text] = json.loads(row)
        if not isinstance(text, str) or not text:
            raise AssertionError((name, row[:140]))
        jobs[name] = text
    if jobs["warm"] != jobs["match"]:
        raise AssertionError("match and read-only transform should send the same request")
    return jobs


def number(n):
    v = ('"Zero"',)
    for _ in range(n):
        v = ('"Succ"', v)
    return v


def expected_rows(label, shifted):
    facts = DATA.copy()
    if label in ("duplicate", "consume"):
        facts["north", 8] += 1
    if label == "empty":
        facts.clear()
    rows = Counter()
    for (place, n), copies in facts.items():
        key = json.dumps(place)
        if label not in ("take", "consume"):
            rows["sample", '"temperature"', ("item", key, number(n))] += copies
        delta = (2 if label == "bind" else 1) + int(shifted)
        value = 3 if label == "shadow" else n
        answer = ('"Answer"', number(value + delta), ('"Start"',))
        if label == "twice":
            leaf = ('"Answer"', number(n), ('"Start"',))
            answer = ('"Both"', leaf, leaf)
        rows["seen", key, answer] += copies
    return rows


def observe(machine, image, job, budget, *, store=False):
    [line] = relay(machine, f"""
!(transform:outcomes (str:concat (document:text &image) (document:text &job)) "budget={budget}")
""", "--relay-text", "image", image, "--relay-text", "job", job)
    [trace] = forms(line[1:-1])
    if not trace or trace[-1][0] != "explored":
        raise AssertionError(line[:200])
    outcomes = [s[1:] for s in trace if s[0] == "outcome"]
    meter = dict(trace[-1][1:])
    suffix = " Store" if store else ""
    program = RECEIVER.read_text().replace(" 600000)", f" {budget}{suffix})")
    [line] = relay(machine, program, "--relay-text", "image", image, "--relay-text", "job", job,
                   cwd=job.parent)
    [report] = forms(line[1:-1])
    if meter["finished"] != "true" or meter["cycle"] != "false":
        if report != ("Pending", meter["states"], meter["work"], meter["cycle"]):
            raise AssertionError((report, meter))
    else:
        counts = Counter()
        published = []
        for state in outcomes:
            tags = {r[0] for r in state}
            if tags & {"goal", "under"}:
                counts["Unproved"] += 1
            elif "post" in tags:
                counts["Withheld"] += 1
            elif "done" in tags:
                result = ("Delivered", tuple(r for r in state if r[0] == "seen"))
                if store:
                    result += (("Remaining", tuple(r for r in state if r[0] == "sample")),)
                published.append(result)
            else:
                counts["Waiting"] += 1
        expected = ("Report", tuple(published),
                    *((k, str(counts[k])) for k in ("Unproved", "Withheld", "Waiting")))
        if report != expected:
            raise AssertionError((str(report)[:230], str(expected)[:230]))
    return outcomes, meter


def run_direct(machine, image, job, label, shifted):
    outcomes, meter = observe(machine, image, job, 600000)
    if meter["finished"] != "true" or meter["cycle"] != "false":
        raise AssertionError((label, meter))
    # A failed premise can leave a goal beside another successful
    # derivation. No prefix of such a branch is an answer.
    completed = []
    for state in outcomes:
        if ("done",) not in state:
            if not any(r[0] in ("goal", "under") for r in state):
                raise AssertionError((label, "inactive receiver", str(state)[:170]))
            continue
        if state.count(("done",)) != 1 or sum(r[0] == "whenever" for r in state) != 3:
            raise AssertionError((label, "receiver count"))
        completed.append(Counter(r for r in state if r[0] not in ("done", "whenever")))
    want = [] if label == "bad" else [expected_rows(label, shifted)]
    if not outcomes or completed != want:
        raise AssertionError((label, "terminal stores", str(completed)[:240], str(want)[:240]))
    return len(outcomes) - len(completed)


def late_withdrawal(machine, image, job):
    # This receiver can withdraw one copy only after collection. Replay
    # all orders. Two reads remain possible, but only one take can commit.
    app = REQUEST.replace("(temperature south 5)", "").replace("(temperature east 8)", "(temperature north 8)")
    jobs = relay(machine, app + """
!(let (Projection $w $text) &plan $text)
!(let (Projection $w $text) (guest:project (Space &self (warmer))
    (quote (transform &self (take (temperature $a $b)) (warmer $b))) 22) $text)
""", cwd=job.parent)
    withdraw = '(await (xs. (k. (n. (clauses (read (pending xs k)) (take (sample "temperature" (item "north" n))) (make (withdrawn)))))))'
    same = ("seen", '"north"', ('"Answer"', number(9), ('"Start"',)))
    original = ("sample", '"temperature"', ("item", '"north"', number(8)))
    for take, line in zip((False, True), jobs, strict=True):
        [payload] = json.loads(line)
        job.write_text(payload + withdraw)
        outcomes, meter = observe(machine, image, job, 600000)
        if meter["finished"] != "true" or meter["cycle"] != "false":
            raise AssertionError(meter)
        stores = Counter()
        for state in outcomes:
            if any(r[0] in ("goal", "under") for r in state):
                if ("done",) in state:
                    raise AssertionError(state)
                continue
            if any(r[0] == "seen" and r != same or r[0] == "sample" and r != original for r in state):
                raise AssertionError(state)
            stores[state.count(("withdrawn",)), state.count(("done",)), state.count(same),
                   state.count(original), sum(r[0] == "post" for r in state)] += 1
        want = [(0, 1, 2, 0), (1, 0, 1, 0)] if take else [(0, 1, 2, 2), (1, 1, 2, 1)]
        if stores != Counter((*s, 1 - s[1]) for s in want):
            raise AssertionError((take, stores))


def joined_jobs(machine, folder):
    rows = relay(machine, JOIN_CASES.read_text(), cwd=folder)
    tasks = [json.loads(row)[0] for row in rows]
    assert len(tasks) == 9 and all(isinstance(t, str) and t for t in tasks)
    # A match, a read-only transform, and an explicit pair of reads.
    assert tasks[0] == tasks[1] == tasks[2]
    return [tasks[0], *tasks[3:]]


def joined_execution(machine, image, job, tasks, shifted):
    # The producer and the receiver run in one Relay process here.
    rows = relay(machine, JOIN.read_text(), "--relay-text", "image", image, cwd=job.parent)
    if rows != [
        "[(Selection ((Pair 2 True) (Pair 2 True)) ((Pair 0 False) (Pair 2 True) (Pair 2 True)))]",
        "[(Compared saved 2 (AtEntry True) (AfterEdit False))]",
        "[(Compared fresh 3 (AtEntry False) (AfterEdit True))]",
    ]:
        raise AssertionError(rows)

    pair, yes = '"Pair"', ('"Yes"',)
    # Cartesian multiplicity, self-read, shadowing, no partner, nested
    # pairs, Boolean dispatch, and a single pair of live dependencies.
    expected = ([(pair, number(1), yes)] * 4, [(pair, number(2), number(2))],
                [number(6 + int(shifted))] * 2, [], [(pair, number(1), (pair, yes, number(0)))],
                [number(2)] * 2, [number(2)])
    for payload, values in zip(tasks, expected, strict=True):
        job.write_text(payload)
        outcomes, meter = observe(machine, image, job, 600000)
        assert meter["finished"] == "true" and meter["cycle"] == "false"
        want = Counter(t for t in forms(payload) if t[0] == "sample")
        for value in values:
            want["seen", '"north"', ('"Answer"', value, ('"Start"',))] += 1
        completed = []
        for state in outcomes:
            if any(row[0] in ("goal", "under") for row in state):
                assert ("done",) not in state
                continue
            assert state.count(("done",)) == 1
            completed.append(Counter(t for t in state if t[0] not in ("whenever", "done")))
        if completed != [want]:
            raise AssertionError((completed, want))

    # The sample is removed only after selection. Each side can block a
    # post independently. A later withdrawal cannot undo a publication.
    for tag in ("only", "meta"):
        job.write_text(tasks[-1] + f"""
(await (xs. (k. (n. (clauses (read (pending xs k))
   (take (sample "{tag}" (item "north" n))) (make (withdrawn)))))))
""")
        outcomes, meter = observe(machine, image, job, 600000)
        assert meter["finished"] == "true" and meter["cycle"] == "false"
        states = Counter()
        for state in outcomes:
            tags = Counter(row[0] for row in state)
            if tags["goal"] or tags["under"]:
                assert not tags["done"]
                continue
            states[tags["withdrawn"], tags["seen"], tags["done"], tags["post"]] += 1
        assert states == Counter([(0, 1, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1)]), (tag, states)
    return len(tasks) + 2


def possible_batches(rows, right, first, second, earlier=()):
    # Independent finite oracle. Indices distinguish equal copies.
    # No producer can make more jobs in this fragment.
    enabled = False
    for i, (src, key, x) in enumerate(rows):
        if src != "a":
            continue
        for j, (dst, site, y) in enumerate(rows):
            if dst != right or key != site or i == j:
                continue
            enabled = True
            rest = tuple(row for k, row in enumerate(rows)
                         if not (first == "take" and k == i or second == "take" and k == j))
            yield from possible_batches(rest, right, first, second, (*earlier, ("won", key, x, y)))
    if not enabled:
        yield tuple(sorted((*earlier, *(("left", *row) for row in rows))))


def stored(tag, key, value):
    return "sample", json.dumps(tag), ("item", json.dumps(key), number(int(value)))


def store_observation(result):
    if result[0] == "left":
        return stored(*result[1:])
    _, key, x, y = result
    pair = ('"Pair"', number(int(x)), number(int(y)))
    return "seen", json.dumps(key), ('"Answer"', pair, ('"Start"',))


def consuming_jobs(machine, folder):
    # Compare the live firing order to all possible observations,
    # including the final store. The second partner need not be unique.
    for right, lefts, rights in (
        ("a", "1", ""), ("a", "11", ""), ("a", "12", ""), ("a", "112", ""),
        ("a", "11111", ""), ("b", "1", "2"), ("b", "11", "2"), ("b", "1", "23"),
        ("b", "12", "23"), ("b", "1", ""), ("b", "", "2"),
    ):
        facts = tuple(("a", "bay", x) for x in lefts) + tuple(("b", "bay", y) for y in rights)
        if right == "b":
            facts += (("a", "west", "3"), ("b", "east", "2"))
        for first, second in (("read", "take"), ("take", "read"), ("take", "take")):
            ports = f"(, ({first} (a $p $x)) ({second} ({right} $p $y)))"
            program = "!(import! &self guest)\n" + "".join(f"({a} {k} {v})\n" for a, k, v in facts)
            program += f"""
!(let (Projection $fn $text)
   (guest:project (Space &self ()) (quote (transform &self {ports} (Pair $x $y))) 64) $text)
!(transform &self {ports} (won $p $x $y))
!(match &self (a $p $x) (left a $p $x))
!(match &self (b $p $x) (left b $p $x))
"""
            job, *live = relay(machine, program, cwd=folder)
            [text] = json.loads(job)
            actual = tuple(sorted(x for line in live for x in forms(line[1:-1].replace(", ", " "))))
            possible = set(possible_batches(facts, right, first, second))
            assert actual in possible, (ports, facts, actual, possible)
            expected = {tuple(sorted(map(store_observation, result))) for result in possible}
            yield text, expected


def consuming_execution(machine, image, job, tasks, shifted):
    a, b = 3 + int(shifted), 5 + int(shifted)
    total = 4 + int(shifted)
    observed = relay(machine, TAKE.read_text(), "--relay-text", "image", image, cwd=job.parent)
    assert observed == [
        f"[(Runs award ((Batch ({a}) (Left 2)) (Batch ({b}) (Left 2))))]",
        "[(Runs alone ((Batch () (Left 1))))]",
        f"[(Runs witnessed ((Batch ({total} {total}) (Left 1))))]",
        f"[(Runs paired ((Batch ({total}) (Left 1))))]",
        "[(Original 3)]",
    ], observed
    for text, expected in tasks:
        job.write_text(text)
        states, meter = observe(machine, image, job, 600000, store=True)
        assert meter["finished"] == "true" and meter["cycle"] == "false"
        batches = []
        for state in states:
            if any(row[0] in ("goal", "under") for row in state):
                assert ("done",) not in state
                continue
            assert state.count(("done",)) == 1
            batches.append(tuple(sorted(r for r in state if r[0] not in ("whenever", "done"))))
        assert set(batches) == expected and len(batches) == len(expected), (batches, expected)
    return len(tasks)


def consuming_withdrawal(machine, image, job):
    # Change a source after proof search and before publication. With
    # either leg missing, neither take may spend the surviving input.
    def prepare(body):
        [out] = relay(machine, f"""
!(import! &self guest)
(a bay 1) (b bay 2)
!(let (Projection $fn $text) (guest:project (Space &self ())
   (quote (transform &self (, (take (a $p $x)) (take (b $p $y))) {body})) 6) $text)
""", cwd=job.parent)
        return json.loads(out)[0]

    text = prepare("(Pair $x $y)")
    for tag, survivor in (("a", stored("b", "bay", 2)), ("b", stored("a", "bay", 1))):
        job.write_text(text + f"""
(await (p. (v. (o. (t. (k. (x. (clauses
  (read (post p v o t k)) (take (sample "{tag}" (item p x))) (make (withdrawn))))))))))
""")
        states, meter = observe(machine, image, job, 600000, store=True)
        assert meter["finished"] == "true" and meter["cycle"] == "false"
        after = []
        for s in states:
            if ("withdrawn",) in s:
                assert not any(t[0] in ("done", "seen") for t in s) and any(t[0] == "post" for t in s)
                after.append([t for t in s if t[0] == "sample"])
        assert after == [[survivor]], after

    # A stuck expression is inspectable in an ordinary run. It cannot
    # pay for a take, even inside a pair or beside a successful branch.
    blocked = ["(+ False $x)", "(Pair $x (+ False $y))", "(amb $x (+ False $y))"]
    for body in blocked:
        job.write_text(prepare(body))
        states, meter = observe(machine, image, job, 600000, store=True)
        assert states and meter["finished"] == "true" and meter["cycle"] == "false"
        for s in states:
            assert any(t[0] in ("goal", "under") for t in s) and not any(t[0] in ("done", "seen", "post") for t in s), (body, s)
            assert {t for t in s if t[0] == "sample"} == {stored("a", "bay", 1), stored("b", "bay", 2)}
    return 2 + len(blocked)


def interruptions(machine, image, job):
    # The second question uses the continuation produced by the first
    # one. A subsequent change of the recorded reply must prevent reuse.
    start, zero, one, two = '("Start")', '("Zero")', '("Succ" ("Zero"))', '("Succ" ("Succ" ("Zero")))'
    wait = f'("Plus" ("Return" {one}) ("AskFor" {zero} (v. ("Return" v))))'
    first = f'(run ("EmptyTable") {start} {wait} $w)'
    second = f'(resume ("Bind" {zero} {two} ("EmptyTable")) $w $r)'
    stale = f'(resume ("Bind" {zero} {zero} ("EmptyTable")) $r $late)'
    claims = [
        ([first], "$w", "wait"),
        ([first, second], "$r", ('"Answer"', number(3), ('"Read"', number(0), number(2), ('"Start"',)))),
        ([first, second, stale], "$late", None),
        ([first, f'(resume ("Bind" {zero} ("Yes") ("EmptyTable")) $w $r)'], "$r",
         ('"Answer"', ('"Held"', ('"AddValues"', number(1), ('"Yes"',))),
          ('"Read"', number(0), ('"Yes"',), ('"Start"',)))),
        (['(run ("EmptyTable") ("Start") ("AddValues" ("Succ" ("Yes")) ("No")) $f)'], "$f",
         ('"Answer"', ('"Held"', ('"AddValues"', ('"Succ"', ('"Yes"',)), ('"No"',))), ('"Start"',))),
        (['(run ("EmptyTable") ("Start") ("AddValues" ("Zero") $unknown) $f)'], "$f", None),
        (['(project ("Choose" ("Fail") ("Return" ("Pair" ("Yes") ("Zero")))) $f)'], "$f",
         ('"Both"', ('"NoneLeft"', ('"Start"',)),
          ('"Answer"', ('"Pair"', ('"Yes"',), number(0)), ('"Start"',)))),
        ([f'(project {wait} $f)'], "$f", None),
        (['(project ("Return" ("Fn" (x. ("Return" x)))) $f)'], "$f", None),
        (['(run ("EmptyTable") ("Start") ("Guard" ("Yes") ("No") ("Return" ("Zero"))) $f)'],
         "$f", ('"NoneLeft"', ('"Start"',))),
        (['(run ("EmptyTable") ("Start") ("Guard" ("Fn" (x. ("Return" x))) '
          '("Fn" (y. ("Return" y))) ("Return" ("Zero"))) $f)'], "$f", ('"Answer"', number(0), ('"Start"',))),
        (['(lookup ("Bind" ("Yes") ("Zero") ("Bind" ("No") ("Succ" ("Zero")) ("EmptyTable"))) ("No") $a)'],
         "$a", number(1)),
        (['(run ("EmptyTable") ("Start") ("Return" ("Missing")) $f)'], "$f", None),
        (['(run ("EmptyTable") ("Start") ("Return" ("Start")) $f)'], "$f", None),
        (['(run ("EmptyTable") ("Start") ("Return" $u) $f)'], "$f", None),
        (['(run ("EmptyTable") ("Start") ("Return" ("Succ" ("Zero") ("Zero"))) $f)'], "$f", None),
        (['(run ("EmptyTable") ("Start") ("Return" ("Fn" (z. ("Return" ("Start"))))) $f)'], "$f", None),
    ]
    for calls, result, want in claims:
        request = f"(answer {result})"
        for call in reversed(calls):
            request = f"(goal {call} (@ {request}))"
        job.write_text(request)
        [line] = relay(machine, '!(transform:outcomes (str:concat (document:text &image) '
                              '(document:text &job)) "budget=600000")',
                       "--relay-text", "image", image, "--relay-text", "job", job)
        [trace] = forms(line[1:-1])
        answers = [r[1][1] for r in trace if r[0] == "outcome" and len(r) == 2 and r[1][0] == "answer"]
        expected = [] if want is None else [want]
        if want == "wait":
            answers = ["wait" if a[0] == '"Wait"' and a[1] == number(0) else a for a in answers]
        if answers != expected or ("finished", "true") not in trace[-1] or ("cycle", "false") not in trace[-1]:
            raise AssertionError((request, answers, want, trace[-1]))
    return len(claims)


def defined_readings(machine, image, module, policy, revised):
    """Compile the same source in Relay and read its answers there."""
    example = EXAMPLE.with_name("defined_readings.metta")
    args = ("--relay-text", "source", module, "--relay-text", "image", image)
    code = example.read_text().replace('"Ordinary"', f'"{policy}"')
    code += """
!(let (Compiled $n $frames $text) &rules (Rules $n))
"""
    got = relay(machine, code, *args)
    values = "7 10 10" if revised else "6 9 9"
    expected = ["[(Pending budget)]", f"[(Readings ({values}))]", "[(Rules 136)]"]
    if got != expected:
        raise AssertionError((policy, revised, [s[:180] for s in got]))
    if policy == "Ordinary" and not revised:
        other = example.with_suffix(".indent.metta")
        def atoms(path, syntax):
            return invoke(machine, ["--lang", "relay", "--syntax", syntax, "--print-syntax", "atoms", path])
        if atoms(example, "sexpr") != atoms(other, "indent"):
            raise AssertionError("different atoms in the two presentations")
        rows = invoke(machine, ["--quiet", "--lang", "relay", "--syntax", "indent", *args, other]).splitlines()
        if rows != expected[:2]:
            raise AssertionError(("indent", rows[:2]))


def checked_program(image, declarations):
    """Match the image with typed ports against the inferences of the same source."""
    program, reference = forms(image.read_text()), forms(declarations.read_text())
    settings = [("step", "one"), ("native-binder", "lam")]
    signature = [row for row in reference if row[0] in ("result-sort", "congruence", "object-signature")]
    if not signature or signature[-1] != ("object-signature",) or program[:2 + len(signature)] != settings + signature:
        raise AssertionError("constructor or binder declarations differ between targets")
    rules = program[2 + len(signature):]
    names = [f'"{row[1]}"' for row in reference if row[0] == "infer"]
    if len(names) != 136 or [row[1] for row in rules if row[1] in names] != names:
        raise AssertionError("every source inference must be present in declaration order")
    modes = {row[1]: (("in", *row[4][1:len(row[2])]), ("out", *row[4][len(row[2]):]))
             for row in reference if row[0] == "mode"}
    checked = set()
    for row in rules:
        if row[0] != "transform" or row[2][0] != "take" or row[-1][0] != "make":
            raise AssertionError(row)
        if row[2][1][0] == "goal":
            head = row[2][1][1][0]
            if head not in modes or row[3] != ("ports", ("0", "1"), *modes[head]):
                raise AssertionError(("port directions or sorts", row))
            checked.add(head)
    if set(modes) - checked:
        raise AssertionError(("missing port guards", set(modes) - checked))
    return settings + rules


def direct(binary, machine, jobs):
    # This caller uses the same public compiler as other languages.
    base = binary.parent.parent if binary.parent.name == "runtime" else binary.parent
    compiler = base / "tools/compile_module.metta"
    if not compiler.is_file():
        raise AssertionError(f"missing compiler in {base.name}")
    inputs = (machine, binary, SOURCE, compiler, *GUEST_FILES, MANIFEST, JOIN, TAKE, JOIN_CASES, RECEIVER)
    before = [sha256(p.read_bytes()).digest() for p in inputs]
    n = blocked = extra = joined = consuming = 0
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        local_guest(folder)
        produced = requests(machine, folder)
        if produced != jobs:
            raise AssertionError("the two Relay hosts exported different jobs")
        tasks = joined_jobs(machine, folder)
        if tasks != joined_jobs(binary, ROOT):
            raise AssertionError("the two Relay hosts exported different joins")
        takes = list(consuming_jobs(machine, folder))
        variant = folder / "Relay.module"
        source = SOURCE.read_text()
        declaration = 'sum("Zero",b,b);'
        if source.count(declaration) != 1:
            raise AssertionError("the revision must change exactly one rule")
        variant.write_text(source.replace(declaration, 'sum("Zero",b,"Succ"(b));'))
        job = folder / "request.tcalc"
        for policy, module in (("Ordinary", SOURCE), ("ArgumentFirst", SOURCE), ("Ordinary", variant)):
            revised = module == variant
            image = folder / f"{policy}{int(revised)}.tcalc"
            invoke(binary, ["--lang", "petta", "--profile", "extended", "--no-results",
                             compiler, image, module, policy, "--checked"], base)
            declarations = folder / "reference.tcalc"
            invoke(binary, ["--lang", "petta", "--profile", "extended", "--no-results",
                             compiler, declarations, module, policy, "--inferences"], base)
            script = checked_program(image, declarations)
            defined_readings(machine, image, module, policy, revised)
            if any(row[0] not in ("transform", "step", "native-binder") for row in script):
                raise AssertionError("expected only transforms and their settings")
            rules = [row[1] for row in script if row[0] == "transform"]
            if not rules or len(rules) != len(set(rules)) or '"SumZero"' not in rules:
                raise AssertionError(rules[:5])
            joined += joined_execution(machine, image, job, tasks, revised)
            consuming += consuming_execution(machine, image, job, takes, revised)
            consuming += consuming_withdrawal(machine, image, job)
            for label, payload in produced.items():
                job.write_text(payload)
                blocked += run_direct(machine, image, job, label, revised)
                n += 1
            outcomes, meter = observe(machine, image, job, 2)
            if meter["finished"] != "false" or any(("done",) in s for s in outcomes):
                raise AssertionError(("cut", meter))
            if not revised:
                late_withdrawal(machine, image, job)
                extra += interruptions(machine, image, job)
            print(policy, "revised" if revised else "original", len(rules), "transforms",
                  sha256(image.read_bytes()).hexdigest()[:16])
    if [sha256(p.read_bytes()).digest() for p in inputs] != before:
        raise AssertionError("an executable or compiler input changed during direct execution")
    print("Transform executable", before[0].hex()[:16])
    print(f"PASS: {joined} joined and structured requests plus saved and fresh runs in each policy")
    print(f"PASS: {consuming} consuming join checks, including late withdrawal and unproved bodies")
    print(f"PASS: {n} direct observations, 4 late withdrawals, 3 cuts, {extra} key and resumption checks, "
          f"{blocked} outcomes with unproved premises")


def probe_lessons(binary):
    """Keep the original receiver across edits. A duplicate cannot create new evidence."""
    digest = sha256(binary.read_bytes()).digest()
    source = PROBE.read_text()
    for value, answer, law in ((5, "(1 7 9)", "Checked"), (4, "(2 5 6)", "Checked"),
                               (9, "Inconsistent", "NoProgram")):
        lesson = source.replace("!(probe-lesson (5))", f"!(probe-lesson ({value}))")
        observed = relay(binary, lesson, cwd=PROBE.parent)
        expected = ("[(Probe (2) (Waiting Quiet Quiet Quiet Quiet) (Before Underdetermined) "
                    "(First 1 Replay 0 Spent Quiet) (Second 1) "
                    f"(Both {answer} {law}) (Withdraw 1 {answer}) "
                    "(Withdraw 1 Replay 0 Underdetermined))]")
        if observed != [expected]:
            raise AssertionError((value, observed))
    if sha256(binary.read_bytes()).digest() != digest:
        raise RuntimeError("executable changed during the lessons")
    print("PASS: standing probes, permission edits, repeated replies, withdrawal and typed predictions",
          digest.hex()[:16])


def delivery_cuts(binary):
    source = Path(__file__).with_name("waking_delivery.metta").read_text()
    before = ("((permit reader) (await (x. (clauses (take (sample x)) (read (permit reader)) "
              "(make (record x))))) (sample hot))")
    receipt = "((permit reader) (record hot))"
    published = "(Page ((Committed (Observed (record hot)))) complete)"
    stopped = "(Page () (interrupted revoked))"
    phases = []
    start = 0
    while True:
        cuts = range(start, start + 32)
        seen = relay(binary, source + "\n" + "\n".join(f"!(cut {i})" for i in cuts))
        for i, row in zip(cuts, seen, strict=True):
            def at(page, facts):
                return f"[(Cut {i} {page} {stopped} True {facts})]"

            if row in (at("(Page () waiting)", before), at("(Page () paused)", before)):
                phases.append(0)
            elif row == at("(Page () paused)", receipt):
                phases.append(1)
            elif row == at(published, receipt):
                phases.append(2)
            else:
                raise AssertionError((i, row))
        if phases[-1] == 2:
            break
        start += len(cuts)
        if start >= 512:
            raise AssertionError("waiting worker failed to finish a single delivery")
    if set(phases) != {0, 1, 2} or phases != sorted(phases):
        raise AssertionError(("lost publication or return boundary", phases))
    print(f"PASS: {len(phases)} revocation cuts, first stored at {phases.index(1)}, "
          f"first returned at {phases.index(2)}")


def revised_predictions(binary):
    """Run the same learner in both directions and restore a withdrawn observation."""
    job = PROBE.with_name("revised_prediction.metta")
    source = job.read_text()
    indented = job.with_suffix(".indent.metta")
    atoms = ["--quiet", "--lang", "relay", "--print-syntax", "atoms"]
    plain = invoke(binary, [*atoms, job])
    assert plain and plain == invoke(binary, [*atoms, "--syntax", "indent", indented])

    def proposed(measurement):
        first, output = {4: ("step", 5), 5: ("twice", 7)}[measurement]
        return (f"[(From (Map (Then {first} step)) (Predict {output}) "
                f"(Proposed ((Prediction 3 {output}))))]")

    for original, revised in ((5, 4), (4, 5), (5, 5)):
        text = source.replace("(Obs &test (5))", "(Obs &test (start))")
        text = text.replace("(Obs &test (4))", f"(Obs &test ({revised}))")
        text = text.replace("(Obs &test (start))", f"(Obs &test ({original}))")
        samples = f"(Samples ((Obs (2) ({revised})) (Obs (1) (3))))"
        if original == revised:
            # The restored formula admits the old proof. The first
            # proposal is stale and the replacement grant is revoked.
            text = text.replace("!(publish &new)", """
!(let (Proposal $model $claim $job $g $ticket) &old (commit $g $ticket))
!(let (Proposal $model $claim $job $g $ticket) &new (world:revoke &lab $g))
!(publish &new)""")
            verdict = "Checked"
            end = ["[stale]", "[revoked]", "[(Page () (interrupted revoked))]", f"[({samples})]"]
        else:
            verdict = "NotDerived"
            output = 7 if revised == 5 else 5
            end = [f"[(Committed ((Prediction 3 {output})))]", f"[({samples} (Prediction 3 {output}))]"]
        got = relay(binary, text, cwd=job.parent)
        if len(got) < 3:
            raise AssertionError((original, revised, got))
        [(tag, terminals, ticks, spent, left, reached, met, decided, status)] = forms(got[2][1:-1])
        assert (tag, terminals, ticks, status) == ("ProbeFrontier", "0", "500", "more")
        assert int(spent) + int(left) == 250000 and int(met) >= int(decided) >= 1 and int(reached) >= 1
        expected = [proposed(original), "[watching]", got[2],
                    "[(Committed ((Samples ((Obs (1) (3))))))]", "[Underdetermined]",
                    "[(Page () (interrupted stale))]",
                    "[(Blocked stale cancelled ((Samples ((Obs (1) (3))))))]",
                    "[(Historical Checked cancelled)]", f"[(Committed ({samples}))]", proposed(revised),
                    f"[(OldProof ({verdict} ExplicitPathsProofs))]", "[watching]", *end, "[cancelled]"]
        if got != expected:
            raise AssertionError((original, revised, got, expected))
        if (original, revised) == (5, 4):
            printed = invoke(binary, ["--quiet", "--lang", "relay", "--syntax", "indent", indented])
            assert printed.splitlines() == expected, printed[:600]
    # Changing the answer again can eliminate every candidate.
    prefix = source.split("!(summary &new)", 1)[0].replace("(Obs &test (4))", "(Obs &test (9))")
    bad = relay(binary, prefix + "!(let $x &new $x)\n!(world:facts &lab)", cwd=job.parent)
    if bad[-2:] != ["[Inconsistent]", "[((Samples ((Obs (2) (9)) (Obs (1) (3)))))]"]:
        raise AssertionError(bad[-3:])
    print("PASS: revised predictions, original proof, changed claim and restoration under revocation")


def theory_wake_cuts(binary):
    """Two notifications and two eligible messages allow one delivery.

    After the cut, edit only the theory. An existing receipt survives.
    A pending take must wait until the old reading is restored.
    """
    late = """!(bind! &box (new-space))
!(bind! &before (work:source-epoch &box))
!(count (reify (match &box ready yes)))
!(add-atom &box ready)
!(bind! &late (work:source-epoch &box))
!(bind! &missed (work:live (work:after-change &box &late)))
!(bind! &prompt (work:live (work:after-change &box &before)))
!(take &missed 1)
!(take &prompt 1)
!(count (reify (match &box ready yes)))
!(work:cancel &missed)"""
    if (got := relay(binary, late)) != ["[0]", "[(Page () waiting)]",
            "[(Page (Work:Changed) complete)]", "[1]", "[cancelled]"]:
        raise AssertionError(("sampled before and after the arrival", got))
    setup = PROBE.with_name("watching_a_request.metta").read_text().split("!(take &job 1 8000)")[0]
    experiment = setup + """
!(take &job 1 8000)
!(add-atom &events (quote (ping (scale 4) (stamp))))
!(add-atom &events (quote (ping (scale 4) later)))
!(remove-atom &desk (quote (= (scale $x) (* $x 11))))
!(add-atom &desk (= (scale $x) (* $x 10)))
!(take &job 1 (Dispatches tree CUT))
!(count (reify (get-atoms &done)))
!(bind! &moved (work:transfer &job))
!(remove-atom &desk (quote (= (scale $x) (* $x 10))))
!(add-atom &desk (= (scale $x) (* $x 11)))
!(take &moved 1 8000)
!(count (reify (get-atoms &done)))
!(remove-atom &desk (quote (= (scale $x) (* $x 11))))
!(add-atom &desk (= (scale $x) (* $x 10)))
!(take &moved 1 8000)
!(take &moved 1 8000)
!(get-atoms &events)
!(get-atoms &done)"""
    waiting, paused = "[(Page () waiting)]", "[(Page () paused)]"
    done = "[(Page () complete)]"
    reply = "[(Page ((Received (scale 4) (stamp))) complete)]"
    tail = [done, "[(ping (scale 4) later)]", "[(Used (scale 4) (stamp))]"]
    cuts = [
        [waiting, waiting, "[0]", waiting, "[0]", reply, *tail],
        [waiting, paused, "[0]", waiting, "[0]", reply, *tail],
        [waiting, paused, "[1]", reply, "[1]", done, *tail],
        [waiting, reply, "[1]", done, "[1]", done, *tail],
    ]
    phases = []
    for stop in range(65):
        got = relay(binary, experiment.replace("CUT", str(stop)))
        if got not in cuts:
            raise AssertionError(("theory change", stop, got))
        phases.append(cuts.index(got))
    if set(phases) != set(range(4)) or phases != sorted(phases):
        raise AssertionError(("missing or reversed delivery boundary", phases))
    print(f"PASS: {len(phases)} simultaneous inbox and theory changes, transfer and recheck")


def waking_probes(binary):
    """Use scheduled pulls after real edits. A change confers no authority."""
    delivery_cuts(binary)
    theory_wake_cuts(binary)
    for handler, solver in (("(await (take (ping)) (make (pong)))", "mgu-first-order"),
                            ("(await (x. (clauses (take (ping x)) (make (pong x)))))", "scoped-pattern")):
        [answer] = relay(binary, f'!(transform:step (quote ((step one))) "" (quote ({handler})))')
        [trace] = forms(answer[1:-1])
        if ("solver", solver) not in trace[0] or trace[1:] != (("stepped", ("successors", "0"),
                                                                ("finished", "true")),):
            raise AssertionError((handler, answer))
    job = PROBE.with_name("waking_probe.metta")
    source = job.read_text()
    for value, answer in ((5, "(1 7 9)"), (4, "(2 5 6)"), (9, "Inconsistent")):
        code = source.replace("!(waking-lesson (5))", f"!(waking-lesson ({value}))")
        got = relay(binary, code, cwd=job.parent)
        expected = ("[(Awake (2) (Armed watching (Page () waiting) (Page () waiting)) "
                    "(Other (Page () waiting) Underdetermined) "
                    "(Revoked revoked (Page () (interrupted revoked))) "
                    f"(Received ({value}) (Page () complete)) "
                    "(Stored True) "
                    f"(Learned 1 {answer}) (Withdrew 1 Underdetermined))]")
        if got != [expected]:
            raise AssertionError((value, got))

    # Concurrent consumers cannot both publish a result for the same
    # one-shot rule. Revoking the firing grant leaves every atom intact.
    race = """!(bind! &hall (world:recorded (quote ((permit reader)
     (await (x. (clauses (take (sample x)) (read (permit reader)) (make (record x)))))))))
!(bind! &read (world:grant &hall (quote (Transform ((step one)) (observe record)))))
!(bind! &give (world:grant &hall (quote (Rule (read (permit reader)) (sample hot)))))
!(import! &self port)
!(bind! &watch (work:live (port:await &hall &read)))
!(bind! &other (work:live (port:await &hall &read)))
!(take &other 1)
!(take &watch 1)
!(take &watch 1)
!(commit &give (propose &give))
!(take &watch 1)
!(take &watch 1)
!(take &other 1)
!(world:facts &hall)
!(work:cancel &other)"""
    waiting = "[(Page () waiting)]"
    complete = "[(Page () complete)]"
    start = [waiting] * 3 + ["[(Committed ((sample hot)))]"]
    if (got := relay(binary, race)) != start + [
            "[(Page ((Committed (Observed (record hot)))) complete)]", complete, waiting,
            "[((permit reader) (record hot))]", "[cancelled]"]:
        raise AssertionError(got)
    send = "!(commit &give (propose &give))"
    if (got := relay(binary, race.replace(send, send + "\n!(world:revoke &hall &read)"))) != start + [
            "[revoked]", "[(Page (revoked) complete)]", complete, "[(Page (revoked) complete)]",
            "[((permit reader) (await (x. (clauses (take (sample x)) (read (permit reader)) "
            "(make (record x))))) (sample hot))]", "[cancelled]"]:
        raise AssertionError(got)

    # Work follows its owner. The epoch distinguishes two empty Spaces,
    # and adding then removing a row really did revise the input.
    motion = """!(bind! &events (new-space))
!(bind! &noise (new-space))
!(bind! &then (work:source-epoch &events))
!(work:source-status &events &then)
!(work:source-status &noise &then)
!(bind! &worker (work:live (let $cause (work:after-change &events &then)
                (let $n (space-len &events) (Woke $cause $n)))))
!(take &worker 1)
!(add-atom &noise (snow))
!(take &worker 1)
!(bind! &next (work:transfer &worker))
!(add-atom &events (snow))
!(remove-atom &events (snow))
!(take &worker 1)
!(take &next 1)
!(take &next 1)
!(work:source-status &events &then)
!(work:source-status &events wrong)"""
    if (got := relay(binary, motion)) != [
            "[Work:Current]", "[Work:Changed]", waiting, waiting, "[moved]",
            "[(Page ((Woke Work:Changed 0)) complete)]", complete, "[Work:Changed]",
            "[(Work:Fault InvalidSourceEpoch)]"]:
        raise AssertionError(got)

    # Edit before first dispatch, or pause partway through the wake.
    timing = """!(bind! &events (new-space))
!(bind! &mark (work:source-epoch &events))
!(bind! &task (work:live (work:after-change &events &mark)))
!(add-atom &events blue)
!(take &task 1)
!(take &task 1)
!(bind! &next (work:live (work:after-change &events (work:source-epoch &events))))
!(take &next 1)
!(remove-atom &events blue)
!(take &next 1 (Dispatches tree 1))
!(take &next 1)
!(take &next 1)"""
    changed = "[(Page (Work:Changed) complete)]"
    if (got := relay(binary, timing)) != [changed, complete, waiting, "[(Page () paused)]", changed, complete]:
        raise AssertionError(got)
    print("PASS: three learning outcomes, two workers, both revocations, moved and paused waits")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--direct", type=Path, help="choose another executable for the shared compiler")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    probe_lessons(binary)
    waking_probes(binary)
    revised_predictions(binary)
    n = presentations(binary) + boundaries(binary) + joined_boundaries(binary) + policies(binary)
    print(f"PASS: {projection_cuts(binary)} pauses during export with edits and unchanged controls")
    print(f"PASS: {n} Relay presentations, boundary observations and policy vectors")
    print(f"PASS: {arithmetic(binary)} arithmetic programs in both orders with replay and independent answers")
    jobs = requests(binary)
    machine = args.direct.resolve(strict=True) if args.direct else binary
    if not machine.samefile(binary):
        probe_lessons(machine)
    direct(binary, machine, jobs)


if __name__ == "__main__":
    main()
