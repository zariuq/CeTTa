"""An ordinary Relay read, its checked meaning and its Transform request.

--direct selects a CeTTa build providing the native standing rules and
the single Transform compiler. Both endpoints execute ordinary Relay.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_ordinary_programs import eval_program, frontier_answers, nat_sexp, parse_sexps, verify_program_ast

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/tcalc"))
from guest_derivations import forms

SOURCE = ROOT / "langdef/definitions/Relay.module"
EXAMPLE = ROOT / "examples/relay/observations/standing_readings.metta"
RECEIVER = EXAMPLE.with_name("deliver_readings.metta")
REQUEST = EXAMPLE.read_text().split("!(bind! &ordinary", 1)[0]
DATA = Counter({("north", 8): 1, ("east", 8): 1, ("south", 5): 1})


def invoke(binary, args, cwd=ROOT):
    p = subprocess.run([binary, *args], cwd=cwd, text=True, capture_output=True, timeout=120)
    if p.returncode or p.stderr:
        raise AssertionError((p.returncode, p.stdout[-300:], p.stderr[:300]))
    return p.stdout


def relay(binary, code, *opts):
    return invoke(binary, ["--quiet", "--lang", "relay", *opts, "-e", code]).splitlines()


def check(binary, code, *expect):
    got = relay(binary, code, "--relay-text", "source", SOURCE)
    if got != [f"[{s}]" for s in expect]:
        raise AssertionError((expect, [s[:200] for s in got]))
    return len(got)


def presentations(binary):
    metta, py = EXAMPLE.read_text(), EXAMPLE.with_suffix(".pystyle").read_text()
    n = 0
    for args in (("--print-syntax", "atoms"), ()):
        opts = ("--relay-text", "source", SOURCE, *args)
        a = relay(binary, metta, *opts)
        b = relay(binary, py, "--syntax", "py", *opts)
        if not a or a != b:
            raise AssertionError((a[:3], b[:3]))
        if not args and a != [
            "[(Readings (6 9 9) True False)]", "[(NeedsExpansion 22 21)]", "[(Outside program)]",
            "[(Delivery ((Published north 9)) revoked unauthorized ((Sample north 8)) "
            "(Committed ((Published north 9))) ((Published north 9)))]",
        ]:
            raise AssertionError(a)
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
      (run EmptyTable Start (Plus (Choose (Return zero) (Return zero)) (Return (succ zero)))
           (Both (Answer (succ zero) Start) (Answer (succ zero) Start)))
      (run EmptyTable Start (Plus (Return (succ zero)) (AskFor zero (fn x (Return x))))
           (Wait zero (fn x (Inside (Return x) (BindFrame (fn b (AddValues (succ zero) b)) Here))) Start))))
      $q (ask $lang $q))))
!(decisions "Ordinary")
!(decisions "ArgumentFirst")
""", *["(Yes Yes No Yes No Yes Yes Yes Yes Yes Yes Yes No No Yes No No Yes Yes)"] * 2)


def boundaries(binary):
    return check(binary, REQUEST + """
(wrong x True)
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


def arithmetic(binary):
    cases = [(f"(+ {i} {j})", [i + j]) for i in range(4) for j in range(4)]
    cases.extend([
        ("(+ (amb 1 1) (amb 2 3))", [3, 3, 4, 4]),
        ("(let $v (amb 1 2) (+ $v $v))", [2, 4]),
        ("(App (fn x (+ 2 x)) 5)", [7]),
        ("(App (App (fn x (fn y (+ x y))) 3) 2)", [5]),
        ("(+ (empty) 3)", []),
        ("(+ 4 (empty))", []),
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
        want = Counter(nat_sexp(x) for x in values)
        if Counter(frontier_answers(a)) != want or Counter(frontier_answers(b)) != want:
            raise AssertionError((expr, row, want))
    return len(rows)


def requests(binary):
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
    rows = relay(binary, code)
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


def observe(machine, image, job, budget):
    [line] = relay(machine, f"""
!(transform:outcomes (str:concat (document:text &image) (document:text &job)) "budget={budget}")
""", "--relay-text", "image", image, "--relay-text", "job", job)
    [trace] = forms(line[1:-1])
    if not trace or trace[-1][0] != "explored":
        raise AssertionError(line[:200])
    outcomes = [s[1:] for s in trace if s[0] == "outcome"]
    meter = dict(trace[-1][1:])
    program = RECEIVER.read_text().replace("budget=600000", f"budget={budget}")
    [line] = relay(machine, program, "--relay-text", "image", image, "--relay-text", "job", job)
    [report] = forms(line[1:-1])
    if meter["finished"] != "true" or meter["cycle"] != "false":
        if report != ("Pending", meter["states"], meter["work"], meter["cycle"]):
            raise AssertionError((report, meter))
    else:
        counts = Counter()
        published = []
        for state in outcomes:
            tags = {r[0] for r in state}
            if "goal" in tags:
                counts["Unproved"] += 1
            elif "post" in tags:
                counts["Withheld"] += 1
            elif "done" in tags:
                published.append(("Delivered", tuple(r for r in state if r[0] == "seen")))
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
            if not any(r[0] == "goal" for r in state):
                raise AssertionError((label, "inactive receiver", str(state)[:170]))
            continue
        if state.count(("done",)) != 1 or sum(r[0] == "whenever" for r in state) != 3:
            raise AssertionError((label, "receiver count"))
        completed.append(Counter(r for r in state if r[0] not in ("done", "whenever")))
    want = [] if label == "bad" else [expected_rows(label, shifted)]
    if not outcomes or completed != want:
        raise AssertionError((label, "terminal stores", str(completed)[:240], str(want)[:240]))
    return len(outcomes) - len(completed)


def late_withdrawal(binary, machine, image, job):
    # This receiver can withdraw one copy only after collection. Replay
    # all orders. Two reads remain possible, but only one take can commit.
    app = REQUEST.replace("(temperature south 5)", "").replace("(temperature east 8)", "(temperature north 8)")
    jobs = relay(binary, app + """
!(let (Projection $w $text) &plan $text)
!(let (Projection $w $text) (guest:project (Space &self (warmer))
    (quote (transform &self (take (temperature $a $b)) (warmer $b))) 22) $text)
""")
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
            if any(r[0] == "goal" for r in state):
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
        (['(run ("EmptyTable") ("Start") ("Guard" ("Yes") ("No") ("Return" ("Zero"))) $f)'],
         "$f", ('"NoneLeft"', ('"Start"',))),
        (['(run ("EmptyTable") ("Start") ("Guard" ("Fn" (x. ("Return" x))) '
          '("Fn" (y. ("Return" y))) ("Return" ("Zero"))) $f)'], "$f", ('"Answer"', number(0), ('"Start"',))),
        (['(lookup ("Bind" ("Yes") ("Zero") ("Bind" ("No") ("Succ" ("Zero")) ("EmptyTable"))) ("No") $a)'],
         "$a", number(1)),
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


def direct(binary, machine, jobs):
    # This caller uses the same public compiler as other languages.
    base = machine.parent.parent if machine.parent.name == "runtime" else machine.parent
    compiler = base / "tools/compile_module.metta"
    if not compiler.is_file():
        raise AssertionError(f"missing compiler in {base.name}")
    inputs = (machine, binary, SOURCE, compiler, ROOT / "lib/relay_guest.metta")
    before = [sha256(p.read_bytes()).digest() for p in inputs]
    n = blocked = extra = 0
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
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
            invoke(machine, ["--lang", "petta", "--profile", "extended", "--no-results",
                             compiler, image, module, policy], base)
            script = forms(image.read_text())
            if any(row[0] not in ("transform", "step", "native-binder") for row in script):
                raise AssertionError("expected only transforms and their settings")
            rules = [row[1] for row in script if row[0] == "transform"]
            if not rules or len(rules) != len(set(rules)) or '"SumZero"' not in rules:
                raise AssertionError(rules[:5])
            for label, payload in jobs.items():
                job.write_text(payload)
                blocked += run_direct(machine, image, job, label, revised)
                n += 1
            outcomes, meter = observe(machine, image, job, 2)
            if meter["finished"] != "false" or any(("done",) in s for s in outcomes):
                raise AssertionError(("cut", meter))
            if not revised:
                late_withdrawal(binary, machine, image, job)
                extra += interruptions(machine, image, job)
            print(policy, "revised" if revised else "original", len(rules), "transforms",
                  sha256(image.read_bytes()).hexdigest()[:16])
    if [sha256(p.read_bytes()).digest() for p in inputs] != before:
        raise AssertionError("an executable or compiler input changed during direct execution")
    print("Transform executable", before[0].hex()[:16])
    print(f"PASS: {n} direct observations, 4 late withdrawals, 3 cuts, {extra} key and resumption checks, "
          f"{blocked} outcomes with unproved premises")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--direct", type=Path, help="also run on a build with the single Transform compiler")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    n = presentations(binary) + boundaries(binary) + policies(binary)
    print(f"PASS: {n} Relay presentations, boundary observations and policy vectors")
    print(f"PASS: {arithmetic(binary)} arithmetic programs in both orders with replay and independent answers")
    jobs = requests(binary)
    if args.direct:
        direct(binary, args.direct.resolve(strict=True), jobs)
    else:
        print(f"Exported {len(jobs)} requests. Use --direct CETTA to test standing execution.")


if __name__ == "__main__":
    main()
