#!/usr/bin/env python3
"""Check common premises, bound returns and discrimination of scoped inputs."""
import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess

from check_transform_steps import alpha
from check_prices import Checks, answers, bills
from firing_observations import emit
from guest_transform import Fact, Signature, provide, run, step_labels, verify, without
from transform_program import ROOT, compile_module, trees


def outcomes(runner, path, mode):
    run = subprocess.run([runner, path], cwd=ROOT, timeout=15, text=True, capture_output=True,
                         env=dict(os.environ, CETTA_CHECK=f"tcalc.shortcuts={mode}"))
    assert not run.returncode and not run.stderr, (mode, run.stderr[-250:])
    forms = trees(run.stdout)
    assert (forms[-1][0] == "explored" and ["finished", "true"] in forms[-1]
            and ["cycle", "false"] in forms[-1]), (mode, forms[-1])
    return {alpha(row[1:]) for row in forms if row[0] == "outcome"}


def receiver_program(idle, rounds, dynamic=True, open_carrier=False):
    """Same countdown once with a live receiver, once with an installed rule."""
    others = "".join(f'(transform idle{i} (take (mailbox (other{i} $v))) (make (wrong)))\n'
                     for i in range(idle))
    n = '(s ' * rounds + '(zero)' + ')' * rounds
    carrier = '$unknown' if open_carrier else 'fixed'
    receipt = '(await (x. (m. (clauses (take (mail x m)) (make (tick x m))))))' if dynamic else ''
    rule = '' if dynamic else '(transform receive (take (mail $x $m)) (make (tick $x $m)))'
    return f"""(step one)
{others}(transform advance (take (tick $x (s $n))) (make (mail $x $n) {receipt}))
{rule}
(transform finish (take (tick $x (zero))) (make (answer complete)))
(tick {carrier} {n})
"""


def receivers(runner, path):
    others = "".join(f'(transform idle{i} (take (mailbox (other{i} $v))) (make (wrong)))\n'
                     for i in range(127))
    cases = [(receiver_program(127, 24, dynamic, loose), '((answer complete))')
             for dynamic in (True, False) for loose in (True, False)]
    for actor in ("await", "whenever"):
        cases.append(("(step one)\n" + others + f"""
(transform inspect (take ({actor} (take a) (@rest $tail))) (make (answer $tail)))
({actor} (take a) (read c) (make b) (make b))
""", '((answer (clauses (read c) (make b) (make b))))'))
    for program, answer in cases:
        path.write_text(program)
        expected = {alpha(trees(answer)[0])}
        for mode in ("reference", "fast", "checked"):
            states = outcomes(runner, path, mode)
            assert states == expected, (mode, states, expected)
    print("Live and installed receivers, including both clause suffix captures, preserve their answers")


def simultaneous(runner, file, steps):
    """A closed test never fills an unresolved input of another test."""
    def ask(value, result, name="absentChoice"):
        return f'(goal ({name} {value}) (@ (answer {result})))'

    def delayed(value):
        return f'(fill $x) (transform later (take (fill $p)) (tell (= $p {value})))'

    a, b = '("A")', '("B")'
    ab = ask(a, "fail")
    bb = ask(b, "ok")
    waiting = ask("$x", "$x")
    cases = [
        ([ab, bb], ["ok"], ["failed"]),
        ([bb, ask(b, "second")], ["ok", "second"], []),
        ([ab, waiting], [], ["await", "failed", "waiting"]),
        ([bb, waiting], ["ok"], ["await", "waiting"]),
        ([bb, waiting, delayed(a)], ["ok"], ["failed"]),
        ([ab, waiting, delayed(b)], [b], ["failed"]),
        ([bb, waiting, delayed(b)], ["ok", b], []),
        ([ask(a, "ok", "observed"), ask(b, "fail", "observed")], ["ok"], ["failed"]),
        ([ask(a, "ok", "observed"), ask("$x", "$x", "observed"), delayed(b)], ["ok"], ["failed"]),
        ([ask('("Lam" (x. x))', "left"), ask('("Lam" (y. y))', "right")], ["left", "right"], []),
        # A guard cannot supply its own counterexample by unification.
        ([ask("$x", "hold", "separate")], [], ["run"]),
        ([ask("$x", "ok", "separate"), delayed(b)], ["ok"], []),
        ([ask("$x", "fail", "separate"), delayed(a)], [], ["failed"]),
    ]
    for parts, answers, blocked in cases:
        file.write_text(steps + "\n" + "\n".join(parts) + "\n")
        for mode in ("reference", "fast", "checked"):
            states = outcomes(runner, file, mode)
            assert states, (parts, mode)
            for state in states:
                status = sorted(atom[0] for atom in state if atom[0] != "answer")
                found = [atom[1] for atom in state if atom[0] == "answer"]
                expected = [alpha(trees(x)[0]) for x in answers]
                assert status == sorted(blocked) and sorted(found, key=repr) == sorted(expected, key=repr), (
                    parts, mode, state)
    print(f"{len(cases)} concurrent guard and negative requests preserve their own bindings")


def priced_calls(host, work, steps):
    checker = Checks(host, work)
    plain, paid = checker.compile("tests/tcalc/shared_answers.module", "Calls")
    assert plain == steps
    for relation, debits in [
        ("different", [("Compare", "Supply")]),
        ("inspect", [("Left", "TakeA"), ("Right", "TakeB")]),
        ("chain", [("Last", "Identity")]),
    ]:
        expected = [Counter((name, 1) for name in path) for path in debits]
        for request in [f'(goal ({relation} ("B") $r) (@ (answer $r)))',
                        f'(goal ({relation} ("B")) returns (r. (@ (answer r))))']:
            actual = answers(checker.ask(paid, request, 2))
            free = answers(checker.run(plain, request), paid=False)
            assert sorted(value for value, _ in actual) == sorted(value for value, _ in free)
            receipts = [bills(out) for _, out in actual]
            assert len(receipts) == len(expected) and all(b in receipts for b in expected), receipts
            assert not answers(checker.ask(paid, request, 1))
    # The first premise has no outputs. On replay of the second
    # premise's two choices its witness is already determined.
    [(value, state)] = answers(checker.ask(paid, '(goal (excludes ("B")) (@ (answer yes)))', 6))
    assert value == "yes"
    assert bills(state) == Counter((name, 1) for name in
                                    ["Excludes", "Impossible", "Supply", "TakeA", "Impossible", "TakeB"])
    # Distinct proofs can return the same empty tuple. Both alternatives
    # must be retried after each failure of the remaining premises.
    base = Counter(NoConflict=1, Conflict=4, ViaDuplicates=4, DistinctOne=2,
                   DistinctTwo=2, TakeA=2, TakeB=2, Supply=2)
    # Tail calls with no other candidate move the restart point. Only
    # the alternatives below that point need to run more than once.
    for mode, depth in (("", 0), ("returns ", 0), ("returns ", 2)):
        expected = base + Counter(Unwrap=depth)
        value = '("Pair" ("A") ' * depth + '("B")' + ')' * depth
        question = f'(goal (noConflict {value}) {mode}(@ (answer yes)))'
        [(value, state)] = answers(checker.ask(paid, question, expected.total()))
        assert value == "yes" and bills(state) == Counter({(n, 1): v for n, v in expected.items()})
        assert not answers(checker.ask(paid, question, expected.total() - 1))
        proof = run(host, plain, question, 5000, first=False, record=True)
        assert proof.exhaustive and proof.answer == "yes" and proof.steps, proof
        assert Counter({n: proof.used[n] for n in expected}) == expected, proof.used
        assert not verify(host, plain, question, proof, 5000)
    print("Both request forms agree on source-rule charges and unpriced answers")


def live_choice(runner, file, steps):
    """Unbounded alternatives neither starve a positive goal nor prove absence."""
    for mode in ("", "returns "):
        subject = f'(goal (delayed ("B")) {mode}(@ (answer yes)))'
        file.write_text(steps + "\n" + subject + "\n")
        trace = subprocess.check_output([runner, "shortest=answer,record=steps,budget=1000", file],
                                        text=True, timeout=15, cwd=ROOT).splitlines()
        assert "(selected (answer yes))" in trace, trace
        [record] = [row for row in trace if row.startswith("(steps ")]
        labels = step_labels(record)
        assert labels["Finite"] == 1 and labels["DistinctOne"] + labels["DistinctTwo"] == 1, labels
        file.write_text(steps + "\n" + subject + "\n" + record + "\n")
        replay = subprocess.check_output([runner, "first=answer,replay=steps,budget=1000", file],
                                         text=True, timeout=15, cwd=ROOT).splitlines()
        assert "(checked steps)" in replay and "(selected (answer yes))" in replay, replay
        file.write_text(steps + "\n" + subject.replace("(delayed ", "(noDelay ") + "\n")
        response = subprocess.check_output([runner, "outcomes=answer,budget=1000", file],
                                           text=True, timeout=15, cwd=ROOT)
        results = trees(response)
        assert not any(row[0] == "outcome" for row in results), response
        assert ["finished", "false"] in results[-1] and ["work", "1000"] in results[-1], response
    print("A bounded witness survives an unbounded sibling and no absence is inferred")


def dependent_ports(host, runner, work):
    """Later domains use the actual preceding arguments, including earlier results."""
    zero = '("Zero")'
    tag = f'("Tag" {zero})'
    cert = f'("Cert" {zero} {tag})'
    cases = [
        ("tests/tcalc/judgment_telescopes.module", "Data", [
            (f"view {zero} $x $y", "$x $y", [f"{tag} {cert}"]),
            (f"copied {zero} $x $y", "$x $y", [f"{tag} {cert}"]),
            (f"view {zero} {tag} {cert}", "ok", ["ok"]),
            (f'view {zero} ("Tag" ("Succ" {zero})) $c', "bad", []),
            (f'view {zero} {tag} ("Cert" {zero} ("OtherTag" {zero}))', "bad", []),
            (f'section {zero} (n. ("Tag" n)) $x', "$x", [tag]),
            (f'section {zero} (n. ("Tag" {zero})) $x', "bad", []),
            (f'Local_call_view ("Local_Empty") {zero} $x $y', "bad", []),
        ]),
        ("examples/RequestPaths.module", "Queue", [
            ('via ("State") ("Ticket") ("Sent") $to', "$to", ['("Receipt")']),
            ('via ("State") ("State") ("Sent") $to', "$to", ['("Sent")', '("Held")', '("Done")']),
            ('via ("State") ("Ticket") ("Receipt") $to', "bad", []),
            ('via ("State") ("Ticket") ("Sent") ("Held")', "bad", []),
        ]),
    ]
    source = work / "admission.tcalc"
    for module, name, queries in cases:
        ok, image = emit(host, ROOT / module, name, work / (name + ".checked"), "--checked")
        assert ok, image[:200]
        for request, reply, expected in queries:
            source.write_text(image + f"\n(goal ({request}) (@ (answer {reply})))\n")
            for mode in ("reference", "checked"):
                output = subprocess.run([runner, source], cwd=ROOT, timeout=15, text=True,
                                        capture_output=True, check=True,
                                        env=dict(os.environ, CETTA_CHECK=f"tcalc.shortcuts={mode}"))
                assert not output.stderr, (request, output.stderr)
                *states, summary = trees(output.stdout)
                assert summary[0] == "explored" and ["finished", "true"] in summary, (request, summary)
                states = [s for s in states if s[0] == "outcome"]
                replies = [s[1] for s in states if len(s) == 2 and s[1][0] == "answer"]
                assert sorted(replies) == sorted(trees(f"(answer {v})")[0] for v in expected), (request, replies)
                if not expected:
                    assert ["states", "1"] in summary and len(states) == 1 and states[0][1][0] == "goal", (
                        request, states, summary)
    print("Dependent domains, earlier results and public entry boundaries agree in both readers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("host", "runner", "work"):
        parser.add_argument(name, type=Path)
    opt = parser.parse_args()
    work = opt.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    file = work / "question.tcalc"
    steps = compile_module(opt.host.resolve(), work, "tests/tcalc/shared_answers.module", "Calls")
    dependent_ports(opt.host.resolve(), opt.runner.resolve(), work)
    receivers(opt.runner.resolve(), file)
    simultaneous(opt.runner.resolve(), file, steps)
    priced_calls(opt.host.resolve(), work, steps)
    live_choice(opt.runner.resolve(), file, steps)
    assert steps.count("(take (run $dispatchrole (dispatch ") == 3, steps
    # More than one word of candidates. A single goal, a lambda in a
    # goal and two different subjects must all keep every possible match.
    others = "".join(f'(transform other{i} (take (go (z. (f{i} (@apply $p z))))) (make (wrong)))\n'
                     for i in range(130))
    trials = 0

    def compare(program, question, expected):
        nonlocal trials
        file.write_text(program + "\n" + others + question + "\n")
        runs = [outcomes(opt.runner.resolve(), file, mode) for mode in ("reference", "fast", "checked")]
        assert runs[0] == runs[1] == runs[2], (question, runs)
        got = {value[1] for state in runs[0] for value in state if value[0] == "answer"}
        assert got == {alpha(trees(x)[0]) for x in expected}, (question, got, expected)
        trials += 1

    a, b = '("A")', '("B")'
    # A negative premise can consult a judgment without observing the
    # entire rewrite system. A negative step judgment needs both.
    gate = compile_module(opt.host.resolve(), work, "tests/gslt/Dispatch.module", "Gate")
    assert not any("task.miss." in name for name in (t[1] for t in trees(gate) if t[0] == "transform"))
    for event, expected in (("Timer", '("Later" ("On"))'), ("Visitor", '("Direct")')):
        compare(gate, f'(focus "Control" (e. ("Poll" ("{event}") ("On"))) (r. (@ (answer (@apply r unit)))))',
                [expected])
    results = compile_module(opt.host.resolve(), work, "tests/tcalc/absent_judgments.module", "Results")
    compare(results, '(goal (normal ("A")) (@ (answer yes)))', [])
    compare(results, '(goal (normal ("C")) (@ (answer yes)))', ["yes"])
    for value in (a, b, '("Lam" (x. x))'):
        def ask(judgment, results, variables="$r", reply="$r"):
            compare(steps, f'(goal ({judgment} {value} {variables}) (@ (answer {reply})))', results)

        ask("inspect", [f'("Pair" {a} {value})', f'("Pair" {value} {b})'])
        ask("chain", [value])
        ask("also", [], "$r $s", "($r $s)")
        ask("used", [a] if value == a else [])
        ask('"check"', [value])
        ask("observed", ["yes"] if value == a else [], "", "yes")
        ask("different", [b] if value == b else [])
        ask("noDifferent", [] if value == b else ["yes"], "", "yes")
        compare(steps, f'(goal (different {value}) returns (r. (@ (answer r))))',
                [b] if value == b else [])
        compare(steps, f'(goal (inspect {value}) returns (r. (@ (answer r))))',
                [f'("Pair" {a} {value})', f'("Pair" {value} {b})'])
        compare(steps, f'(goal (twice {value}) returns (x. (y. (@ (answer (x y))))))',
                [f"({a} {b})"])
    # A relational goal allows its later premise to supply an input
    # to an earlier guard. The projection instead waits at that input.
    compare(steps, '(goal (different $x $y) (@ (answer ($x $y))))', [f"({b} {b})"])
    compare(steps, '(goal (different $x) returns (r. (@ (answer r))))', [])
    compare(steps, '(goal (different $x) returns (r. (@ (answer r)))) (fill $x) '
                   '(transform later (take (fill $v)) (tell (= $v ("B"))))', [b])
    assert '(make (pick (by "search.index.candidate" ' in steps
    # The A bucket and the wildcard need no further decision. Equality
    # of the pair's fields and the body of the lambda still do.
    assert '"search.miss.CandidateA"' not in steps and '"search.miss.CandidateAny"' not in steps
    assert '"search.miss.CandidateTwice"' in steps and '"search.miss.CandidateId"' in steps
    assert '(make (test-call ' in steps
    for arg in (a, b):
        compare(steps, f'(goal (excludes {arg}) (@ (answer yes)))', ["yes"])
        compare(steps, f'(goal (lateChoice {arg}) (@ (answer yes)))', ["yes"] if arg == b else [])
    for arg in (a, b, f'("Pair" {a} {b})'):
        compare(steps, f'(goal (noConflict {arg}) (@ (answer yes)))', ["yes"])
        compare(steps, f'(goal (noDuplicate {arg}) (@ (answer yes)))', ["yes"] if arg == a else [])
    for arg, observed in [(a, False), (b, True), (f'("Pair" {a} {b})', False),
                          (f'("Pair" {b} {b})', True), ('("Lam" (x. x))', True),
                          ('("Lam" (x. ("A")))', False)]:
        compare(steps, f'(goal (selected {arg}) (@ (answer yes)))', ["yes"] if observed else [])
        compare(steps, f'(goal (missing {arg}) (@ (answer yes)))', [] if observed else ["yes"])
    # Late facts can be in either an indexed constructor case or its
    # residual bucket. A deleted clause must disappear from both.
    inputs = [a, f'("Pair" {a} {b})', f'("Lam" (x. {a}))']
    facts = [Fact(f"Late{i}", "candidate", (value,), (b,)) for i, value in enumerate(inputs)]
    supplied = provide(steps, Signature(frozenset(), {"candidate": (1, 1)}), facts)
    for value in inputs:
        compare(supplied, f'(goal (selected {value}) (@ (answer yes)))', ["yes"])
        compare(supplied, f'(goal (missing {value}) (@ (answer no)))', [])
    removed = without(steps, "CandidateAny")
    compare(removed, f'(goal (missing {b}) (@ (answer yes)))', ["yes"])

    # A closed outer question gives no guarantee that the input y of
    # an inner candidate is closed. Search has to resume its choices.
    module = work / "OpenSearch.module"
    source = (ROOT / "tests/tcalc/shared_answers.module").read_text()
    module.write_text(source.replace("Module SharedAnswers", "Module OpenSearch")
                      .replace("lateChoice(T);", "lateChoice(T); inner(T); outer(T);")
                      .replace("    Inferences {", '''    Inferences {
      Inner . x:T, y:T, z:T | candidate(y, z), supplied(y), echo(z, x) |- inner(x);
      Outer . x:T | not inner(x) |- outer(x);'''))
    opened = compile_module(opt.host.resolve(), work, module, "Calls")
    assert '(make (pick (by "search.index.candidate" ' not in opened
    assert '"search.miss.CandidateA"' in opened and '"search.miss.CandidateAny"' in opened
    compare(opened, f'(goal (outer {a}) (@ (answer yes)))', ["yes"])
    compare(opened, f'(goal (outer {b}) (@ (answer yes)))', [])
    compare(opened, '(goal (different $x $y) (@ (answer ($x $y))))', [f"({b} {b})"])
    # A singleton collection can become its member. Its written head
    # and arity do not suffice to discard any candidate.
    module = work / "Carrier.module"
    module.write_text(source.replace("Module SharedAnswers", "Module Carrier")
                      .replace("Terms {", '''Terms {
      Z . |- "nothing" : T;
      Set . xs:HashSet(T) |- "#{" xs sep(",") "}" : T ![bare, flatten, unit "Z"];'''))
    carrier = compile_module(opt.host.resolve(), work, module, "Calls")
    assert '(make (pick (by "search.index.candidate" ' not in carrier
    compare(carrier, f'(goal (missing ("Set" {a})) (@ (answer yes)))', ["yes"])
    compare(carrier, f'(goal (missing ("Set" {b})) (@ (answer yes)))', [])

    base = "(step one)\n(native-binder lam)\n"
    abstract = '(transform read (take (go (z. (actual (@apply $q z))))) (make (answer $q)))'
    compare(base + abstract, '(go (x. (actual (@apply $u x))))', ['(x. (@apply ?0 x))'])
    compare(base + abstract, '(aside) (go (x. (actual (v x))))', ['(x. (v x))'])
    compare(base + abstract, '(go (z. (f42 z)))', [])
    compare(base + '(transform pair (take (a $x) (b $x)) (make (answer $x)))',
            '(b value) (a value)', ["value"])
    compare(base + '(transform take-any (take ($h $x)) (check (= $h a)) (make (answer $x)))',
            '(a value)', ["value"])
    print(f"{trials} complete observations agree with and without scoped shortcuts")


if __name__ == "__main__":
    main()
