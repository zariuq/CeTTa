#!/usr/bin/env python3
"""Check a guest's complete environment with small Transform questions.

Run separately for petta and he. --compiled accepts an already compiled
ordinary language program. No guest observations come from the reference.
To write an input for the runner instead of running checks, pass --emit
PATH and one of --source FILE or --expression TEXT. Use --source to
resolve imports relative to the original source.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace

import check_definition_corpus as corpus
import check_petta_definition as guest
from guest_transform import (
    Fact, NO_RUN, Result, Signature, dispatch, observe, provide, run, step_labels, verify, without,
)


def check_protocol(binary, work, runner):
    """Zero queries, one empty answer stream and no derivation are distinct."""
    assert step_labels("(steps)") == {}
    assert step_labels(r'(steps (0 "a") (1 "\u0061") (2 "a") (3 "x \"y\""))') == {"a": 3, 'x "y"': 1}
    for bad in ["", "steps", "(step)", "(steps) unexpected", "(steps (1 a))", '(steps (-1 "a"))',
                '(steps (1 "a" "b"))', '(steps (1 "a")', '(steps (("1") "a"))',
                '(steps (0 ("a")))', '(steps 0 "a")', '(steps) (steps)', '(steps))', r'(steps (0 "\q"))']:
        try:
            step_labels(bad)
        except ValueError:
            continue
        raise AssertionError(f"malformed record accepted {bad}")
    doc = '(step one) (transform "end" (take (finish $w)) (make (answer ($w (End) (Fail)))))'
    empty = '(finish (Void))'
    query = '(finish (Holds (Void) (Word ("&answers")) (One (Basic (Nil)))))'
    options = SimpleNamespace(probe=False, record=True, timeout=30, budget=1000,
                              replay_budget=1000, session_runner=runner)
    target = work / "observed.json"
    row = corpus.ask(binary, doc, empty, options, runner, target)
    assert row["status"] == "derived" and row["queries"] == [], row
    row.update(source="empty", sha256="input", question="original")
    target.write_text(json.dumps(row))
    assert corpus.reusable(target, "derived", options, "empty", "input", "original")
    try:
        corpus.reusable(target, "derived", options, "empty", "input", "changed")
    except RuntimeError as err:
        assert "changed" in str(err)
    else:
        raise AssertionError("a stale guest answer was reused")
    row = corpus.ask(binary, doc, query, options, runner, target)
    assert row["status"] == "derived" and row["queries"] == [dict(answers=[], output="", stop=False)], row
    assert corpus.ask(binary, doc, '(blocked)', options, runner, target)["status"] == "no-answer"
    options.budget = 1
    assert corpus.ask(binary, doc, empty, options, runner, target)["status"] == "budget"
    options.budget = 1000
    options.probe = True
    assert corpus.ask(binary, doc, empty, options, runner, target)["status"] == "witness"
    for bad in ["((unfinished) (End) (Fail))", "((Void) (Fail) (Fail))"]:
        try:
            guest.observations(Result(answer=bad))
        except ValueError:
            pass
        else:
            raise AssertionError("an invalid empty observation was admitted")
    header = "(interpretation (observe outcomes) (first answer) (budget 10))"
    unfinished = "(explored (states 2) (work 1) (finished false) (cycle false))"
    mode = dict(first=True, record=False, replay=False, budget=10)
    assert observe([header, unfinished], **mode).status == "unknown"
    mode["replay"] = True
    unchecked = observe([header, "(selected (answer yes))", unfinished], **mode)
    assert unchecked.fault and not unchecked.answer
    assert observe([header, "(invalid steps)", unfinished], **mode).status == "invalid"
    assert observe([header, "(invalid steps)", "(checked steps)", unfinished], **mode).status == "unexpected"
    assert observe([header, unfinished.replace("work 1", "work 10")], **mode).status == "budget"
    projected = "(interpretation (observe outcomes) (outcomes answer) (budget 10))"
    done = "(explored (states 4) (work 4) (finished true) (cycle false) (other-outcomes 2))"
    mode.update(first=False, replay=False)
    for bad in ["answer", "(answer)", "(answer a b)", "(answer ?0)", "(answer (f ?1))",
                "(answer yes) (answer yes)", "(answer yes) (g)", "(g (answer yes))"]:
        result = observe([projected, f"(outcome {bad})", done], **mode)
        assert result.fault and not result.answer and result.fault != NO_RUN, (bad, result)
    assert observe([projected, '(outcome (answer "?1"))', done], **mode).other_outcomes == 2
    assert observe([projected, '(outcome (answer 3))', done.replace("true", "false")],
                   **mode).status == "unknown"
    assert observe([projected, '(outcome (answer 3))', done.replace("outcomes 2", "outcomes 8")],
                   **mode).fault
    for duplicate in ["(shortest answer)", "(budget 1)", "(outcomes other)"]:
        wrong = projected[:-1] + " " + duplicate + ")"
        assert observe([wrong, "(outcome (answer valid))", done], **mode).fault
    zero = observe([projected, "(outcome (answer ready))", "(steps)",
                    "(explored (states 1) (work 1) (finished true) (cycle false) (other-outcomes 0))"],
                   **dict(mode, record=True))
    assert zero.status == "derived" and zero.steps == "(steps)" and not zero.used
    missing = observe([projected, "(outcome (answer yes))", done], **dict(mode, record=True))
    assert missing.fault and not missing.answer
    stray = observe([projected, "(steps)", done], **dict(mode, record=True))
    assert stray.fault and stray.status != "no-answer"
    memory = observe([projected, "(outcome (answer yes))",
                      done[:-1] + " (memory exhausted))"], **mode)
    assert memory.status == "memory" and not memory.answer and memory.states == 4
    # The first branch is longer than the second. An exhaustive
    # recording reaches both, retains one shortest route and still
    # reports the unrelated final state. A different second answer
    # cannot be hidden behind the recorded witness.
    routes = '''(step one)
      (transform delayed (take (go)) (make (later)))
      (transform finish (take (later)) (make (answer yes)))
      (transform direct (take (go)) (make (answer yes)))
      (transform other (take (go)) (make (aside)))'''
    for session in [None, runner] if runner else [None]:
        complete = guest.answered(binary, routes, "(go)", 1000, record=True, session=session)
        plain = guest.answered(binary, routes, "(go)", 1000, session=session)
        assert complete.status == plain.status == "derived"
        assert complete.answer == plain.answer == "yes"
        assert complete.states == plain.states == 4 and complete.other_outcomes == plain.other_outcomes == 1
        assert complete.used == {"direct": 1} and not plain.steps
        assert not verify(binary, routes, "(go)", complete, 1000, session=session)
        two = routes.replace("(take (later)) (make (answer yes))", "(take (later)) (make (answer no))")
        assert guest.answered(binary, two, "(go)", 1000, record=True, session=session).status == "ambiguous"
        assert guest.answered(binary, routes, "(aside)", 1000, record=True, session=session).status == "no-answer"
        # A terminal input has an explicit, replayable path of length zero.
        zero = guest.answered(binary, routes, "(answer ready)", 1000, record=True, session=session)
        assert zero.status == "derived" and zero.steps == "(steps)" and not zero.used
        assert not verify(binary, routes, "(answer ready)", zero, 1000, session=session)
    if runner:
        # A second question on one document must not see the first store.
        document = work / "session.tcalc"
        document.write_text(doc)
        multi = subprocess.run([runner, document, "/dev/stdin", "first=answer,record=steps,budget=1000"],
                               input=empty + "\n" + query + "\n" + empty + "\n", text=True,
                               capture_output=True, timeout=30, check=True)
        assert not multi.stderr
        replies = [line for line in multi.stdout.splitlines() if line.startswith("(selected ")]
        assert len(replies) == 3 and replies[0] == replies[2] != replies[1]
        assert multi.stdout.count('(steps (0 "end"))') == 3


def check_petta_observer(binary, work):
    source, log = work / "stops.metta", work / "frontier.jsonl"
    source.write_text("!(import! &self missing-guest-source)\n!(+ 1 2)\n")
    assert guest.by_engine(binary, source, log) == [(False, {}, "")]
    test = guest.ROOT / "tests/definitions/petta/test_fails.metta"
    first, last = guest.by_engine(binary, test, log)
    assert first == (True, {(("symbol", "true"),): 1}, "is 2, should 2. ✅ \n")
    assert last == (guest.ProcessExit(1), {}, "is 2, should 3. ❌ \n")
    marker = Result(answer="((Holds (Void) (Exited) (One (Basic (Nil)))) (Stop) (Fail))")
    assert guest.observations(marker) == [(guest.ProcessExit(1), {}, "")]
    assert guest.observations(marker) != [(False, {}, "")]
    for code in (0, 1, 2, 17):
        source.write_text(f"!(import! &self system)\n!(system:exit {code})\n!(+ 1 2)\n")
        _, end = guest.by_engine(binary, source, log)
        assert end == (guest.ProcessExit(code), {}, "")
    receipts = [json.loads(line) for line in log.read_text().splitlines()]
    for damaged in [None, {"query": 1}, {"cleanup_ok": False}, {"output_ok": False}, {"code": 1}]:
        final = dict(receipts[-1])
        if damaged is None:
            del final["process_exit"]
        else:
            final["process_exit"] = dict(final["process_exit"], **damaged)
        log.write_text("".join(json.dumps(row) + "\n" for row in [*receipts[:-1], final]))
        try:
            guest.decode_observation(log, SimpleNamespace(returncode=17, stderr=""))
        except (RuntimeError, ValueError):
            pass
        else:
            raise AssertionError(f"an invalid exit observation was admitted: {damaged}")
    source.write_text("(= (loop) (loop))\n!(loop)\n")
    result = guest.call([os.environ.get("CETTA_ENGINE", binary), "--lang", "petta", "--fuel", "100",
                         "--run-observation", log, source], 10)
    assert result.returncode == 1 and "fuel-exhausted" in result.stderr
    assert "process_exit" not in json.loads(log.read_text().splitlines()[-1])
    try:
        guest.decode_observation(log, result)
    except ValueError as err:
        assert "incomplete" in str(err)
    else:
        raise AssertionError("an interrupted engine run counted as a guest error")


def requested(head, inputs, outputs):
    fields = [f"$r{i}" for i in range(len(outputs))]
    call = " ".join((head, *inputs, *fields))
    return f'(goal ({call}) (@ (answer (values {" ".join(fields)}))))'


def check_fact(binary, text, fact, budget):
    goal = requested(fact.relation, fact.inputs, fact.outputs)
    answer = run(binary, text, goal, budget, record=True)
    assert not answer.fault, (fact.label, answer.fault)
    assert guest.term(answer.answer) == ("values", *map(guest.term, fact.outputs)), fact.label
    assert answer.used["input." + fact.label] == 1, (fact.label, answer.used)
    assert not verify(binary, text, goal, answer, budget)
    return goal


def negative_control(binary, text, budget):
    # Exercise an observed relation inside a negative call. A missing
    # input must advance the trial and an available input must defeat it.
    def negative(name):
        return ('(run (scan (root (e. (testing)) normal (@ (done (@ (answer absent))))) '
                f'(z. z) end nil) (under (e. (spelling ("{name}") (@apply $q e))) (@ (found))))')

    assert run(binary, text, negative("+"), budget, first=True).fault == NO_RUN
    goal = negative("no-such-input")
    absent = run(binary, text, goal, budget, record=True)
    assert absent.answer == "absent" and any(name.startswith("input.miss.Spelling") for name in absent.used), absent
    assert not verify(binary, text, goal, absent, budget)
    assert run(binary, text, goal, 1, first=True).status == "budget"


def mutation_control(binary, program, budget):
    true = '(goal (truth ("tt") $a) (@ (answer $a)))'
    false = '(goal (truth ("ff") $a) (@ (answer $a)))'
    ok = guest.answered(binary, program, true, budget, record=True)
    assert not ok.fault and ok.used["TruthYes"] == 1, ok
    assert not verify(binary, program, true, ok, budget)
    for bad in [ok.steps.replace('"TruthYes"', '"Changed"'), ok.steps.replace("(0 ", "(99999 ", 1)]:
        assert bad != ok.steps
        assert run(binary, program, true, budget, replay=bad).status == "invalid"
    assert run(binary, program, true, 1, replay=ok.steps).status == "budget"
    assert verify(binary, program, true, Result("changed", steps=ok.steps), budget)
    assert verify(binary, program, true, Result(ok.answer, steps="(extra)\n" + ok.steps), budget)
    removed = without(program, "TruthYes")
    assert run(binary, removed, true, budget, first=True).fault == NO_RUN
    assert run(binary, removed, false, budget, first=True).answer
    # The first response of a nondeterministic program is a probe only.
    two = "(step one) (transform a (take (go)) (make (answer a))) (transform b (take (go)) (make (answer b)))"
    assert run(binary, two, "(go)", budget, first=True).answer
    assert run(binary, two, "(go)", budget).fault.startswith("2 results")


def pending_writes(binary, program, interface, work, budget):
    """Known declarations and possible changes to them have different roles."""
    examples = [
        ("&self", "(= (f $x) $x)", False),
        ("&self", "(: f (-> Atom Atom))", False),
        ("&self", "(= (install) (add-atom &self (= (f $x) $x)))", True),
        ("&query", "(add-atom &self (: f (-> Atom Atom)))", True),
        ("&query", "(remove-atom &self (= (f $x) $x))", True),
        ("&query", "(remove-atom &self (= (g $x) $x))", False),
        ("&query", "(remove-atom &self (= $lhs $rhs))", True),
        ("&query", "(remove-atom &self (= ($name $x) $x))", True),
        ("&query", "(add-atom &self (: $name Atom))", True),
        ("&query", "(add-atom &self $declaration)", True),
        ("&query", "(remove-atom &self $pattern)", True),
    ]
    source = work / "writes.metta"
    source.write_text("".join(row + "\n" for _, row, _ in examples))
    writer = guest.Writer(interface.words)
    target = writer.atom(["sym", '"f"'], {})
    for (place, source_row, changes), row in zip(examples, guest.atoms_of(binary, source), strict=True):
        world = f'("Holds" ("Void") ("Word" {writer.name(place)}) {writer.entry(row)})'
        request = f'(goal (writes {world} {target}) (@ (answer yes)))'
        result = run(binary, program, request, budget, first=False, record=True)
        if changes:
            assert result.answer == "yes" and result.exhaustive, (source_row, result)
            assert not verify(binary, program, request, result, budget)
        else:
            assert result.fault == NO_RUN, (source_row, result)


def open_key_control(binary, program, sig, observations, budget):
    # The first available key gives the wrong body. A negative search
    # must revisit its open-key premise before concluding absence.
    first, second = [f for f in observations if f.relation in ("sourceForms", "moduleForms")]
    assert first.outputs != second.outputs
    initial = '(restart (root (e. (wanted)) normal (@ (done (@ (answer absent))))) end nil)'
    request = f"""(transform "observer" (take (restart (root (e. (wanted)) $c $k) $rp $s))
      (make (run (scan (root (e. (wanted)) $c $k) (z. z) $rp $s)
        (under (e. ({first.relation} (@apply $key e) (@apply $out e)))
          (@ (return-values (e. (values (@apply $out e))) (e. (values {second.outputs[0]})) (@ (found))))))))"""
    for order in [(first, second), (second, first)]:
        text = provide(program, sig, order) + request
        assert run(binary, text, initial, budget).fault == NO_RUN
    text = provide(program, sig, [first]) + request
    witness = run(binary, text, initial, budget, record=True)
    assert witness.answer == "absent" and witness.used["input." + first.label] == 1
    assert not verify(binary, text, initial, witness, budget)


def check_import(binary, program, prelude, work, budget):
    source = work / "root.metta"
    source.write_text("!(import! &self localforms)\n")
    (work / "localforms.metta").write_text("(= (f $x) $x)\n!(import! &self second)\n")
    (work / "second.metta").write_text("(loaded once)\n")
    sig, facts, _ = guest.prepare(binary, prelude, source)
    observations = [fact for fact in facts if fact.relation not in ("libraryRow", "libraryEnd", "spelling")]
    assert len(observations) == 4, observations
    open_key_control(binary, program, sig, observations, budget)
    asked = provide(program, sig, facts)
    for fact in observations:
        question = check_fact(binary, asked, fact, budget)
        rest = provide(program, sig, [other for other in facts if other != fact])
        assert run(binary, rest, question, budget, first=True).fault == NO_RUN
    if guest.LANG == "petta":
        source.write_text("!(import! &self (library no-such-observed-source))\n")
        sig, facts, _ = guest.prepare(binary, prelude, source)
        [missing] = [f for f in facts if f.relation == "libraryFile"]
        assert missing.outputs == ('("MissingSource")',)
        goal = check_fact(binary, provide(program, sig, facts), missing, budget)
        rest = provide(program, sig, [f for f in facts if f != missing])
        assert run(binary, rest, goal, budget, first=True).fault == NO_RUN


def exercise(binary, program, prelude, work, budget, runner):
    check_protocol(binary, work, runner)
    if guest.LANG == "petta":
        check_petta_observer(binary, work)
    empty = work / "empty.metta"
    empty.write_text("")
    sig, facts, goal = guest.prepare(binary, prelude, empty)
    assert "+" in sig.words and "StringBytes" not in sig.words
    guest.check_source_labels(program, sig)
    assert {"SumZeroAny", "FollowingZero", "ZAddPosPos"} <= sig.clauses
    for changed, expected in [
        (without(program, "SumZeroAny"), sig),
        (program, Signature(sig.words, sig.ports, sig.clauses - {"SumZeroAny"})),
    ]:
        try:
            guest.check_source_labels(changed, expected)
        except ValueError as err:
            assert "SumZeroAny" in str(err)
        else:
            raise AssertionError("an imported source label was missing or had no declaration")
    if guest.LANG == "petta":
        pending_writes(binary, program, sig, work, budget)
    text = provide(program, sig, facts)
    assert text.count("(transform ") == len(dispatch(program).labels) + 2 * len(facts)
    result = guest.compared(binary, program, prelude, empty, work, budget, first=True, records=work)
    assert result.agreed and result.seen == [], result.fault
    assert result.used["search.supply.runs"] and result.used["await"]
    assert result.used["Ends"] and result.used["Finished"]
    goal_head, returns = goal.split(") returns ")
    assert returns == "(w. (r. (s. (@ (answer (w r s)))))))"
    relational = goal_head + " $w $r $s) (@ (answer ($w $r $s))))"
    direct = run(binary, text, relational, budget, record=True)
    assert direct.used["search.start"] and not direct.fault
    complete = guest.answered(binary, text, goal, budget, record=True)
    plain = guest.answered(binary, text, goal, budget)
    assert complete.status == plain.status == "derived"
    assert complete.answer == plain.answer == direct.answer
    assert complete.states == plain.states and complete.other_outcomes == plain.other_outcomes
    assert complete.steps and not plain.steps and not verify(binary, text, goal, complete, budget)
    assert not guest.replayed(binary, program, prelude, empty, result.witness, budget)
    assert run(binary, text, goal, 1, first=True).status == "budget"
    # A generated input can be outside the definition. A resource limit
    # cannot decide that, and an authored fixture always needs an answer.
    generated = {empty.resolve()}
    short = guest.compared(binary, program, prelude, empty, work, 1, generated, first=True)
    assert short.fault and not short.no_run and not short.open_reason
    blocked = "".join(line for line in program.splitlines(keepends=True)
                      if not line.startswith('(transform "search.supply.runs" '))
    assert blocked != program
    authored = guest.compared(binary, blocked, prelude, empty, work, budget, first=True)
    outside = guest.compared(binary, blocked, prelude, empty, work, budget, generated, first=True)
    assert authored.no_run and authored.fault and not authored.open_reason
    assert outside.no_run and outside.open_reason and not outside.fault
    if runner:
        options = SimpleNamespace(probe=True, record=True, timeout=120, budget=budget, replay_budget=budget)
        row = corpus.ask(binary, text, goal, options, runner, work / "doc.json")
        assert row["status"] == row["session"] == "witness" and row["queries"] == [], row
    [plus] = [f for f in facts if f.relation == "spelling" and f.inputs == ('("+")',)]
    check_fact(binary, text, plus, budget)
    if guest.LANG == "he":
        rows = [f for f in facts if f.relation == "libraryRow"]
        [end] = [f for f in facts if f.relation == "libraryEnd"]
        assert len(rows) == 303 and end.inputs == (guest.Writer.number(len(rows)),)
        for f in [rows[0], rows[-1], end]:
            check_fact(binary, text, f, budget)
    try:
        provide(program, sig, [plus, Fact("Other", plus.relation, plus.inputs, plus.outputs)])
    except ValueError as exc:
        assert "multiple observations" in str(exc)
    else:
        raise AssertionError("an ambiguous key was admitted")
    for candidate in [Fact("X", plus.relation, ("$unknown",), plus.outputs),
                      Fact("Y", plus.relation, plus.inputs, ('("Hidden" $unknown)',))]:
        try:
            provide(program, sig, [candidate])
        except ValueError as exc:
            assert "closed terms" in str(exc)
        else:
            raise AssertionError("an open observation was admitted")
    negative_control(binary, text, budget)
    mutation_control(binary, program, budget)
    check_import(binary, program, prelude, work, budget)
    print(f"{guest.LANG} checked {len(prelude)} prelude rows, {len(facts)} facts, "
          f"{result.used.total()} empty-document steps, imports, negation, mutations and replay")


def emission_signature(binary, folder, program):
    """Reuse the declaration reading between probes of the same stable image."""
    digest = hashlib.sha256(b"guest-inferences-v1\0" + program.encode())
    files = [binary, guest.ROOT / "langdef/parsers/module_v1.cf", guest.PAGE]
    files.extend(sorted(guest.PAGE.parent.rglob("*.module")))
    files.extend(sorted((guest.ROOT / "lib/gslt").rglob("*.metta")))
    files.extend(sorted((guest.ROOT / "lib").glob("tcalc_gslt*.metta")))
    for path in files:
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    path = folder / f"{guest.LANG}-{digest.hexdigest()}.signature.json"
    if path.is_file():
        data = json.loads(path.read_text())
        return Signature(frozenset(data["words"]), {k: tuple(v) for k, v in data["ports"].items()},
                         frozenset(data["clauses"]))
    info = guest.read_signature(binary, guest.PAGE)
    with tempfile.NamedTemporaryFile(mode="w", dir=folder, delete=False) as out:
        json.dump({"words": sorted(info.words), "ports": info.ports, "clauses": sorted(info.clauses)}, out)
    Path(out.name).replace(path)
    return info


def emit(options, binary, program, prelude, work):
    path = options.source
    if options.expression is not None:
        path = work / "question.metta"
        path.write_text(options.expression + "\n")
    interface = emission_signature(binary, options.work, program)
    sig, facts, goal = guest.prepare(binary, prelude, path.resolve(strict=True), interface=interface)
    text = provide(program, sig, facts) + goal + "\n"
    options.emit.write_text(text)
    print(f"{guest.LANG} wrote {len(text.encode())} bytes including {len(prelude)} prelude rows "
          f"and {len(facts)} input facts")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("language", choices=["petta", "he"])
    parser.add_argument("--compiled", type=Path)
    parser.add_argument("--emit", type=Path, help="write the complete Transform question")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--source", type=Path, help="a guest file, with imports relative to it")
    source.add_argument("--expression", help="guest program text")
    parser.add_argument("--he-reference", default=os.environ.get("HE_METTA_BIN", ""))
    parser.add_argument("--he-library", default=os.environ.get("CETTA_HE_LIBRARY"))
    parser.add_argument("--session-runner", type=Path)
    parser.add_argument("--budget", type=int, default=100000)
    options = parser.parse_args()
    if bool(options.emit) != (options.source is not None or options.expression is not None):
        parser.error("--emit needs exactly one of --source or --expression")
    if options.emit and options.session_runner:
        parser.error("--session-runner requires running the guest checks")
    if options.budget <= 0:
        parser.error("budget must be positive")
    if options.language == "he":
        import check_he_definition as he
        if options.emit:
            he.LIBRARY = he.library_rows(options)
        else:
            he.configure(options)
    binary = options.cetta.resolve(strict=True)
    options.work.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=options.work.resolve(), prefix="guest-") as tmp:
        work = Path(tmp)
        interface_for = (lambda text: emission_signature(binary, options.work, text)) if options.emit else None
        program = guest.load_program(binary, work, options.compiled, interface_for=interface_for)
        prelude = guest.atoms_of(binary, guest.PRELUDE)
        if options.emit:
            emit(options, binary, program, prelude, work)
        else:
            runner = options.session_runner.resolve(strict=True) if options.session_runner else None
            exercise(binary, program, prelude, work, options.budget, runner)


if __name__ == "__main__":
    main()
