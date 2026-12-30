#!/usr/bin/env python3
"""Find a checked path after transporting both endpoints to a common stage."""

import argparse
import base64
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory
from check_contextual_gslt import refuses_calls, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    module = here / "stage_search.module"
    library = here.parents[1] / "lib/tcalc_gslt_stage_search.metta"
    opening = f"!(import! &self {json.dumps(str(library))})"
    location = json.dumps(str(module))
    fact = '(relation-table "Enabled" (sorts "Value") (tuple ("Seed")))'
    program = work / "joined.tcalc"
    compile_driver = work / "compile.metta"
    compile_driver.write_text("\n".join((opening, compile_theory(module, "Joined", program, firings=True), "")))
    reply = run(binary, compile_driver).splitlines()[1:]
    image = program.read_text()
    assert reply == [f'(compiled "Joined" {image.count("(transform ")-1} 1)'], reply
    assert all(f'(transform "{name}"' in image for name in ("Beneath", "Open", "Arrive", "Finish"))
    assert not re.search(r"^\((infer|rewrite|equation|context|mode) ", image, re.M)
    driver = work / "search.metta"
    driver.write_text(f'''{opening}
(= (left) (at (stage {location} "Left") "Term" ("Box" (lam ("Start" ^0)))))
(= (right) (at (stage {location} "Right") "Term" ("Box" (lam ("Goal" ^0)))))
(= (early) (stage {location} "Early"))
(= (joined) (stage {location} "Joined" (relations {fact})))
(= (left-map) (to (early) (interpret (sorts) (operators ("Start" "\\"Begin\\"(x)")) (judgments))))
(= (right-map) (to (early) (interpret (sorts) (operators) (judgments))))
(= (later) (to (joined) (extend "Grow")))
(= (early-probe) (probe (early) (via (left-map)) (via (right-map))))
(= (joined-probe) (probe (joined) (via (left-map) (later)) (via (right-map) (later))))
(= (closed-probe) (probe (stage {location} "Right") (via) (via)))
(= (no-path) (at (stage {location} "Right") "Term" ("Box" (lam ("Start" ^0)))))
(= (first-only 0) (some (closed-probe)))
(= (probes 0) (some (early-probe)))
(= (probes 1) none)
(= (probes 2) (some (probe (joined) (via) (via))))
(= (probes 2) (some (joined-probe)))
!(gslt:probe-transform-stage (left) (right) (early-probe) LNil 1000)
!(gslt:search-transform-stages probes (left) (right) LNil (rounds 0 1 1000))
!(gslt:search-transform-stages probes (left) (right) LNil (rounds 2 4 1000))
!(gslt:probe-transform-stage (no-path) (right) (closed-probe) LNil 1000)
!(gslt:search-transform-stages first-only (no-path) (right) LNil (rounds 0 0 1000))
!(gslt:probe-transform-stage (left) (right)
     (probe (early) (via (left-map)) (via (right-map) (later))) LNil 3000)
!(gslt:probe-transform-stage (left) (right)
     (probe (early) (via (left-map) (to (early) (extend "Grow"))) (via (right-map))) LNil 3000)
!(gslt:probe-transform-stage (at (stage {location} "Left") "Other" ("Box" (lam ("Start" ^0))))
     (right) (joined-probe) LNil 3000)
!(gslt:probe-transform-stage (no-path)
     (at (stage {location} "RightCopy") "Term" ("Box" (lam ("Start" ^0))))
     (closed-probe) LNil 3000)
!(gslt:probe-transform-stage (left) (right) (joined-probe) LNil
     (work 3000 (internal (presented (presentations same (show "Value" ("Seed") ("Seed")))))))
''')
    (early, prefix, found, absent, open_prefix, mismatched, wrong_extension, bad_point,
     same_program, at_join) = run(binary, driver).splitlines()[1:]
    assert early == "(stage-path pending)", early
    assert prefix == "(not-yet 2)", prefix
    assert found.startswith("(found (probe-at 2 "), found
    assert found.count('(extend "Grow")') == 2, found
    assert absent == "(stage-path absent)", absent
    assert open_prefix == "(not-yet 1)", open_prefix
    assert mismatched.startswith('(gslt:invalid "the routes must reach the same named stage'), mismatched
    assert wrong_extension.startswith('(gslt:invalid "the compiled map has different stage presentations"'), wrong_extension
    assert bad_point.startswith('(gslt:invalid "the endpoint is not formed at its stage"'), bad_point
    assert same_program.startswith('(gslt:invalid "the routes must reach the same named stage'), same_program
    # Value is a sort of Joined alone. A route checks its source terms
    # before the destination's listing can be interpreted.
    assert at_join.startswith('(Ok (prove "Value"') and '"reading.show.0.0"' in at_join, at_join

    proof = found[found.index('(prove "Value"'):-1]
    assert re.findall(r'"\b(Open|Arrive|Finish)\b"', proof) == ["Open", "Arrive", "Finish"], proof
    assert proof.count('"Beneath"') == 3 and '"reading.supply"' in proof, proof
    check = work / "read-witness.metta"
    request = driver.read_text().split("!(gslt:probe-transform-stage", 1)[0]

    def replay(claim, environment):
        stage = f'(stage {location} "Joined" (relations {environment}))'
        check.write_text(request + f"""
!(case (gslt:compile-probe-stage {stage} LNil)
   (((Ok (StageProgram $stage $_ $image))
     (gslt:run-stage-goal $image (check-proof {claim}) "budget=4000"))))
""")
        return run(binary, check).splitlines()[-1]

    assert replay(proof, fact).startswith("((proof checked ")
    def invalid(changed, environment=fact):
        result = replay(changed, environment)
        assert result.startswith("((proof invalid-witness "), result
    invalid(proof, '(relation-table "Enabled" (sorts "Value"))')
    invalid(proof, fact.replace('"Seed"', '"Goal" ("Seed")'))
    invalid(proof.replace('"Finish"', '"Wander"', 1))
    assert '(0 "stage.move")' in proof
    invalid(proof.replace('(0 "stage.move")', '(1 "stage.move")', 1))
    invalid(proof.replace('(0 "stage.accept")', '', 1))
    invalid(proof.replace('(0 "stage.accept")', '(0 "stage.accept") (0 "stage.accept")', 1))
    invalid(proof.replace('(0 "stage.accept")', '(-1 "stage.accept")', 1))
    check_stage_choice(binary, work, request)
    for name, question, record, part in (
            ("path-receipt", "gslt:check-transform-stage-path $record", found, '("Start" ^0)'),
            ("stage-receipt", "gslt:check-transform-stages probes (left) (right) $record", found, '("Start" ^0)'),
            ("path-proof", "gslt:check-transform-stage-path (left) (right) (joined-probe) $record", proof, '("Goal" ^0)')):
        refuses_calls(binary, work / f"{name}-call.metta", request, f"({question} LNil 3000)", record, part)
    wrong_target = proof.replace('~>* ("Box" (lam ("Goal" ^0)))', '~>* ("Box" (lam ("Prepared" ^0)))', 1)
    assert wrong_target != proof
    driver.write_text(request + f'''
!(gslt:check-transform-stage-path {found} LNil 3000)
!(gslt:check-transform-stages probes (left) (right) {found} LNil 3000)
!(gslt:check-transform-stages probes (right) (left) {found} LNil 3000)
!(gslt:check-transform-stages probes (left) (right) {found.replace('probe-at 2', 'probe-at -1')} LNil 3000)
!(gslt:check-transform-stage-path (left) (right) (joined-probe) {wrong_target} LNil 3000)
(= (seed) (at (stage {location} "Right") "Term" ("Seed")))
!(gslt:search-transform-stages first-only (seed) (seed) LNil (rounds 0 0 1))
!(gslt:search-transform-stages first-only (seed) (seed) LNil (rounds 1 12 50))
''')
    checked, pinned, swapped, negative, wrong, low_work, retry = run(binary, driver).splitlines()[1:]
    assert checked == f"(Ok {proof})", checked
    assert pinned == checked, pinned
    assert swapped.startswith('(gslt:invalid "the receipt belongs to different endpoints"'), swapped
    assert negative.startswith('(gslt:invalid "expected a natural probe index"'), negative
    assert wrong.startswith('(gslt:invalid "the path has different endpoints from the probe"'), wrong
    assert low_work == "(not-yet 1)", low_work
    assert retry.startswith("(found (probe-at 0 ") and '(prove "Term" ("Seed") ~>* ("Seed") (recorded ' in retry, retry
    check_readings(binary, work, opening, json.dumps(str(here / "internal_conversion.module")))
    check_input_values(binary, work, opening, location)
    print("The diagonal search reaches a common authored stage with two checked routes and a replayable path.")


def check_input_values(binary, work, opening, location):
    """The needed value is an application absent from every rule of Requests."""
    setup = opening + f'''
(= (where) (stage {location} "Requests"))
(= (sites 0) (some (probe (where) (via) (via))))
(= (visits 0) (some (visit (where) (via))))
(= (start) (at (where) "Result" ("Ask")))
(= (finish) (at (where) "Result" ("Pick" ("Wrap" ("Key")))))
(= (observed $stage $sort $term $work) (== $term ("Pick" ("Wrap" ("Key")))))
'''
    # The probe itself enumerates inputs. A small allowance leaves the
    # request open, and the same stage finds the value without a hint.
    script = work / "request-values.metta"
    script.write_text(setup + '''
!(gslt:probe-transform-stage (start) (finish) (probe (where) (via) (via)) LNil 10000)
!(gslt:search-transform-stages sites (start) (finish) LNil (rounds 0 0 50))
!(gslt:search-transform-stages sites (start) (finish) LNil (rounds 36 36 1000))
!(gslt:observe-transform-stages visits (start) observed LNil (rounds 36 36 1000))
''')
    direct, early, path, observed = run(binary, script).splitlines()[1:]
    assert direct.startswith('(Ok (prove "Result"') and '("Pick" ("Wrap" ("Key")))' in direct, direct
    assert early == "(not-yet 1)", early
    for answer in (path, observed):
        assert answer.startswith("(found (probe-at 0 37000)"), answer
        assert '("Pick" ("Wrap" ("Key")))' in answer and "(suggest" not in answer, answer
        assert re.findall(r'"(Select|Echo)"', answer) == ["Select", "Echo"], answer
        assert answer.count('"reading.operand.constructor.') == 2, answer
    refuses_calls(binary, work / "observation-call.metta", setup,
                  "(gslt:check-transform-observation visits (start) observed $record LNil 4000)",
                  observed, '("Ask")')
    changed = re.sub(r'\(\d+ "reading.operand.constructor.\d+"\)', '', path, count=1)
    assert changed != path
    script.write_text(setup + f'''
!(gslt:check-transform-stages sites (start) (finish) {path} LNil 4000)
!(gslt:check-transform-observation visits (start) observed {observed} LNil 4000)
!(gslt:check-transform-stages sites (start) (finish) {changed} LNil 4000)
''')
    first, second, refused = run(binary, script).splitlines()[1:]
    assert first.startswith('(Ok (prove "Result"') and first == second, (first, second)
    assert refused.startswith('(gslt:invalid "the path does not replay'), refused


def check_stage_choice(binary, work, request):
    script = work / "mixed.metta"
    setup = request + '''
(= (read-at $stage) (if (== $stage (early)) presentation
  (presented (presentations same (show "Value" ("Seed") ("Seed"))))))
(= (receive $stage) (read-at $stage))
(= (ambiguous $stage) presentation)
(= (ambiguous $stage) equational)
'''
    original = '(work 3500 (internal (by-stage read-at)))'
    script.write_text(setup + f'''
!(gslt:at-probe (early-probe) {original})
!(gslt:probe-transform-stage (left) (right) (joined-probe) LNil (work 3500 (internal (by-stage ambiguous))))
!(gslt:search-transform-stages probes (left) (right) LNil (rounds 2 2 {original}))
''')
    early, ambiguous, found = run(binary, script).splitlines()[1:]
    assert early == "(Ok 3500 presentation)", early
    assert ambiguous.startswith('(gslt:invalid "a stage needs exactly one internal reading"'), ambiguous
    selected = '(work 3500 (internal (presented (presentations same (show "Value" ("Seed") ("Seed"))))))'
    assert found.startswith(f"(found (probe-at 2 {selected})") and "by-stage" not in found, found
    receiver = '(work 5000 (internal (by-stage receive)))'
    script.write_text(setup + f'''
!(gslt:check-transform-stages probes (left) (right) {found} LNil {receiver})
!(gslt:check-transform-stages probes (left) (right) {found} LNil 5000)
!(gslt:check-transform-stages probes (left) (right) {found.replace(selected, original)} LNil {receiver})
''')
    read, different, indirect = run(binary, script).splitlines()[1:]
    assert read.startswith('(Ok (prove "Value"'), read
    assert different.startswith('(gslt:invalid "the probe and receiver use different internal readings"'), different
    assert indirect.startswith('(gslt:invalid "expected a concrete internal reading"'), indirect


def check_readings(binary, work, opening, location):
    theory = f'(stage {location} "Calls" (relations (relation-table "allowed" (sorts "Term" "Term") (tuple ("B") ("C")))))'
    script = work / "readings.metta"
    setup = f'''{opening}
(= (single) {theory})
(= (at-zero 0) (some (probe (single) (via) (via))))
(= (find-at $head $unit)
   (gslt:search-transform-stages at-zero (at (single) "Term" ($head))
     (at (single) "Term" ("Done")) LNil (rounds 0 0 $unit)))
'''
    script.write_text(setup + '''
!(find-at "Ask" 2000)
!(find-at "Ask" (work 2000 (internal presentation)))
!(find-at "Ask" (work 2000 (internal equational)))
!(find-at "Listed" (work 2000 (internal equational)))
!(find-at "Ask" (work 2000 (internal missing)))
''')
    default, literal, found, fact, bad = run(binary, script).splitlines()[1:]
    assert default == literal == "(not-yet 1)", (default, literal)
    assert found.startswith("(found (probe-at 0 (work 2000 (internal equational)))"), found
    assert '.forward.0.Alias"' in found and '"Fire"' in found, found
    assert all(name in fact for name in ('"reading.supply"', '.reverse.0.Alias"', '.forward.0.Result"')), fact
    assert bad.startswith("(gslt:invalid "), bad
    script.write_text(setup + f'''
!(gslt:check-transform-stage-path {found} LNil (work 4000 (internal equational)))
!(gslt:check-transform-stages at-zero (at (single) "Term" ("Listed")) (at (single) "Term" ("Done"))
  {fact} LNil (work 4000 (internal equational)))
!(gslt:check-transform-stage-path {found} LNil 4000)
!(gslt:check-transform-stage-path {found.replace('(internal equational)', '(internal presentation)')} LNil 4000)
''')
    replay, listed, mismatch, changed = run(binary, script).splitlines()[1:]
    assert all(x.startswith('(Ok (prove "Term"') for x in (replay, listed)), (replay, listed)
    assert mismatch.startswith('(gslt:invalid "the probe and receiver use different internal readings"'), mismatch
    assert changed.startswith('(gslt:invalid "the path does not replay at the common stage"'), changed
    check_choices(binary, script, setup)
    conditional = setup.replace('"Calls"', '"Conditions"')
    script.write_text(conditional + '''
!(find-at "UsesGood" 35000)
!(find-at "UsesGood" (work 35000 (internal equational)))
!(find-at "UsesBad" (work 35000 (internal equational)))
''')
    literal, guarded, nested = run(binary, script).splitlines()[1:]
    assert literal == "(not-yet 1)" and '.forward.0.Granted"' in guarded, (literal, guarded)
    # Two distinct uses of Ask. The DAG shares their identical choices.
    assert '.forward.0.Denied"' in nested and nested.count('.forward.0.Alias"') == 2, nested
    assert nested.count('"Input"') == 2, nested
    script.write_text(conditional + f'!(gslt:pack-stage-path {nested})\n')
    shared = run(binary, script).splitlines()[-1]
    packet = re.search(r'\(qdag "([^"]+)"\)', shared)
    assert packet, shared
    dag = base64.b64decode(packet[1], validate=True)
    assert dag.startswith(b"QDAG0001TCTERM01") and dag.count(b".forward.0.Alias") == 1, dag
    corrupt = shared.replace(packet[1], packet[1][:-4])
    script.write_text(conditional + f"""
!(gslt:check-transform-stage-path {shared} LNil (work 35000 (internal equational)))
!(gslt:check-transform-stage-path {corrupt} LNil (work 35000 (internal equational)))
!(gslt:check-transform-stage-path {shared.replace('"UsesBad"', '"UsesGood"')} LNil (work 35000 (internal equational)))
""")
    received, damaged, wrong = run(binary, script).splitlines()[1:]
    assert received.startswith('(Ok (prove "Term"'), received
    assert all(x.startswith('(gslt:invalid ') for x in (damaged, wrong)), (damaged, wrong)
    script.write_text(conditional + f'''
!(gslt:check-transform-stages at-zero (at (single) "Term" ("UsesGood")) (at (single) "Term" ("Done"))
  {guarded} LNil (work 35000 (internal equational)))
!(gslt:check-transform-stages at-zero (at (single) "Term" ("UsesBad")) (at (single) "Term" ("Done"))
  {nested} LNil (work 35000 (internal equational)))
''')
    checked = run(binary, script).splitlines()[1:]
    assert len(checked) == 2 and all(r.startswith('(Ok (prove "Term"') for r in checked), checked
    check_observations(binary, work, setup)


def check_choices(binary, script, setup):
    listing = ('(presentations same (show "Term" ("A") ("E") ("B")) '
               '(show "Term" ("B") ("A")) (show "Term" ("C") ("D")))')
    work = f'(work 4000 (internal (presented {listing})))'
    script.write_text(setup + f'''
!(find-at "Both" {work})
!(find-at "Listed" {work})
!(find-at "Ask" {work})
''')
    proof, fact, miss = run(binary, script).splitlines()[1:]
    assert proof.startswith(f"(found (probe-at 0 {work})"), proof
    assert re.findall(r'"reading.show.(\d+.\d+)"', proof) == ["0.1", "2.0"], proof
    assert re.findall(r'"reading.show.(\d+.\d+)"', fact) == ["1.0", "2.0"], fact
    assert '"reading.supply"' in fact, fact
    assert miss == "(not-yet 1)", miss
    more = work.replace("4000", "8000")
    changed = more.replace('("E") ("B")', '("B") ("E")')
    script.write_text(setup + f'''
!(gslt:check-transform-stage-path {proof} LNil {more})
!(gslt:check-transform-stages at-zero (at (single) "Term" ("Listed")) (at (single) "Term" ("Done"))
  {fact} LNil {more})
!(gslt:check-transform-stage-path {proof} LNil {changed})
!(gslt:check-transform-stage-path {proof.replace("reading.show.0.1", "reading.show.0.0")} LNil {more})
''')
    replay, listed, mismatch, changed = run(binary, script).splitlines()[1:]
    assert all(x.startswith('(Ok (prove "Term"') for x in (replay, listed)), (replay, listed)
    assert mismatch.startswith('(gslt:invalid "the probe and receiver use different internal readings"'), mismatch
    assert changed.startswith('(gslt:invalid "the path does not replay at the common stage"'), changed


def check_observations(binary, work, setup):
    """A property can witness an endpoint before the whole search finishes."""
    script = work / "observations.metta"
    setup += '''
(= (visits 0) (some (visit (single) (via))))
(= (input) (at (single) "Term" ("A")))
(= (question) (at (single) "Term" ("Ask")))
(= (ticket $stage $sort $term $n) (and (== $sort "Ticket") (== $term ("Receipt"))))
(= (finished $stage $sort $term $n) (== $term ("Done")))
(= (later $stage $sort $term $n) (and (>= $n 7000) (ticket $stage $sort $term $n)))
'''
    script.write_text(setup + '''
!(gslt:observe-transform-stages visits (input) ticket LNil (rounds 0 0 5000))
!(gslt:observe-transform-stages visits (input) later LNil (rounds 0 0 5000))
!(gslt:observe-transform-stages visits (input) later LNil (rounds 1 1 5000))
!(gslt:observe-transform-stages visits (question) finished LNil (rounds 0 0 1000))
!(gslt:observe-transform-stages visits (question) finished LNil (rounds 0 0 (work 5000 (internal equational))))
''')
    ticket, low, later, literal, found = run(binary, script).splitlines()[1:]
    assert ticket.startswith("(found ") and '(prove (sorts "Term" "Ticket") ("A") ~>* ("Receipt")' in ticket, ticket
    assert low == literal == "(not-yet 1)" and later.startswith("(found (probe-at 0 10000)"), (low, later, literal)
    assert '"Input"' in found and '.forward.0.Alias"' in found, found
    script.write_text(setup + f'''
!(gslt:check-transform-observation visits (input) ticket {ticket} LNil 1000)
!(gslt:check-transform-observation visits (question) finished {found} LNil (work 5000 (internal equational)))
!(gslt:check-transform-observation visits (input) finished {ticket} LNil 1000)
!(gslt:check-transform-observation visits (input) ticket {ticket.replace('"Issue"', '"Fire"')} LNil 1000)
!(gslt:check-transform-observation visits (input) ticket {ticket.replace('probe-at 0', 'probe-at 1')} LNil 1000)
''')
    first, second, predicate, witness, missing = run(binary, script).splitlines()[1:]
    assert first.startswith('(Ok (prove (sorts "Term" "Ticket")') and second.startswith('(Ok (prove "Term"'), (first, second)
    assert predicate.startswith('(gslt:invalid "the observation did not accept'), predicate
    assert witness.startswith('(gslt:invalid "the path does not replay'), witness
    assert missing.startswith('(gslt:invalid "the probe is absent'), missing


if __name__ == "__main__":
    main()
