#!/usr/bin/env python3
"""Compile, derive, replay and refuse an authored dependent collection module."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run
from guest_derivations import forms


def check_choices(label, receipts):
    """Check assignments and the parent of each field in source order."""
    if label not in ("pair-bag", "permuted-bag", "permuted-set", "dedup-set"):
        assert len(receipts) == 1, (label, receipts)
        return
    expected = {("5", ("Zero",)), ("6", ("Zero", "Zero"))}
    if label != "dedup-set":
        rule = "6" if label == "permuted-set" else "4"
        expected = {(rule, ("Zero", "One")), (rule, ("One", "Zero"))}
    seen = []
    for receipt in receipts:
        [(_, *children, root)] = forms(receipt)
        tag, rule, *bindings = root[2]
        assert tag == "instance", root
        fields = tuple(json.loads(term[0]) for name, term in bindings if name in ('"x"', '"y"'))
        parents = tuple(int(i) for i in root[4][1:])
        assert set(parents) == set(range(1, len(children) + 1)), root
        assert fields == tuple(json.loads(children[i-1][1][2][-1][0]) for i in parents), receipt
        seen.append((rule, fields))
    assert len(seen) == len(expected) and set(seen) == expected, (label, seen)


def nested_steps(binary, source, library, work):
    """The outside endpoints coincide. Only the demanded child changes."""
    rule = '''ThroughBag : if "Check"("Nat"(), {"Zero"(), "One"()}) ~> "Check"("Nat"(), {"One"()})
        then "Done"() ~> "Done"();'''
    wrong = rule.replace("ThroughBag", "ThroughMixed").replace('"One"', '"Tt"')
    header = "    Rewrites {"
    original = source.read_text()
    assert original.count(header) == 1
    driver = [f'!(import! &self {json.dumps(str(library))})']
    for label, rows in [("valid", rule), ("crossed", wrong), ("combined", rule + "\n" + wrong)]:
        path = work / f"through-{label}.module"
        path.write_text(original.replace(header, f"{header}\n      {rows}"))
        driver.append(compile_theory(path, "Universe", work / f"through-{label}.tcalc"))
    path = work / "through.metta"
    path.write_text("\n".join(driver) + "\n")
    read, accepted, crossed, combined = run(binary, path).splitlines()
    assert (read, accepted) == ("true", '(compiled "Universe" 12 0)'), (read, accepted)
    for result in (crossed, combined):
        assert result.startswith("(gslt:refused ") and '"ThroughMixed"' in result, result
    text = (work / "through-valid.tcalc").read_text()
    goal = '(prove "Answer" ("Done") ~> ("Done"))'
    _, (proof, verdict) = query(binary, work, "through", text, goal)
    assert verdict.startswith("(proof proved "), verdict
    assert '(rewrite "ThroughBag"' in proof and '(rewrite "PeelBag"' in proof, proof
    for label, proposal, result in [
        ("ok", proof, "checked"),
        ("wrong-child", proof.replace('"PeelBag"', '"EachBag"'), "invalid-witness"),
        ("wrong-fibre", proof.replace('"One"', '"Tt"'), "invalid-witness"),
    ]:
        _, verdicts = query(binary, work, f"through-{label}", text, f"{goal[:-1]} {proposal})")
        assert len(verdicts) == 1 and verdicts[0].startswith(f"(proof {result} "), verdicts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    source = args.source.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"

    universe = work / "universe.tcalc"
    assumed_each = work / "with-assumed-each.tcalc"
    driver = work / "dependent-collections.metta"
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        compile_theory(source, "Universe", universe),
        compile_theory(source, "WithAssumedEach", assumed_each),
        compile_theory(source, "BadBool", work / "bad-bool.tcalc"),
        compile_theory(source, "BadHetero", work / "bad-hetero.tcalc"),
        "",
    ]))
    lines = run(binary, driver).splitlines()
    assert lines[0] == "true", lines
    assert lines[1] == '(compiled "Universe" 11 0)', lines
    assert lines[2] == '(compiled "WithAssumedEach" 12 0)', lines
    assert lines[3].startswith('(gslt:refused "a judgment argument has the wrong sort"'), lines
    assert lines[4].startswith('(gslt:refused "a judgment argument has the wrong sort"'), lines

    program = universe.read_text()
    assumed_program = assumed_each.read_text()
    assert '(mode allClosed (in 0 1) (out) (telescope (Pi "U" (a. (Pi (HashBag ("El" a))' in program, program
    assert '(mode allClosedSet (in 0 1) (out) (telescope (Pi "U" (a. (Pi (HashSet ("El" a))' in program, program
    assert '(each (HashBag ("El" $a)) $xs (x. (relation "closed" (sorts "U" ("El" $a)) $a x)))' in program, program
    assert '(each (HashSet ("El" $a)) $xs (x. (relation "closed" (sorts "U" ("El" $a)) $a x)))' in program, program

    cases = [
        ("empty-bag", program, '(derive allClosed ("Nat") ((HashBag ("El" ("Nat")))))', "answered"),
        ("single-bag", program, '(derive allClosed ("Nat") ((HashBag ("El" ("Nat"))) ("Zero")))', "answered"),
        ("pair-bag", program, '(derive allClosed ("Nat") ((HashBag ("El" ("Nat"))) ("Zero") ("One")))', "answered"),
        ("permuted-bag", program, '(derive allClosed ("Nat") ((HashBag ("El" ("Nat"))) ("One") ("Zero")))', "answered"),
        ("dedup-set", program, '(derive allClosedSet ("Nat") ((HashSet ("El" ("Nat"))) ("Zero") ("Zero")))', "answered"),
        ("permuted-set", program, '(derive allClosedSet ("Nat") ((HashSet ("El" ("Nat"))) ("One") ("Zero")))', "answered"),
        ("assumed-one", program, '(derive assumedAll ("Bool") ("Tt"))', "answered"),
        ("assumed-each-3-repeats", assumed_program, '(derive assumedEach ("Bool") ("Tt"))', "answered"),
        ("wrong-carrier-fiber", program, '(query allClosed ("Bool") ((HashBag ("El" ("Nat"))) ("Zero")))', "refused"),
        ("wrong-element-fiber", program, '(query allClosed ("Bool") ((HashBag ("El" ("Bool"))) ("Zero")))', "refused"),
        ("hetero-bag", program, '(query allClosed ("Nat") ((HashBag ("El" ("Nat"))) ("Zero") ("Tt")))', "refused"),
        ("hetero-set", program, '(query allClosedSet ("Nat") ((HashSet ("El" ("Nat"))) ("Zero") ("Tt")))', "refused"),
    ]
    for label, prog, goal, expected in cases:
        statuses, trace = query(binary, work, label, prog, goal)
        assert len(statuses) == 1 and statuses[0].endswith(f" {expected})"), (label, statuses, trace)
        receipts = [line for line in trace if line.startswith("(derivation ")]
        if expected != "answered":
            assert not receipts, (label, receipts)
            continue
        check_choices(label, receipts)
        for i, receipt in enumerate(receipts):
            _, replayed = query(binary, work, f"{label}-{i}-replay", prog, f"(read-judgment {receipt})")
            assert replayed[-1].startswith("(judgment-proof checked "), (label, replayed)
            tampered = receipt.replace('"Nat"', '"Bool"', 1) if '"Nat"' in receipt else receipt.replace('"Bool"', '"Nat"', 1)
            _, bad = query(binary, work, f"{label}-{i}-tampered", prog, f"(read-judgment {tampered})")
            assert bad[-1] == "(judgment-proof invalid)", (label, bad)

    proof_cases = [
        ("each-bag-3-repeats",
         '(prove "Answer" ("Check" ("Nat") ((HashBag ("El" ("Nat"))) ("Zero") ("One") ("Zero"))) ~> ("Done"))',
         True, ('"EachBag"', '(each-proof (judgment 1) (judgment 2) (judgment 3))')),
        ("each-set-3-repeats",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero") ("One") ("Zero"))) ~> ("Done"))',
         True, ('"EachSet"', '(each-proof (judgment 1) (judgment 2))')),
        ("splice-peel-bag",
         '(prove "Answer" ("Check" ("Nat") ((HashBag ("El" ("Nat"))) ("Zero") ("One") ("Zero"))) ~> ("Check" ("Nat") ((HashBag ("El" ("Nat"))) ("One") ("Zero"))))',
         True, ('"PeelBag"',)),
        ("conv-zero-eq",
         '(prove (HashBag ("El" ("Nat"))) ((HashBag ("El" ("Nat"))) ("ZeroAlias") ("One") ("Zero")) = ((HashBag ("El" ("Nat"))) ("Zero") ("One") ("Zero")))',
         True, ('"ZeroEq"',)),
        ("conv-zero-each-step",
         '(prove "Answer" ("Check" ("Nat") ((HashBag ("El" ("Nat"))) ("ZeroAlias") ("One") ("Zero"))) ~> ("Done"))',
         True, ('"ZeroEq"', '"EachBag"', '(each-proof (judgment 1) (judgment 2) (judgment 3))')),
        ("conv-zero-set-order-ab",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero") ("ZeroAlias"))) ~> ("Done"))',
         True, ('"ZeroEq"', '"EachSet"', '(each-proof (judgment 1))')),
        ("conv-zero-set-order-ba",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("ZeroAlias") ("Zero"))) ~> ("Done"))',
         True, ('"ZeroEq"', '"EachSet"', '(each-proof (judgment 1))')),
        ("conv-zero-set-alias-only",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("ZeroAlias"))) ~> ("Done"))',
         True, ('"ZeroEq"', '"EachSet"', '(each-proof (judgment 1))')),
        ("conv-zero-set-collapse-ab",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero") ("ZeroAlias") ("One"))) ~> ("Done"))',
         True, ('"ZeroEq"', '"EachSet"', '(each-proof (judgment 1) (judgment 2))')),
        ("conv-zero-set-collapse-ba",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("ZeroAlias") ("Zero") ("One"))) ~> ("Done"))',
         True, ('"ZeroEq"', '"EachSet"', '(each-proof (judgment 1) (judgment 2))')),
        ("conv-alias-empty",
         '(prove "Answer" ("Check" ("NatAlias") ((HashBag ("El" ("NatAlias"))))) ~> ("Done"))',
         True, ('"EachBag"',)),
        ("unassumed-bool-each-refused",
         '(prove "Answer" ("Check" ("Bool") ((HashBag ("El" ("Bool"))) ("Tt"))) ~> ("Done"))',
         False, ()),
    ]
    for label, goal, expect_proved, expected_tokens in proof_cases:
        task = work / f"{label}.tcalc"
        task.write_text(f"{program}\n{goal}\n")
        out = run(binary, "--lang", "tcalc", task).splitlines()
        if not expect_proved:
            assert len(out) == 1 and out[0].startswith("(proof refused "), (label, out)
            continue
        assert len(out) == 2 and out[-1].startswith("(proof proved "), (label, out)
        for token in expected_tokens:
            assert token in out[0], (label, token, out[0])
        replay = work / f"{label}-replay.tcalc"
        replay.write_text(f"{program}\n{goal[:-1]} {out[0]})\n")
        checked = run(binary, "--lang", "tcalc", replay).splitlines()
        assert checked[0].startswith("(proof checked "), (label, checked)
        if label in ("conv-zero-set-order-ab", "conv-zero-set-order-ba"):
            tampered = out[0].replace("(each-proof (judgment 1))", "(each-proof (judgment 1) (judgment 1))", 1)
            assert tampered != out[0], (label, out[0])
            bad_replay = work / f"{label}-tampered-replay.tcalc"
            bad_replay.write_text(f"{program}\n{goal[:-1]} {tampered})\n")
            bad_checked = run(binary, "--lang", "tcalc", bad_replay).splitlines()
            assert not bad_checked[0].startswith("(proof checked "), (label, bad_checked)

    # Without ZeroEq: both HashSet element orders involving ZeroAlias are refused (order-invariant),
    # while HashSet #{Zero} still proves and replays cleanly.
    no_zero_eq_source = work / "DependentCollectionsNoZeroEq.module"
    src_text = source.read_text()
    zero_eq_line = '      ZeroEq . |- "ZeroAlias"() = "Zero"();\n'
    assert zero_eq_line in src_text, "expected ZeroEq line in DependentCollections.module"
    no_zero_eq_source.write_text(src_text.replace(zero_eq_line, "", 1))
    no_zero_eq_tcalc = work / "universe-no-zero-eq.tcalc"
    no_zero_eq_driver = work / "no-zero-eq.metta"
    no_zero_eq_driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        compile_theory(no_zero_eq_source, "Universe", no_zero_eq_tcalc),
        "",
    ]))
    no_zero_eq_lines = run(binary, no_zero_eq_driver).splitlines()
    assert no_zero_eq_lines[0] == "true", no_zero_eq_lines
    assert no_zero_eq_lines[1] == '(compiled "Universe" 11 0)', no_zero_eq_lines
    no_zero_eq_program = no_zero_eq_tcalc.read_text()
    no_zero_eq_cases = [
        ("no-zeroeq-set-zero-ok",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero"))) ~> ("Done"))',
         True),
        ("no-zeroeq-set-order-ab-refused",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero") ("ZeroAlias"))) ~> ("Done"))',
         False),
        ("no-zeroeq-set-order-ba-refused",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("ZeroAlias") ("Zero"))) ~> ("Done"))',
         False),
        ("no-zeroeq-set-alias-refused",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("ZeroAlias"))) ~> ("Done"))',
         False),
    ]
    for label, goal, expect_proved in no_zero_eq_cases:
        task = work / f"{label}.tcalc"
        task.write_text(f"{no_zero_eq_program}\n{goal}\n")
        out = run(binary, "--lang", "tcalc", task).splitlines()
        if not expect_proved:
            assert len(out) == 1 and out[0].startswith("(proof refused "), (label, out)
        else:
            assert len(out) == 2 and out[-1].startswith("(proof proved "), (label, out)
            replay = work / f"{label}-replay.tcalc"
            replay.write_text(f"{no_zero_eq_program}\n{goal[:-1]} {out[0]})\n")
            checked = run(binary, "--lang", "tcalc", replay).splitlines()
            assert checked[0].startswith("(proof checked "), (label, checked)

    nested_steps(binary, source, library, work)
    print("Dependent collection steps, local assumptions and conversions replayed. "
          "Wrong fibres and forged nested steps were refused.")


if __name__ == "__main__":
    main()
