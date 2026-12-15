#!/usr/bin/env python3
"""S7(ii) and S7(iii) CeTTa replay verification for dependent collection stage transport.

Checks:
1. S7(ii) equational stage transport (Stage 1 without ZeroEq -> Stage 2 with ZeroEq):
   - Stage-1 certificates for CheckSet(Nat, #{Zero}) ~> Done and CheckSet(Nat, #{Zero, One}) ~> Done
     replay BIT-FOR-BIT UNCHANGED against BOTH Stage 1 and Stage 2 compiled programs.
   - Stage 1 refuses CheckSet(Nat, #{Zero, ZeroAlias}) and CheckSet(Nat, #{ZeroAlias, Zero});
     Stage 2 proves and replays both with identical single-citation HashSet proofs, and refuses
     tampered 2-citation replays.
2. S7(iii) growth beyond equations:
   - Stage 3a (constructor + host rewrite growth: adds Two : El Nat, same-kind/same-result
     AltSet (a : U, xs : HashSet (El a)) : Answer, and rewrite EachAltSet):
     Stage-1's EXACT UNCHANGED `(prove ...)` certificates for CheckSet(Nat, #{Zero}) ~> Done and
     CheckSet(Nat, #{Zero, One}) ~> Done replay BIT-FOR-BIT UNCHANGED against Stage 3a, verifying
     empirically that adding AltSet with identical collection kind and result sort does not alter
     Stage-1 occurrences; Stage 3a also proves AltSet(Nat, #{Zero}) ~> Done (refused in Stage 1).
   - Stage 3b (Stage 3a + appended dependent inference ClosedTwo at the end of Inferences):
     Stage-1's EXACT UNCHANGED `(derive allClosedSet ...)` receipt replays BIT-FOR-BIT UNCHANGED
     via `(read-judgment ...)` against Stage 3b; Stage-1's `(prove ...)` certificate replays with
     the exact same inner `(witness (rewrite "EachSet" ...))` and `(inference ... 0 ...)` once the
     trailing synthetic `computed` slot shifts from 8 to 9 (matching the 1 appended `infer` rule);
     Stage 3b proves and replays the genuinely new AltSet(Nat, #{Two}) ~> Done (refused in Stage 1).
3. S7(iii) joined-import shifted-ordinal 3-stage transport matching Lean's `S7ThreeStage`:
   - Stage 0: `Universe` without `ZeroEq` (`EachBag`=0, `PeelBag`=1, `EachSet`=2).
   - Stage 1: `Extended() { (Extra() \\/ Universe()) }` prepending `Mark`/`Flag`/`Fresh`/`Pin`/
     `Cleared`, `markReady`, `MarkFresh`, `StampMark` (shifting imported `Universe` rules by +1).
   - Stage 2: `Extended()` with `ZeroEq` collapsing `ZeroAlias = Zero`.
   - Raw unshifted Stage-0 certificate is refused against Stage 1; mapped certificate (shifting
     sequent/infer/step/computed slots by +1) replays checked against BOTH Stage 1 and Stage 2;
     tampered `"EachSet" -> "PeelBag"` is refused; Stage 1 proves `Pin(Fresh) ~> Cleared` and
     still refuses both orders of `CheckSet(Nat, #{Zero, ZeroAlias})`; Stage 2 proves and replays
     both orders with a single `ClosedZero` citation.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run


def replay_cert(binary: Path, work: Path, label: str, program: str, goal: str, cert: str) -> str:
    replay = work / f"{label}.tcalc"
    replay.write_text(f"{program}\n{goal[:-1]} {cert})\n")
    out = run(binary, "--lang", "tcalc", replay).splitlines()
    assert out, (label, out)
    return out[0]


def confirm_stages(project, binary, work):
    """Check the three trees and transfer modal evidence to a fresh reader."""
    env = dict(os.environ, CETTA_ROOT=str(Path(__file__).resolve().parents[2]),
               CETTA_BIN=str(binary), STAGE_INPUT=str(work))
    dependencies = [
        "Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport",
        "Mettapedia.GSLT.Compilation.Correctness.FieldRefutation",
        "Mettapedia.Validation.GSLT.ModuleTree",
        "Mettapedia.Validation.GSLT.ModalDifferentialStages",
        "Mettapedia.Validation.GSLT.IndFiringDescentControls",
    ]
    with (work / "stage-build.log").open("w") as log:
        subprocess.run(["lake", "build", *dependencies], cwd=project, env=env, check=True,
                       stdout=log, stderr=subprocess.STDOUT)
    kernel = subprocess.run(["lake", "env", "lean", "scripts/CheckDependentStageKernel.lean"],
                            cwd=project, env=env, text=True, capture_output=True)
    report = kernel.stdout + kernel.stderr
    (work / "stage-kernel.log").write_text(report)
    for name in ("built", "verified", "single", "fresh", "pair", "bag", "mixed_refuted"):
        if (kernel.returncode or "sorryAx" in report or
                f"'CheckDependentStageKernel.{name}'" not in report):
            raise RuntimeError(f"stage kernel check failed for {name}\n{report[-1600:]}")
    print("Lean checked the three parsed stages, both maps and the mixed-bag refusal.", flush=True)
    subprocess.run(["lake", "env", "lean", "--run", "scripts/CheckModalReceipts.lean"],
                   cwd=project, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--lean-root", type=Path, help="check the parsed stages and modal receipts in Lean")
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    source = args.source.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"

    src_text = source.read_text()
    zero_eq_line = '      ZeroEq . |- "ZeroAlias"() = "Zero"();\n'
    assert zero_eq_line in src_text, "expected ZeroEq line in DependentCollections.module"
    stage1_text = src_text.replace(zero_eq_line, "", 1)

    # Stage 1: without ZeroEq
    stage1_src = work / "Stage1NoZeroEq.module"
    stage1_src.write_text(stage1_text)

    # Stage 2: with ZeroEq (original DependentCollections.module)
    stage2_src = source

    # Stage 3a: constructor + host rewrite growth beyond equations
    stage3a_text = (
        stage1_text
        .replace(
            "        One () : El Nat;\n",
            "        One () : El Nat;\n        Two () : El Nat;\n",
            1,
        )
        .replace(
            "        CheckSet (a : U, xs : HashSet (El a)) : Answer;\n",
            "        CheckSet (a : U, xs : HashSet (El a)) : Answer;\n"
            "        AltSet (a : U, xs : HashSet (El a)) : Answer;\n",
            1,
        )
        .replace(
            '      EachSet : if forAll(xs, x, closed(a, x)) then "CheckSet"(a, #{...xs}) ~> "Done"();\n',
            '      EachSet : if forAll(xs, x, closed(a, x)) then "CheckSet"(a, #{...xs}) ~> "Done"();\n'
            '      EachAltSet : if forAll(xs, x, closed(a, x)) then "AltSet"(a, #{...xs}) ~> "Done"();\n',
            1,
        )
    )
    assert "Two () : El Nat;" in stage3a_text
    assert "AltSet (a : U, xs : HashSet (El a)) : Answer;" in stage3a_text
    assert "EachAltSet :" in stage3a_text
    stage3a_src = work / "Stage3aCtorRewrite.module"
    stage3a_src.write_text(stage3a_text)

    # Stage 3b: Stage 3a + appended dependent inference ClosedTwo at the end of Inferences
    assumed_one_line = '        with closed(a, x) in { allClosed(a, {x}) } |- assumedAll(a, x);\n'
    assert assumed_one_line in stage3a_text
    stage3b_text = stage3a_text.replace(
        assumed_one_line,
        assumed_one_line + '      ClosedTwo . |- closed("Nat"(), "Two"());\n',
        1,
    )
    stage3b_src = work / "Stage3bCtorRewriteInfer.module"
    stage3b_src.write_text(stage3b_text)

    stage1_tcalc = work / "stage1.tcalc"
    stage2_tcalc = work / "stage2.tcalc"
    stage3a_tcalc = work / "stage3a.tcalc"
    stage3b_tcalc = work / "stage3b.tcalc"
    driver = work / "compile-stages.metta"
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        compile_theory(stage1_src, "Universe", stage1_tcalc),
        compile_theory(stage2_src, "Universe", stage2_tcalc),
        compile_theory(stage3a_src, "Universe", stage3a_tcalc),
        compile_theory(stage3b_src, "Universe", stage3b_tcalc),
        "",
    ]))
    lines = run(binary, driver).splitlines()
    assert lines[0] == "true", lines
    assert lines[1] == '(compiled "Universe" 11 0)', lines
    assert lines[2] == '(compiled "Universe" 11 0)', lines
    assert lines[3] == '(compiled "Universe" 12 0)', lines
    assert lines[4] == '(compiled "Universe" 13 0)', lines

    prog1 = stage1_tcalc.read_text()
    prog2 = stage2_tcalc.read_text()
    prog3a = stage3a_tcalc.read_text()
    prog3b = stage3b_tcalc.read_text()

    # S7(ii) + S7(iii-a): prove real Stage-1 facts, then replay the EXACT SAME Stage-1
    # certificates BIT-FOR-BIT UNCHANGED against Stage 1, Stage 2 (ZeroEq), and Stage 3a
    # (Two + AltSet + EachAltSet).
    stage1_goals = [
        ("s1-checkset-zero",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero"))) ~> ("Done"))'),
        ("s1-checkset-zero-one",
         '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero") ("One"))) ~> ("Done"))'),
    ]
    for label, goal in stage1_goals:
        task = work / f"{label}.tcalc"
        task.write_text(f"{prog1}\n{goal}\n")
        out = run(binary, "--lang", "tcalc", task).splitlines()
        assert len(out) == 2 and out[-1].startswith("(proof proved "), (label, out)
        cert = out[0]

        for stage_tag, prog in [("stage1", prog1), ("stage2", prog2), ("stage3a", prog3a)]:
            verdict = replay_cert(binary, work, f"{label}-replay-{stage_tag}", prog, goal, cert)
            assert verdict.startswith("(proof checked "), (label, stage_tag, verdict)

        # Stage 3b appends 1 declared `(infer ClosedTwo ...)` before the trailing synthetic
        # `computed` slot, so shifting only that trailing slot (8 -> 9) preserves the exact
        # inner rewrite witness and all judgment derivation nodes.
        assert "(context)) 8 (prove " in cert, (label, cert)
        cert_3b = cert.replace("(context)) 8 (prove ", "(context)) 9 (prove ", 1)
        v3b = replay_cert(binary, work, f"{label}-replay-stage3b", prog3b, goal, cert_3b)
        assert v3b.startswith("(proof checked "), (label, "stage3b", v3b)

        # Negative control: tampered fiber refused across all stages
        tampered = cert.replace('"Nat"', '"Bool"', 1)
        assert tampered != cert, (label, cert)
        for stage_tag, prog in [("stage1", prog1), ("stage2", prog2), ("stage3a", prog3a)]:
            verdict = replay_cert(binary, work, f"{label}-tampered-{stage_tag}", prog, goal, tampered)
            assert not verdict.startswith("(proof checked "), (label, stage_tag, verdict)

    # Pure dependent judgment derivation receipt from Stage 1 replays BIT-FOR-BIT UNCHANGED
    # across Stage 1, Stage 2, Stage 3a, AND Stage 3b (because ClosedTwo is appended after
    # the existing 0..7 inference indices).
    statuses, trace = query(
        binary, work, "s1-allclosedset-zero", prog1,
        '(derive allClosedSet ("Nat") ((HashSet ("El" ("Nat"))) ("Zero")))',
    )
    assert len(statuses) == 1 and statuses[0].endswith(" answered)"), (statuses, trace)
    [jd_receipt] = [line for line in trace if line.startswith("(derivation ")]
    for stage_tag, prog in [("stage1", prog1), ("stage2", prog2), ("stage3a", prog3a), ("stage3b", prog3b)]:
        _, replayed = query(binary, work, f"s1-jd-replay-{stage_tag}", prog, f"(read-judgment {jd_receipt})")
        assert replayed[-1].startswith("(judgment-proof checked "), (stage_tag, replayed)

    # S7 equational contrast: Stage 1 refuses both orders of #{Zero, ZeroAlias};
    # Stage 2 proves and replays both with 1 citation and refuses 2-citation tampering.
    for label, goal in [
        ("pair-ab", '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero") ("ZeroAlias"))) ~> ("Done"))'),
        ("pair-ba", '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("ZeroAlias") ("Zero"))) ~> ("Done"))'),
    ]:
        t1 = work / f"s1-{label}.tcalc"
        t1.write_text(f"{prog1}\n{goal}\n")
        out1 = run(binary, "--lang", "tcalc", t1).splitlines()
        assert len(out1) == 1 and out1[0].startswith("(proof refused "), (label, out1)

        t2 = work / f"s2-{label}.tcalc"
        t2.write_text(f"{prog2}\n{goal}\n")
        out2 = run(binary, "--lang", "tcalc", t2).splitlines()
        assert len(out2) == 2 and out2[-1].startswith("(proof proved "), (label, out2)
        assert '"ZeroEq"' in out2[0] and '(each-proof (judgment 1))' in out2[0], (label, out2[0])
        v2 = replay_cert(binary, work, f"s2-{label}-replay", prog2, goal, out2[0])
        assert v2.startswith("(proof checked "), (label, v2)

        bad_cert = out2[0].replace("(each-proof (judgment 1))", "(each-proof (judgment 1) (judgment 1))", 1)
        assert bad_cert != out2[0]
        v_bad = replay_cert(binary, work, f"s2-{label}-tampered", prog2, goal, bad_cert)
        assert not v_bad.startswith("(proof checked "), (label, v_bad)

    # S7(iii) genuine growth beyond equations:
    # - Stage 3a proves AltSet(Nat, #{Zero}) ~> Done (refused in Stage 1)
    # - Stage 3b proves AltSet(Nat, #{Two}) ~> Done (refused in both Stage 1 and Stage 3a)
    alt_zero_goal = '(prove "Answer" ("AltSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero"))) ~> ("Done"))'
    t3a_alt = work / "s3a-altset-zero.tcalc"
    t3a_alt.write_text(f"{prog3a}\n{alt_zero_goal}\n")
    out3a = run(binary, "--lang", "tcalc", t3a_alt).splitlines()
    assert len(out3a) == 2 and out3a[-1].startswith("(proof proved "), ("s3a-altset-zero", out3a)
    assert '"EachAltSet"' in out3a[0] and '(each-proof (judgment 1))' in out3a[0], out3a[0]
    v3a = replay_cert(binary, work, "s3a-altset-zero-replay", prog3a, alt_zero_goal, out3a[0])
    assert v3a.startswith("(proof checked "), v3a
    v1_refuse_zero = replay_cert(binary, work, "s1-altset-zero-refuse", prog1, alt_zero_goal, out3a[0])
    assert not v1_refuse_zero.startswith("(proof checked "), v1_refuse_zero

    alt_two_goal = '(prove "Answer" ("AltSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Two"))) ~> ("Done"))'
    t3b_alt = work / "s3b-altset-two.tcalc"
    t3b_alt.write_text(f"{prog3b}\n{alt_two_goal}\n")
    out3b = run(binary, "--lang", "tcalc", t3b_alt).splitlines()
    assert len(out3b) == 2 and out3b[-1].startswith("(proof proved "), ("s3b-altset-two", out3b)
    assert '"EachAltSet"' in out3b[0] and '(each-proof (judgment 1))' in out3b[0], out3b[0]
    v3b_alt = replay_cert(binary, work, "s3b-altset-two-replay", prog3b, alt_two_goal, out3b[0])
    assert v3b_alt.startswith("(proof checked "), v3b_alt
    v3a_refuse_two = replay_cert(binary, work, "s3a-altset-two-refuse", prog3a, alt_two_goal, out3b[0])
    assert not v3a_refuse_two.startswith("(proof checked "), v3a_refuse_two

    # 3. Joined-import shifted-ordinal 3-stage transport (matching Lean S7ThreeStage):
    # Stage 0: Universe without ZeroEq; Stage 1: Extra \/ Universe; Stage 2: Extra \/ Universe + ZeroEq.
    extra_block = (
        '  Theory Extra() {\n'
        '    Types { Mark; Flag; }\n'
        '    Terms {\n'
        '      Fresh . |- "fresh" : Mark;\n'
        '      Pin . m:Mark |- "pin" m : Flag;\n'
        '      Cleared . |- "cleared" : Flag;\n'
        '    }\n'
        '    Judgments {\n'
        '      markReady[m : Mark];\n'
        '    }\n'
        '    Inferences {\n'
        '      MarkFresh . |- markReady("Fresh"());\n'
        '    }\n'
        '    Rewrites {\n'
        '      StampMark : if markReady(m) then "Pin"(m) ~> "Cleared"();\n'
        '    }\n'
        '  }\n'
        '  Theory Extended() { (Extra() \\/ Universe()) }\n'
        '  theory Extended()\n'
        '}'
    )
    assert "  theory Universe()\n}" in stage1_text
    assert "  theory Universe()\n}" in src_text
    join1_src = work / "JoinStage1.module"
    join2_src = work / "JoinStage2.module"
    join1_src.write_text(stage1_text.replace("  theory Universe()\n}", extra_block, 1))
    join2_src.write_text(src_text.replace("  theory Universe()\n}", extra_block, 1))

    join1_tcalc = work / "join_stage1.tcalc"
    join2_tcalc = work / "join_stage2.tcalc"
    join_driver = work / "compile-join-stages.metta"
    join_driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        compile_theory(join1_src, "Extended", join1_tcalc),
        compile_theory(join2_src, "Extended", join2_tcalc),
        "",
    ]))
    jlines = run(binary, join_driver).splitlines()
    assert jlines[0] == "true", jlines
    assert jlines[1] == '(compiled "Extended" 13 0)', jlines
    assert jlines[2] == '(compiled "Extended" 13 0)', jlines
    prog_j1 = join1_tcalc.read_text()
    prog_j2 = join2_tcalc.read_text()

    # Stage 0 certificate for CheckSet(Nat, #{Zero}) ~> Done
    j0_goal = '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero"))) ~> ("Done"))'
    j0_task = work / "join-s0-checkset-zero.tcalc"
    j0_task.write_text(f"{prog1}\n{j0_goal}\n")
    j0_out = run(binary, "--lang", "tcalc", j0_task).splitlines()
    assert len(j0_out) == 2 and j0_out[-1].startswith("(proof proved "), j0_out
    cert0 = j0_out[0]

    # Raw unshifted Stage-0 certificate must be refused against shifted Stage 1
    bad_raw = work / "join-s0-raw-on-s1.tcalc"
    bad_raw.write_text(f"{prog_j1}\n{j0_goal[:-1]} {cert0})\n")
    import subprocess
    raw_proc = subprocess.run([str(binary), "--lang", "tcalc", str(bad_raw)],
                              capture_output=True, text=True)
    assert raw_proc.returncode != 0 or not raw_proc.stdout.startswith("(proof checked "), (
        raw_proc.returncode, raw_proc.stdout, raw_proc.stderr
    )

    # Shift Stage-0 indices (+1 past Extra's markReady / MarkFresh / StampMark):
    # - judgment `closed` sequent: 0 -> 1
    # - inference `ClosedZero`: 0 -> 1
    # - synthetic `step` sequent: 4 -> 5
    # - synthetic `computed` slot: 8 -> 9
    cert0_shifted = (
        cert0
        .replace("(sequent 0 ", "(sequent 1 ")
        .replace("(context)) 0 (fresh ", "(context)) 1 (fresh ")
        .replace("(sequent 4 ", "(sequent 5 ")
        .replace("(context)) 8 (prove ", "(context)) 9 (prove ")
    )
    assert cert0_shifted != cert0
    for tag, prog in [("join-stage1", prog_j1), ("join-stage2", prog_j2)]:
        verdict = replay_cert(binary, work, f"join-s0-mapped-on-{tag}", prog, j0_goal, cert0_shifted)
        assert verdict.startswith("(proof checked "), (tag, verdict)

    # Misnamed rewrite tampering ("EachSet" -> "PeelBag") must be refused
    tampered_rw = cert0_shifted.replace('"EachSet"', '"PeelBag"', 1)
    assert tampered_rw != cert0_shifted
    v_bad_rw = replay_cert(binary, work, "join-s0-tampered-rw", prog_j1, j0_goal, tampered_rw)
    assert not v_bad_rw.startswith("(proof checked "), v_bad_rw

    # Stage 1 proves genuinely new StampMark: Pin(Fresh) ~> Cleared
    stamp_goal = '(prove "Flag" ("Pin" ("Fresh")) ~> ("Cleared"))'
    stamp_task = work / "join-s1-stampmark.tcalc"
    stamp_task.write_text(f"{prog_j1}\n{stamp_goal}\n")
    stamp_out = run(binary, "--lang", "tcalc", stamp_task).splitlines()
    assert len(stamp_out) == 2 and stamp_out[-1].startswith("(proof proved "), stamp_out
    assert '"StampMark"' in stamp_out[0], stamp_out[0]
    for tag, prog in [("join-stage1", prog_j1), ("join-stage2", prog_j2)]:
        v_st = replay_cert(binary, work, f"join-stamp-replay-{tag}", prog, stamp_goal, stamp_out[0])
        assert v_st.startswith("(proof checked "), (tag, v_st)

    # Stage 1 still refuses both orders of CheckSet(Nat, #{Zero, ZeroAlias});
    # Stage 2 proves and replays both with 1 citation (shifted judgment index 1 -> 2 or 1).
    for label, goal in [
        ("join-pair-ab", '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero") ("ZeroAlias"))) ~> ("Done"))'),
        ("join-pair-ba", '(prove "Answer" ("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("ZeroAlias") ("Zero"))) ~> ("Done"))'),
    ]:
        tj1 = work / f"j1-{label}.tcalc"
        tj1.write_text(f"{prog_j1}\n{goal}\n")
        oj1 = run(binary, "--lang", "tcalc", tj1).splitlines()
        assert len(oj1) == 1 and oj1[0].startswith("(proof refused "), (label, oj1)

        tj2 = work / f"j2-{label}.tcalc"
        tj2.write_text(f"{prog_j2}\n{goal}\n")
        oj2 = run(binary, "--lang", "tcalc", tj2).splitlines()
        assert len(oj2) == 2 and oj2[-1].startswith("(proof proved "), (label, oj2)
        assert '"ZeroEq"' in oj2[0] and '(each-proof (judgment 1))' in oj2[0], (label, oj2[0])
        vj2 = replay_cert(binary, work, f"j2-{label}-replay", prog_j2, goal, oj2[0])
        assert vj2.startswith("(proof checked "), (label, vj2)

    print("Replayed all three stages, including the shifted rule and the new equation.")
    if args.lean_root:
        confirm_stages(args.lean_root.resolve(strict=True), binary, work)


if __name__ == "__main__":
    main()
