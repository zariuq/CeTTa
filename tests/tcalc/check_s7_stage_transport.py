#!/usr/bin/env python3
"""Exercise typed proof transport across dependent collection modules.

The grammar can gain a new operation before gaining a rule for it.
An additional inference can move the synthetic computation position.
Joining an earlier theory can move both judgment and rule positions.
The mapping and modal APIs transport the supplied derivations and the
receiver replays them. A later equation identifies two set members.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run
from guest_derivations import display, forms


def replay_cert(binary: Path, work: Path, label: str, program: str, goal: str, cert: str) -> str:
    replay = work / f"{label}.tcalc"
    replay.write_text(f"{program}\n{goal[:-1]} {cert})\n")
    out = run(binary, "--lang", "tcalc", replay).splitlines()
    assert out, (label, out)
    return out[0]


def mapped_step(binary, work, name, source, target, theory, goal, certificate):
    """Move a typed receipt through the declaration map, retaining its original parents."""
    driver = work / f"{name}-map.metta"
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_ind.metta"
    left = f"({json.dumps(str(source))} {json.dumps(theory)})"
    right = f"({json.dumps(str(target))} {json.dumps(theory)})"
    claim = goal[:-1] + " " + certificate + ")"
    driver.write_text(f'''!(import! &self {json.dumps(str(library))})
!(let $map (gslt:check-transform-map-in paths {left} {right} LNil
             (interpret (sorts) (operators) (judgments)) "budget=24000")
   (case (gslt:transport-theory-path $map {claim} "budget=24000")
     (((Transported $path) (gslt:one-step-image $path))
      ($bad $bad))))
''')
    [loaded, reply] = run(binary, driver).splitlines()
    [(status, step)] = forms(reply)
    assert loaded == "true" and status == "Ok", reply
    assert step[0] == "prove" and step[3] == "~>" and step[5][0] == "derivation", step
    assert step[1] == forms(goal)[0][1] and step[4] == forms(goal)[0][4], step
    return display(step[-1])


def joined_steps(binary, work, stages, goal, certificate):
    """Transport a modal proof through both inclusions and compare the indexed occurrences."""
    library = Path(__file__).resolve().parents[2] / "lib"
    names = [f'(stage {json.dumps(str(path))} "{theory}")'
             for path, theory in zip(stages, ("Universe", "Extended", "Extended"))]
    [(op, sort, term, direction, result)] = forms(goal)
    assert op == "prove" and direction == "~>"
    points = [f"(at {stage} {sort} {display(term)})" for stage in names]
    original = goal[:-1] + " " + certificate + ")"

    def question(point):
        return f"(question declared {point} presentation (MDia MTop))"

    proof = f"(modal yes {question(points[0])} (witness {original} top))"
    rows = [original]
    images = []
    for k in (1, 2):
        script = work / f"joined-modal-{k}.metta"
        script.write_text(f'''!(import! &self {json.dumps(str(library / "tcalc_gslt_modal_maps.metta"))})
!(gslt:transport-transform-modal
  (via (to {names[k]} (interpret (sorts) (operators) (judgments))))
  declared {points[k-1]} (dia top) {proof} LNil 24000)
''')
        [loaded, proof] = run(binary, script).splitlines()
        [(tag, sign, header, evidence)] = forms(proof)
        assert (loaded, tag, sign, display(header)) == ("true", "modal", "yes", question(points[k])), proof
        witness, step, child = evidence
        assert (witness, child, step[:-1]) == ("witness", "top", forms(goal)[0]), proof
        rows.append(display(step))
        images.append(display(step[-1]))

    # Compare independently transported edges along the direct and composite legs.
    diagram = work / "joined-events.metta"
    tables = " ".join(f"(at {stage} {row})" for stage, row in zip(names, rows))
    diagram.write_text(f'''!(import! &self {json.dumps(str(library / "tcalc_gslt_event_maps.metta"))})
(= (join:identity) (interpret (sorts) (operators) (judgments)))
!(gslt:check-transform-event-cone
  (diagram (stages {" ".join(names)})
    (arrows (arrow {names[0]} (to {names[1]} (join:identity)))
            (arrow {names[1]} (to {names[2]} (join:identity))))
    (cone {names[2]} (routes (word 0 1) (word 1) (word))))
  (tables {tables}) (actions (at 0 0) (at 1 0)) LNil 24000)
''')
    [loaded, event] = run(binary, diagram).splitlines()
    legs = " ".join(f"(at {stage} 0)" for stage in names)
    assert loaded == "true" and event == f"(Ok (event-cone finite {names[-1]} (legs {legs})))", event
    return images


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
    signature_src = work / "Stage3Signature.module"
    without_rule = "".join(line for line in stage3a_text.splitlines(keepends=True)
                           if not line.strip().startswith("EachAltSet :"))
    assert "AltSet (" in without_rule and "EachAltSet :" not in without_rule
    signature_src.write_text(without_rule)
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
        compile_theory(signature_src, "Universe", work / "signature.tcalc"),
        "",
    ]))
    lines = run(binary, driver).splitlines()
    assert lines[0] == "true", lines
    assert lines[1] == '(compiled "Universe" 11 0)', lines
    assert lines[2] == '(compiled "Universe" 11 0)', lines
    assert lines[3] == '(compiled "Universe" 12 0)', lines
    assert lines[4] == '(compiled "Universe" 13 0)', lines

    assert lines[5] == '(compiled "Universe" 11 0)', lines
    signature = (work / "signature.tcalc").read_text()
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
        cert_3b = mapped_step(binary, work, label, stage1_src, stage3b_src, "Universe", goal, cert)
        [prior], [mapped] = forms(cert), forms(cert_3b)
        assert mapped[:-1] == prior[:-1], (label, mapped)
        # The reader orders a set canonically. The parent citations,
        # rewrite witness and each member's proof stay in the same order.
        assert mapped[-1][2] == "9" and mapped[-1][1][1] == prior[-1][1][1], mapped
        assert mapped[-1][3][-1] == prior[-1][3][-1] and mapped[-1][4:] == prior[-1][4:], mapped
        v3b = replay_cert(binary, work, f"{label}-replay-stage3b", prog3b, goal, cert_3b)
        assert v3b.startswith("(proof checked "), (label, "stage3b", v3b)

        # Negative control: tampered fiber refused across all stages
        tampered = cert.replace('"Nat"', '"Bool"', 1)
        assert tampered != cert, (label, cert)
        for stage_tag, prog in [("stage1", prog1), ("stage2", prog2), ("stage3a", prog3a)]:
            verdict = replay_cert(binary, work, f"{label}-tampered-{stage_tag}", prog, goal, tampered)
            assert verdict.startswith("(proof invalid-witness "), (label, stage_tag, verdict)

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
        assert v_bad.startswith("(proof invalid-witness "), (label, v_bad)

    # S7(iii) genuine growth beyond equations:
    # - Stage 3a proves AltSet(Nat, #{Zero}) ~> Done (unresolved before declaration, refused before the rule)
    # - Stage 3b proves AltSet(Nat, #{Two}) ~> Done (absent before declaration, rejected before the inference)
    alt_zero_goal = '(prove "Answer" ("AltSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero"))) ~> ("Done"))'
    t3a_alt = work / "s3a-altset-zero.tcalc"
    t3a_alt.write_text(f"{prog3a}\n{alt_zero_goal}\n")
    out3a = run(binary, "--lang", "tcalc", t3a_alt).splitlines()
    assert len(out3a) == 2 and out3a[-1].startswith("(proof proved "), ("s3a-altset-zero", out3a)
    assert '"EachAltSet"' in out3a[0] and '(each-proof (judgment 1))' in out3a[0], out3a[0]
    v3a = replay_cert(binary, work, "s3a-altset-zero-replay", prog3a, alt_zero_goal, out3a[0])
    assert v3a.startswith("(proof checked "), v3a
    # A missing operation leaves the original program unable to interpret the goal.
    # With the operation declared and just the rule missing, the search is decisive.
    unknown = replay_cert(binary, work, "s1-altset-zero-unknown", prog1, alt_zero_goal, out3a[0])
    assert unknown.startswith("(proof undecided "), unknown
    trial = work / "declared-altset-zero.tcalc"
    trial.write_text(f"{signature}\n{alt_zero_goal}\n")
    [absent] = run(binary, "--lang", "tcalc", trial).splitlines()
    assert absent.startswith("(proof refused "), absent
    bad = replay_cert(binary, work, "declared-altset-invalid", signature, alt_zero_goal, out3a[0])
    assert bad.startswith("(proof invalid-witness "), bad

    alt_two_goal = '(prove "Answer" ("AltSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Two"))) ~> ("Done"))'
    t3b_alt = work / "s3b-altset-two.tcalc"
    t3b_alt.write_text(f"{prog3b}\n{alt_two_goal}\n")
    out3b = run(binary, "--lang", "tcalc", t3b_alt).splitlines()
    assert len(out3b) == 2 and out3b[-1].startswith("(proof proved "), ("s3b-altset-two", out3b)
    assert '"EachAltSet"' in out3b[0] and '(each-proof (judgment 1))' in out3b[0], out3b[0]
    v3b_alt = replay_cert(binary, work, "s3b-altset-two-replay", prog3b, alt_two_goal, out3b[0])
    assert v3b_alt.startswith("(proof checked "), v3b_alt
    v3a_refuse_two = replay_cert(binary, work, "s3a-altset-two-refuse", prog3a, alt_two_goal, out3b[0])
    assert v3a_refuse_two.startswith("(proof invalid-witness "), v3a_refuse_two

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
    raw_proc = subprocess.run([str(binary), "--lang", "tcalc", str(bad_raw)],
                              capture_output=True, text=True)
    assert raw_proc.returncode == 2 and "invalid derivation node" in raw_proc.stderr, (
        raw_proc.returncode, raw_proc.stdout, raw_proc.stderr
    )

    # The earlier proof retains its citations while both its inference and
    # its computed step move by one declaration at the joined stage.
    cert0_shifted, final_cert = joined_steps(
        binary, work, (stage1_src, join1_src, join2_src), j0_goal, cert0)
    assert final_cert == cert0_shifted != cert0
    [(_, first, last)] = forms(cert0_shifted)
    assert (first[1][1], first[2], last[1][1], last[2]) == ("1", "1", "5", "9")
    for tag, prog, image in [("join-stage1", prog_j1, cert0_shifted), ("join-stage2", prog_j2, final_cert)]:
        verdict = replay_cert(binary, work, f"join-s0-mapped-on-{tag}", prog, j0_goal, image)
        assert verdict.startswith("(proof checked "), (tag, verdict)

    # Misnamed rewrite tampering ("EachSet" -> "PeelBag") must be refused
    tampered_rw = cert0_shifted.replace('"EachSet"', '"PeelBag"', 1)
    assert tampered_rw != cert0_shifted
    v_bad_rw = replay_cert(binary, work, "join-s0-tampered-rw", prog_j1, j0_goal, tampered_rw)
    assert v_bad_rw.startswith("(proof invalid-witness "), v_bad_rw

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
