#!/usr/bin/env python3
"""Check monotonicity and behavior-map certification on growing GSLTs."""

import argparse
import json
from pathlib import Path
import subprocess

from check_contextual_gslt import run


MODULE_TEXT = """Module GrowthBoundary {
  Theory Stage0() {
    Types { Term; }
    Terms {
      A . |- "a" : Term;
      B . |- "b" : Term;
      W . |- "w" : Term;
      Z . |- "z" : Term;
    }
    Rewrites {
      StepA . |- "A"() ~> "Z"();
      StepB . |- "B"() ~> "Z"();
      StepW . |- "W"() ~> "Z"();
    }
  }
  Theory Split(base:Stage0) {
    base
    Rewrites {
      Break . |- "A"() ~> "W"();
    }
  }
  Theory Quiet(base:Stage0) {
    base
    Terms {
      Idle . |- "idle" : Term;
    }
  }
  theory Stage0()
}
"""


# A new name on a left side or in a required premise result can
# establish that a new rule is unreachable from an old point.
COVERS = (
    ('Base', 'SharedWithAlsoRule', None),
    ('Base', 'MultiNewRules', None),
    ('Base', 'SharedRuleUnboundOneHop', None),
    ('BaseRigid', 'RigidNewCtorRule', None),
    ('BaseRigid', 'RigidNestedNewInOld', None),
    ('BaseRigid', 'RigidPremStepNew', None),
    ('BaseRigid', 'RigidPremPathNew', None),
    ('BaseRigid', 'RigidChainPremNew', None),
    ('BaseRigid', 'RigidNewSortVarRule', None),
    ('BaseRigid', 'RigidNewSortCtorRule', None),
    ('BaseLam', 'LamNewUnderBinder', None),
    ('BaseLam', 'LamNewCtorWithBinder', None),
    ('BaseNullary', 'NullaryPlusBagAndRule', None),
    ('BaseRigid', 'RigidShorthandPremNew', None),
    ('BaseRigid', 'BadRhsOnly', 'an added rewrite rule does not require an added name on its left side or a premise result'),
    ('Base', 'Loose', 'an added rewrite rule does not require an added name on its left side or a premise result'),
    ('Base', 'SharedBagRule', 'an added rewrite rule does not require an added name on its left side or a premise result'),
    ('BaseRigid', 'BadOldCong', 'an added rewrite rule does not require an added name on its left side or a premise result'),
    ('BaseRigid', 'BadPremUnboundStart', 'an added rewrite rule premise start is not determined by old names and matched variables'),
    ('BaseRigid', 'BadPremNewStart', 'an added rewrite rule premise start is not determined by old names and matched variables'),
    ('BaseRigid', 'BadPremNewStartAndEnd', 'an added rewrite rule premise start is not determined by old names and matched variables'),
    ('BaseLam', 'SneakyBeta', 'an added rewrite rule does not require an added name on its left side or a premise result'),
    ('BaseRigid', 'BadOneOfTwo', 'an added rewrite rule does not require an added name on its left side or a premise result'),
    ('BaseRigid', 'RigidPlusUnitAlg', 'an added constructor must not declare a collection law or scheme'),
    ('BaseRigid', 'RigidPlusUnitAlgAndRule', 'an added constructor must not declare a collection law or scheme'),
    ('Base', 'SharedEq', 'conservative growth cannot add an equation'),
    ('BaseEq', 'BaseEqPlusNewRule', 'conservative growth with added rules requires an equation-free theory'),
    ('Loose', 'LooseIdle', 'a source rewrite rule has an unbound variable'),
    ('BaseRigid', 'SneakyBarePremise', 'an added rewrite rule premise start is not determined by old names and matched variables'),
    ('BaseRigid', 'SneakyEmptyCollPremise', 'an added rewrite rule premise start is not determined by old names and matched variables'),
    # A passive guard on either side cannot make x step to the new head.
    ('BaseFresh', 'BadPremFreshBeforeNew', None),
    ('BaseFresh', 'BadPremFreshAfterNew', None),
    ('BaseRigid', 'RenameTarget', 'a conservative cover requires an inclusion arrow that keeps every name'),
    ('BaseNullary', 'BadNullaryPlusAlg', 'an added constructor must not declare a collection law or scheme'),
)


def check_modal_successors(binary, work):
    """Check declared and compatible coverage, including a cut in enumeration."""
    here = Path(__file__).resolve().parent
    library = json.dumps(str(here.parents[1] / "lib/tcalc_gslt_family.metta"))
    module = json.dumps(str(here / "SuccessorCoverage.module"))
    script = work / "modal-successors.metta"
    lines = [f'!(import! &self {library})', f'(= (mod) {module})',
             '''!(let* (((Ok (StageProgram $_origin $_source $actions))
                          (gslt:compile-probe-stage (stage (mod) "SharedWithAlsoRule") LNil))
                        ($point (point "T" ("Bag" ((Free "T") "p")))))
                   ((bs:moves $actions "budget=60000" $point)
                    (bs:moves (AllPlaces $actions) "budget=60000" $point)
                    (bs:moves $actions "budget=1" $point)
                    (bs:moves (AllPlaces $actions) "budget=1" $point)))''']
    for query in ("bag", "bag_comp"):
        lines.append(f'!(gslt:run-family (mod) "DropAlsoFam" "{query}" LNil (rounds 0 1 30000))')
    script.write_text("\n".join(lines) + "\n")
    for lang in ("petta", "he"):
        call = subprocess.run([binary, "--lang", lang, script], text=True, capture_output=True)
        assert call.returncode == 0 and not call.stderr, (lang, call.returncode, call.stderr[-400:])
        answers = call.stdout.splitlines()
        assert len(answers) == 4, (lang, answers)
        moves, *rows = [s[1:-1] if lang == "he" else s for s in answers[1:]]
        complete = '(Ok (LCons (point "T" ("Bag")) LNil))'
        assert moves == f"({complete} {complete} pending pending)", (lang, moves)
        for reading, result in zip(("declared", "compatible"), rows, strict=True):
            assert result.startswith(f"(Ok (modal yes (question {reading} "), (lang, result)
            assert "SharedWithAlsoRule" in result and "(coverage " in result, result
        print(f"{lang} verified both modal questions and two incomplete successor reads.")


def check_successors(binary, work):
    here = Path(__file__).resolve().parent
    library = json.dumps(str(here.parents[1] / "lib/tcalc_gslt_family.metta"))
    module = json.dumps(str(here / "SuccessorCoverage.module"))
    script = work / "successors.metta"
    lines = [f'!(import! &self {library})', f'(= (mod) {module})',
             """(= (cover $a $b $operators $providers)
   (let* (($start (stage (mod) $a $providers))
          ($end (stage (mod) $b $providers))
          ($hop (to $end (interpret (sorts) $operators (judgments))))
          ($work (gslt:stage-allowance 30000 presentation)))
     (bs:validate-cover-hop $start $hop LNil $work)))"""]
    for a, b, _ in COVERS:
        image = r'(operators ("B" "\"A\"()"))' if b == "RenameTarget" else "(operators)"
        lines.append(f'!(cover "{a}" "{b}" {image} (relations))')
    lines.append('!(cover "BaseRigid" "RigidNewCtorRule" (operators) '
                 '(relations (relation-table "Enabled" (sorts "T") (tuple ("A")))))')
    # A guard alone cannot exclude a new step on an old subject.
    lines.append('!(bs:follow-added "OnlyFresh" LNil LNil LNil LNil LNil LNil '
                 '(LCons (fresh "a" (fvar "x")) LNil))')
    script.write_text("\n".join(lines) + "\n")
    for lang in ("petta", "he"):
        answers = run(binary, "--lang", lang, script).splitlines()
        assert len(answers) == len(COVERS) + 3, (lang, answers)
        rows = [s[1:-1] if lang == "he" else s for s in answers[1:]]
        for (a, b, why), result in zip(COVERS, rows[:-2], strict=True):
            if why:
                assert result.startswith(f'(gslt:invalid "{why}" '), (lang, a, b, result)
            else:
                assert result.startswith(f'(Ok (stage {module} "{b}"'), (lang, a, b, result)
        assert rows[-2].startswith(f'(Ok (stage {module} "RigidNewCtorRule" '), rows[-2]
        assert rows[-1].startswith('(gslt:invalid "an added rewrite rule does not require an added name'), rows[-1]
        proved = 1 + sum(reason is None for _, _, reason in COVERS)
        print(f"{lang} verified {proved} conservative extensions and {len(COVERS)+2-proved} counterexamples.")
    check_modal_successors(binary, work)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--ind-lib", type=Path, default=None,
                        help="override path to tcalc_gslt_ind.metta")
    options = parser.parse_args()
    cetta = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    ind_lib = options.ind_lib.resolve(strict=True) if options.ind_lib else (here.parents[1] / "lib/tcalc_gslt_ind.metta").resolve(strict=True)

    module = work / "GrowthBoundary.module"
    module.write_text(MODULE_TEXT)

    script = work / "growth_boundary.metta"
    script.write_text(f"""!(import! &self {json.dumps(str(ind_lib))})
(= (mod) {json.dumps(str(module))})
(= (s0) (stage (mod) "Stage0"))
(= (s1) (stage (mod) ("Split" "Stage0")))
(= (sq) (stage (mod) ("Quiet" "Stage0")))
(= (gb:edge 0) (some (arrow (s0) (grow "Split"))))
(= (frag $i)
   (if (== $i 0)
       (fragment (stages (s0)) gb:edge (indices) (cone (s0) (routes (word))))
       (fragment (stages (s0)) gb:edge (indices) (cone (s1) (routes (word 0))))))
(= (offer $i) (some (frag $i)))
(= (adv $n $s) (if (== $n 0) (grow "Split") stay))
(= (adv-stay $n $s) stay)
(= (adv-quiet $n $s)
   (if (== $n 0)
       (to (sq) (on ("A" "B" "W" "Z") (interpret (sorts) (operators) (judgments))))
       stay))
(= (adv-split-on $n $s)
   (if (== $n 0)
       (to (s1) (on ("A" "B" "W" "Z") (interpret (sorts) (operators) (judgments))))
       stay))
(= (adv-split-img $n $s)
   (if (== $n 0)
       (to (s1) (images (((point "Term" ("A")) (point "Term" ("A")))
                         ((point "Term" ("B")) (point "Term" ("B")))
                         ((point "Term" ("W")) (point "Term" ("W")))
                         ((point "Term" ("Z")) (point "Term" ("Z"))))))
       stay))
(= (a0) (at (s0) "Term" ("A")))
(= (b0) (at (s0) "Term" ("B")))
(= (w0) (at (s0) "Term" ("W")))
(= (a_seq) (at 0 "Term" ("A")))
(= (b_seq) (at 0 "Term" ("B")))
(= (beh) (observe declared behavior (a0) (b0)))
(= (cov) (cover declared presentation (s0) (points (point "Term" ("A")) (point "Term" ("Z")))))
(= (reach-aw) (observe declared reach (a0) (w0)))
; The source legs are fixed, while search chooses the receiving cone.
; A supplier with arbitrary later choices cannot certify either property.
(= (source) (diagram (stages (s0)) (arrows)))
(= (split-target) (diagram (stages (s0) (s1)) (arrows (arrow (s0) (grow "Split")))))
(= (quiet-target) (diagram (stages (s0) (sq)) (arrows (arrow (s0) (grow "Quiet")))))
(= (fam-split) (refinements (supported (source) (legs (via)) (split-target))))
(= (fam-quiet) (refinements (supported (source) (legs (via (grow "Quiet"))) (quiet-target))))
(= (sup-sq $stage $rank) (if (== $rank 0) (some (via (grow "Quiet"))) none))
(= (opaque) (representatives (source) sup-sq (quiet-target)))

!(gslt:search-transform-family (opaque) (beh) LNil (rounds 0 3 1000))
!(gslt:search-transform-family (opaque) (cov) LNil (rounds 0 3 1000))
!(gslt:search-transform-family offer (beh) LNil (rounds 0 0 1000))
!(gslt:search-transform-family offer (cov) LNil (rounds 0 0 1000))
!(let $r (gslt:inspect-transform-image (frag 0) (beh) LNil 1000)
   (gslt:check-transform-family offer (beh) $r LNil 1000))
!(gslt:search-transform-family offer (reach-aw) LNil (rounds 2 2 1000))
!(gslt:compare-transform-stages (sequence adv (s0)) (a_seq) (b_seq) LNil (rounds 0 0 1000))
!(let $r (gslt:compare-transform-stages (sequence adv-stay (s0)) (a_seq) (b_seq) LNil (rounds 0 0 1000))
   (gslt:check-transform-behavior (sequence adv (s0)) (a_seq) (b_seq) $r LNil 1000))
!(gslt:compare-transform-stages (sequence adv-split-on (s0)) (a_seq) (b_seq) LNil (rounds 0 0 1000))
!(gslt:compare-transform-stages (sequence adv-split-img (s0)) (a_seq) (b_seq) LNil (rounds 0 0 1000))
!(gslt:compare-transform-stages (sequence adv-quiet (s0)) (a_seq) (b_seq) LNil (rounds 0 0 1000))
!(let $r (gslt:compare-transform-stages (sequence adv-quiet (s0)) (a_seq) (b_seq) LNil (rounds 0 0 1000))
   (gslt:check-transform-behavior (sequence adv-quiet (s0)) (a_seq) (b_seq) $r LNil 1000))
!(gslt:search-transform-family (fam-split) (beh) LNil (rounds 0 3 1000))
!(let $r (gslt:search-transform-family (fam-quiet) (beh) LNil (rounds 0 3 1000))
   (list $r
         (gslt:check-transform-family (fam-quiet) (beh) $r LNil 1000)
         (gslt:check-transform-family (fam-split) (beh) $r LNil 1000)))
!(gslt:search-transform-family (fam-split) (cov) LNil (rounds 0 3 1000))
!(let $r (gslt:search-transform-family (fam-quiet) (cov) LNil (rounds 0 3 1000))
   (list $r
         (gslt:check-transform-family (fam-quiet) (cov) $r LNil 1000)
         (gslt:check-transform-family (fam-split) (cov) $r LNil 1000)
         (ind:check-cover-arrows (LCons (arrow (s0) (grow "Split")) LNil) LNil 1000)))
!(let $r (gslt:inspect-transform-image (frag 0) (beh) LNil 1000)
   (list $r
         (gslt:search-transform-family (fixed (frag 0)) (beh) LNil (rounds 0 0 1000))
         (gslt:check-transform-family (fixed (frag 0)) (beh) $r LNil 1000)))
""")

    lines = run(cetta, script).splitlines()[1:]
    assert len(lines) == 17, (len(lines), lines)
    (
        opaque_behavior, opaque_cover,
        offer_beh,
        offer_cov,
        offer_check_forged,
        offer_reach,
        seq_adv,
        seq_adv_check_forged,
        seq_split_on,
        seq_split_img,
        seq_quiet,
        seq_quiet_check,
        fam_split,
        fam_quiet_bundle,
        fam_split_cov,
        fam_quiet_cov_bundle,
        local_bundle,
    ) = lines

    assert opaque_behavior == opaque_cover == "(not-yet 4)", (opaque_behavior, opaque_cover)
    assert offer_beh == "(not-yet 1)", offer_beh
    assert offer_cov == "(not-yet 1)", offer_cov
    assert offer_check_forged.startswith('(gslt:invalid "a non-monotone observation requires a fixed map or a certified preserving family"'), offer_check_forged
    assert offer_reach.startswith("(found ") and '(rewrite "Break" ' in offer_reach, offer_reach
    assert seq_adv.startswith('(gslt:invalid "expected a behavior map of points or constructors" (grow "Split"))'), seq_adv
    assert seq_adv_check_forged.startswith('(gslt:invalid "expected a behavior map of points or constructors" (grow "Split"))'), seq_adv_check_forged
    assert seq_split_on.startswith('(gslt:invalid "the map splits a behavior class"'), seq_split_on
    assert seq_split_img.startswith('(gslt:invalid "the map splits a behavior class"'), seq_split_img
    assert seq_quiet.startswith("(found ") and "(by-head " in seq_quiet, seq_quiet
    assert seq_quiet_check == "(Ok)", seq_quiet_check
    assert fam_split == "(not-yet 4)", fam_split
    assert "(found " in fam_quiet_bundle and "(Ok (observed declared behavior " in fam_quiet_bundle, fam_quiet_bundle
    assert '(gslt:invalid "the map splits a behavior class"' in fam_quiet_bundle, fam_quiet_bundle
    assert fam_split_cov == "(not-yet 4)", fam_split_cov
    assert "(found " in fam_quiet_cov_bundle and "(Ok (closed-region declared presentation " in fam_quiet_cov_bundle, fam_quiet_cov_bundle
    # The receipt is for the other diagram. Separately, even a correctly
    # named Split arrow cannot lift A's new successor W.
    assert '(gslt:invalid "the probe is absent from the supplied listing"' in fam_quiet_cov_bundle, fam_quiet_cov_bundle
    assert '(gslt:invalid "a target successor at this image has no source lift"' in fam_quiet_cov_bundle, fam_quiet_cov_bundle
    assert local_bundle.count("(found ") == 2 and "(Ok (observed declared behavior " in local_bundle, local_bundle
    check_successors(cetta, work)
    print("Growing GSLTs distinguish monotone reachability from non-monotone behavior and step-covering observations.")


if __name__ == "__main__":
    main()
