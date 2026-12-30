#!/usr/bin/env python3
"""Check a derived operation and the target derivations of its source rules."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import refuses_calls, run
from guest_derivations import forms


def check_shared_parameter(binary, work, fixtures, opening):
    # Trans mentions its middle point only in the two premises. Their
    # actual proof citations must constrain a single value at the receiver.
    source = json.dumps(str(fixtures / "judgment_search.module"))
    driver = work / "shared-parameter.metta"
    driver.write_text(f'''{opening}
(= (links $to)
   (gslt:check-inference-map ({source} "Links") ({source} $to) LNil
     (interpret (sorts) (operators) (judgments)) "budget=3200"))
(= (move-links $to)
   (let* (($map (links $to))
          ((TheoryMapWitnesses (MapSource $_ $source $_ $_ $_) $target $_ $_) $map)
          ($ask (derive path ("Start") ("Finish")))
          ((some $p) (gslt:image-proof-reading
                 (gslt:tuple-list (gslt:run-stage-goal $source $ask "budget=32000"))))
          ((Transported $q) (gslt:transport-theory-proof $map $p "budget=32000"))
          ((derivation $first $second $root) $q)
          ((inference $claim $site $fresh (parents $left $right) $reads $members) $root)
          ($premises (derivation $first $second))
          ($check (gslt:run-stage-goal $target
            (read-judgment $q (instances scopes)) "budget=32000")))
     (checked-links $q $check
        (gslt:instantiate-transform-image $map "Trans"
            (("Start") ("Right") ("Finish")) $premises ($left $right) "budget=32000")
        (gslt:instantiate-transform-image $map "Trans"
            (("Start") ("Right") ("Finish")) $premises ($right $left) "budget=32000")
        (gslt:instantiate-transform-image $map "Trans"
            (("Start") ("Left") ("Finish")) $premises ($left $right) "budget=32000"))))
!(move-links "Links")
!(move-links "ScopedLinks")
''')
    loaded, unchanged, extended = run(binary, driver).splitlines()
    assert loaded == "true"
    for row in (unchanged, extended):
        [(tag, proof, checked, good, swapped, wrong)] = forms(row)
        assert tag == "checked-links" and proof[0] == "derivation", row
        _, left, right = proof[-1][4]
        assert [proof[int(i)][2] for i in (left, right)] == ["1", "2"], row
        assert "(judgment-proof checked " in row and '("y" ("Right"))' in row, row
        assert good[0] == "Transported" and good[1][0] == "derivation", row
        assert swapped == wrong == ('gslt:invalid', '"the target does not replay the image instance"',
                                     (('judgment-proof', 'invalid'),)), row
    print("Both maps carried the shared middle point. A different middle point was refused.")


    # A proof of one observer can replay perfectly in the same program
    # while failing to establish the other observer's conclusion.
    driver = work / "observer-conclusions.metta"
    driver.write_text(opening + r'''
(= (ask-image $name)
   (gslt:eligible-image "(mode One (in))\n(mode Two (in))\n(infer First --- (One))\n(infer Second --- (Two))\n"
      none (Obligations LNil LNil LNil LNil) $name "budget=3200"
      (LCons (derivation (inference (sequent 0 arguments arguments (context))
                                   0 (fresh 0 0) (parents) (reads) (members))) LNil)))
!(ask-image One)
!(ask-image Two)
''')
    loaded, accepted, wrong = run(binary, driver).splitlines()
    assert loaded == "true" and accepted.startswith("(ChosenImage ") and wrong.startswith("(InvalidImage ")


def check_indexed_images(binary, work, here, opening):
    # Trim has a structural equation. Grow has several conversion clauses.
    # An identity map must retain the selected Blue/Red occurrence and
    # both parent positions even when its label is shared.
    driver = work / "indexed-images.metta"
    driver.write_text(f'''{opening}
(= (d:map $file $name)
   (gslt:check-inference-map ($file $name) ($file $name) LNil
     (interpret (sorts) (operators) (judgments)) "budget=32000"))
!(let* (($m (d:map "{here}/judgment_telescopes.module" "Data"))
        ((TheoryMapWitnesses (MapSource $_ $source $_ $_ $_) $target $_ $_) $m)
        ($goal (derive section ("Succ" ("Zero")) (x. ("Tag" x)) (out ("Tag" ("Succ" ("Zero"))))))
        ((some $receipt) (gslt:image-proof-reading
           (gslt:tuple-list (gslt:run-stage-goal $source $goal "budget=32000")))))
   (section-image (== (Transported $receipt) (gslt:transport-theory-proof $m $receipt "budget=32000"))))
!(let* (($m (d:map "{here}/indexed_carriers.module" "Syntax"))
        ((TheoryMapWitnesses (MapSource $_ $source $_ $_ $_) $target $_ $_) $m)
        ($x ((Vec "A") ("First") ("First") ("First")))
        ($y ((Vec "A") ("First")))
        ($p (gslt:run-stage-goal $source (prove (Vec "A") $x = $y) "budget=32000"))
        ($q (gslt:run-stage-goal $source (derive conv ("Blue" ("First")) ("Red" ("First") ("First")) (out ("Here"))) "budget=32000"))
        ($w (car-atom $p))
        ((some $receipt) (gslt:image-proof-reading (gslt:tuple-list $q))))
   (carrier-images
      (== (Transported (prove (Vec "A") $x = $y $w))
          (gslt:transport-theory-computation $m (prove (Vec "A") $x = $y $w) "budget=32000"))
      (== (Transported $receipt) (gslt:transport-theory-proof $m $receipt "budget=32000"))))
''')
    observed = run(binary, driver).splitlines()
    assert observed == ["true", "(section-image true)", "(carrier-images true true)"], observed
    print("The dependent function and both readings of the collection equation retained their proofs.")


def check_retained_scopes(binary, work, fixtures, opening, examples):
    """Reuse the actual open proof at a retained occurrence."""
    calls = [
        (fixtures / "judgment_assumptions.module", "Inherited",
         '(derive (twoNames) (suggest (lam (lam ^1))))', "twoNames", '(instance 7 ("w" @0))'),
        (examples / "DependentCollections.module", "WithAssumedEach",
         '(derive assumedEach ("Bool") ("Tt"))', "assumedEach", "(parents 1 1 1)"),
        (examples / "MemberRoutes.module", "Checks", "(derive good)", "good", '"Every"'),
    ]
    script = work / "retained-scopes.metta"
    lines = [opening, '''(= (carry $m $ask)
   (case $m
     (((TheoryMapWitnesses (MapSource $_ $source $_ $_ $_) $target $_ $_)
       (let* (((some $p) (gslt:image-proof-reading
                 (gslt:tuple-list (gslt:run-stage-goal $source $ask "budget=50000"))))
              ((Transported $q) (gslt:transport-theory-proof $m $p "budget=50000")))
         (image $q (gslt:run-stage-goal $target (read-judgment $q (instances scopes)) "budget=50000"))))
      ($bad $bad))))
(= (check $mode $file $theory)
   (gslt:check-transform-map-in (receipts $mode) ($file $theory) ($file $theory) LNil
     (interpret (sorts) (operators) (judgments)) "budget=32000"))
''']
    for path, name, query_text, _, _ in calls:
        lines.append(f'!(carry (check paths {json.dumps(str(path))} "{name}") {query_text})')
    # Extending the same source inserts a rule before Choose and renames
    # its sort. The witness for w must still refer to the outer name.
    origin = json.dumps(str(calls[0][0]))
    receiving = work / "extended-assumptions.tcalc"
    lines.append(f'''!(let* (($m (gslt:check-inference-map ({origin} "Inherited")
            ({origin} ("Extend" "Inherited")) LNil
            (interpret (sorts ("Point" "Position")) (operators) (judgments)) "budget=32000"))
        ((TheoryMapWitnesses $_ $target $_ $_) $m)
        ($written (fs:write {json.dumps(str(receiving))} $target)))
      (carry $m {calls[0][2]}))''')
    binder = json.dumps(str(examples / "BinderNotation.module"))
    lines.append(f'''!(case (check steps {binder} "Typed")
        (((TheoryMapWitnesses $_ $_ $_ $_) (admitted)) ($err $err)))''')
    script.write_text("\n".join(lines) + "\n")
    loaded, *answers, moved, last = run(binary, script).splitlines()
    assert loaded == "true" and last == "(admitted)", (loaded, last)
    for (_, name, _, head, marker), result in zip(calls, answers, strict=True):
        assert result.startswith("(image (derivation ") and marker in result, (name, result)
        assert f"(judgment-proof checked ({head} " in result, result
    assert "(openings @0 @1)" in answers[0], answers[0]
    assert '(hypothesis 0 0 (arguments ("Bool") ("Tt")))' in answers[1], answers[1]
    assert '(binding @1 "Position")' in moved and '(openings @0 @1)' in moved, moved
    proof, checked = moved.removeprefix("(image ").split(" ((judgment-proof checked ", 1)
    assert checked.startswith("(twoNames ") and '(instance 8 ("w" @0))' in proof, moved
    # The conclusion has no formals. Changing just its rule number
    # leaves a readable proof, so the verifier must detect the stale use.
    for label, original, changed in (
        ("captured", '(instance 8 ("w" @0))', '(instance 8 ("w" @1))'),
        ("stale", ') 12 (fresh 0 2)', ') 11 (fresh 0 2)'),
    ):
        assert proof.count(original) == 1, proof
        altered = proof.replace(original, changed)
        _, trace = query(binary, work, label, receiving.read_text(), f'(read-judgment {altered})')
        assert trace == ['(judgment-proof invalid)'], trace
    print("Retained scoped and computed premises carried their names and ordered citations.")


def check_fresh_images(binary, work, source, opening):
    # A name opened by the rule is distinct from its formals and from
    # every other opening. An independent proof at a fixed term is fine.
    cases = [
        ("Open", "Closed", "Open"),
        ("OpenMore", "ClosedMore", "Open"),
        ("OpenMore", "Reopened", "transport"),
        ("OpenMore", "Independent", "transport"),
        ("Bound", "Formal", "Need"),
        ("Two", "Coincident", "Two"),
        ("Two", "Swap", "admitted"),
        ("EqOpen", "EqClosed", "Law"),
        ("EqOpen", "EqWrap", "admitted"),
        ("EqTwo", "EqOne", "admitted"),
        ("EqFormal", "EqUnbound", "pending"),
        ("EqDuplicated", "EqDropped", "pending"),
    ]
    script = work / "fresh-images.metta"
    lines = [opening, f'''(= (scope:file) {json.dumps(str(source))})
(= (scope:read $name)
   (let (Compiled $_ $_ $program) (gslt:compile-inferences (scope:file) $name LNil)
     (gslt:image-proof-reading (gslt:tuple-list
       (gslt:run-stage-goal $program (derive every) "budget=32000")))))
(= (scope:probe $mode $a $b $carry)
   (let $m (gslt:check-transform-map-in (receipts $mode) ((scope:file) $a) ((scope:file) $b) LNil
        (interpret (sorts) (operators) (judgments)) "budget=32000")
     (case $m
       (((TheoryMapWitnesses (MapSource $_ $source $_ $_ $_) $target $_ $_)
         (if $carry
             (let* (((some $p) (gslt:image-proof-reading (gslt:tuple-list
                        (gslt:run-stage-goal $source (derive every) "budget=32000"))))
                    ((Transported $q) (gslt:transport-theory-proof $m $p "budget=32000")))
               (image $q (gslt:run-stage-goal $target (read-judgment $q) "budget=32000")))
             (admitted)))
        ($bad $bad)))))
!(scope:read "OpenMore")
!(scope:read "ClosedMore")''']
    for mode in ("steps", "paths"):
        for a, b, expected in cases:
            carry = "True" if expected == "transport" else "False"
            lines.append(f'!(scope:probe {mode} "{a}" "{b}" {carry})')
    script.write_text("\n".join(lines) + "\n")
    loaded, before, after, *answers = run(binary, script).splitlines()
    assert loaded == "true" and before.startswith("(some (derivation "), (loaded, before)
    assert after == "(status refused)", after
    for (a, b, expected), row in zip(cases * 2, answers, strict=True):
        if expected == "admitted":
            assert row == "(admitted)", (a, b, row)
        elif expected == "transport":
            assert row.startswith("(image (derivation ") and "(judgment-proof checked (every " in row, (b, row)
            assert ('(arguments ("B"))' if b == "Independent" else "(arguments @0)") in row, row
        elif expected == "pending":
            assert row.startswith("(TransportPending fresh-image "), (a, b, row)
        else:
            assert row == f'(gslt:invalid "the target cannot derive the image of the rule" "{expected}")', (a, b, row)
    print("Both map modes distinguish fresh openings, formals and arbitrary terms at twelve premise boundaries.")


def check_step_and_path_images(binary, work, examples, opening):
    # The step rule needs f on a diagonal. Transposing f changes its
    # binder order and leaves the premise intact. The other two images
    # are conversions with no proper rewrite at all.
    changes = [
        ("ReturnArguments", "Calls", "(Project ^u.^v.?f[v,u])", "(Project ^u.^v.?f[u,v])"),
        ("BinderClash", "Test", 'Step . |- "Abs"(^A.A) ~> A;', 'Step . |- "Abs"(^z."A"()) ~> "A"();'),
        ("GuardedContext", "Scope", "Shift . m:Truth |- (Fence ^u.(Fence ^v.m)) ~> (Fence ^z.m);",
         "Shift . m:Truth |- (Fence ^u.(Fence ^v.m)) ~> Yes;"),
    ]
    script = work / "step-and-path.metta"
    lines = [opening, r'''
(= (image:project $map $source $target $term)
   (let* (($ask (prove "T" $term ~> ("A")))
          (($w (proof proved $_)) (gslt:run-stage-goal $source $ask "budget=60000"))
          ((Transported $path)
             (gslt:transport-theory-path $map (prove "T" $term ~> ("A") $w) "budget=60000")))
      (moved $path (gslt:run-stage-goal $target (check-proof $path) "budget=60000"))))
(= (image:inspect $from $to $name $kind)
   (let $map (gslt:check-transform-map-in (receipts $kind) ($from $name) ($to $name) LNil
        (interpret (sorts) (operators) (judgments)) "budget=60000")
     (case $map
       (((TheoryMapWitnesses (MapSource $_ $source $_ $_ (ComputationImages $_ $_ $_ $_ (RewriteImages $mode $rows))) $target $_ $_)
         (if (== $name "Calls")
             (both $mode (image:project $map $source $target ("Project" (lam (lam ^0))))
                         (image:project $map $source $target ("Project" (lam (lam ^1)))))
             (images $mode $rows)))
        ($bad $bad)))))''']
    for stem, theory, old, new in changes:
        path = examples / (stem + ".module")
        updated = work / path.name
        text = path.read_text()
        assert text.count(old) == 1, (stem, old)
        updated.write_text(text.replace(old, new))
        for mode in ("steps", "paths"):
            lines.append(f'!(image:inspect {json.dumps(str(path))} {json.dumps(str(updated))} "{theory}" {mode})')
        if stem == "GuardedContext":
            # The Shift conversion itself needs no rewrite. Keep its
            # positive control separate from the full theory. Bundle in
            # the full source requires a single step at the same sort.
            direct = work / "OnlyShift.module"
            prefix, rest = text.split("Rewrites {", 1)
            assert old in rest
            direct.write_text(prefix + "Rewrites { " + old + " }\n  }\n  theory Scope()\n}\n")
            lines.append(f'!(image:inspect {json.dumps(str(direct))} {json.dumps(str(updated))} "{theory}" paths)')
    script.write_text("\n".join(lines) + "\n")
    loaded, step, path, bound, converted, shift, needs_step, reversed_law = run(binary, script).splitlines()
    assert loaded == "true" and step.startswith("(both steps ") and step == path, (step, path)
    assert step.count('(rewrite "Diagonal"') == 2 and step.count('(proof checked ') == 2, step
    assert bound == '(gslt:invalid "the target cannot derive one step for the rewrite" "Step")', bound
    assert shift == '(TransportPending rule-image "Shift")', shift
    assert needs_step == '(TransportPending rewrite-premises "Bundle")', needs_step
    for result, use in ((converted, 'forward "One"'), (reversed_law, 'reverse "Inward"')):
        assert result.startswith("(images paths ") and use in result and "(rewrite " not in result, result
    print("Both transposed projections replayed as paths. Two conversion-only images supplied no step.")


def check_renamed_formals(binary, work, fixtures, opening):
    """Renaming a telescope carries the keys of partial substitutions too."""
    source = fixtures / "judgment_assumptions.module"
    target = work / "Renamed.module"
    text = source.read_text()
    before = "Choose . w:Point | with given(w)"
    assert text.count(before) == 1
    # m is the caller's second opening. The assigned value is its first.
    target.write_text(text.replace(before, "Choose . m:Point | with given(m)"))
    small = """Module Rename {
  Theory Data() {
    Types { T; }
    Terms { A . |- "a" : T; B . |- "b" : T; }
    Judgments { ok(T); okEq(T); }
    Inferences { OkEq . x:T, y:T | [T] x == y, ok(y) |- okEq(x); }
  }
  theory Data()
}
"""
    files = [work / f"Rules{i}.module" for i in range(3)]
    swapped = small.replace("x:T, y:T", "y:T, x:T").replace("x == y, ok(y) |- okEq(x)", "y == x, ok(x) |- okEq(y)")
    for f, body in zip(files, (small, swapped, swapped.replace("y == x", "y == y")), strict=True):
        f.write_text(body)
    lines = [opening, '''(= (inspect $mode $a $b $theory)
   (gslt:check-transform-map-in (receipts $mode) ($a $theory) ($b $theory) LNil
     (interpret (sorts) (operators) (judgments)) "budget=60000"))
(= (direct $m)
   (case $m
     (((TheoryMapWitnesses $_ $_ $_ (LCons ("OkEq" (DeclaredInference $i $vars $_ $_ $_)) LNil))
       (directly $i $vars))
      ($_ (other)))))
(= (carry-opening $m)
   (let* (((TheoryMapWitnesses (MapSource $_ $source $_ $_ $_) $target $_ $_) $m)
          ((some $p) (gslt:image-proof-reading (gslt:tuple-list
            (gslt:run-stage-goal $source (derive (twoNames) (suggest (lam (lam ^1)))) "budget=50000"))))
          ((Transported $q) (gslt:transport-theory-proof $m $p "budget=50000")))
     (checked $q (gslt:run-stage-goal $target (read-judgment $q (instances scopes)) "budget=50000"))))''']
    for mode in ("steps", "paths"):
        for t in files[1:]:
            lines.append(f'!(direct (inspect {mode} {json.dumps(str(files[0]))} {json.dumps(str(t))} ""))')
        lines.append(f'!(carry-opening (inspect {mode} {json.dumps(str(source))} {json.dumps(str(target))} "Inherited"))')
    script = work / "rename.metta"
    script.write_text("\n".join(lines) + "\n")
    loaded, *answers = run(binary, script).splitlines()
    assert loaded == "true" and len(answers) == 6, answers
    for direct, altered, carried in (answers[:3], answers[3:]):
        assert direct == '(directly 0 (LCons "y" (LCons "x" LNil)))', direct
        assert altered == "(other)", altered
        assert '(instance 7 ("m" @0))' in carried and "(judgment-proof checked (twoNames " in carried, carried
        assert "(openings @0 @1)" in carried, carried


def check_map_syntax(binary, work, opening, source):
    # Every malformed entry gets one refusal, even if an unbound
    # variable could unify with a well-formed interpretation.
    malformed = ("$map", "()", "7", "(interpret (sorts))",
                 '(interpret (sorts) (operators ("A")) (judgments))',
                 '(interpret (sorts) (operators ("A" "B" "C")) (judgments))')
    # The rest of these three is a valid map of a theory to itself.
    entries = ('"A"', '("A")', '("A" "B" (ports) "C")')
    cases = [*(("Reusing", item) for item in malformed),
             *(("Steps", f"(interpret (sorts) (operators) (judgments {entry}))") for entry in entries)]
    commands = [
        f'!(collapse (gslt:check-transform-map-in (receipts {mode}) ({source} "{origin}") '
        f'({source} "Steps") LNil {item} "budget=3200"))'
        for mode in ("steps", "paths") for origin, item in cases
    ]
    script = work / "malformed-maps.metta"
    script.write_text("\n".join([opening, *commands, ""]))
    loaded, *answers = run(binary, script).splitlines()
    assert loaded == "true" and len(answers) == len(commands), answers
    for cmd, answer in zip(commands, answers, strict=True):
        assert answer.startswith("((gslt:invalid ") and answer.count("(gslt:invalid ") == 1, (cmd, answer)
    for name in ("check-transform-map", "check-transform-path-map", "check-transform-map-in steps"):
        refuses_calls(binary, work / f"{name.split()[0]}-call.metta", opening,
                      f'(gslt:{name} ({source} "Reusing") ({source} "Reusing") LNil (parse $record) "budget=3200")',
                      "(interpret (sorts) (operators) (judgments))", "(sorts)")


def check_limits(binary, work, open_module):
    """A replay that no budget can finish stays open: it needs a number with 2^70 digits."""
    program = '''(binary-digits ("Zero") "Even" "Odd" ("Off") ("On"))
(object-signature)
(telescope "Zero" (result "Digits"))
(telescope "Even" (Pi "Digits" (n. (result "Digits"))))
(telescope "Odd" (Pi "Digits" (n. (result "Digits"))))
(telescope "Off" (result "Digit"))
(telescope "On" (result "Digit"))
(mode power (in 0 1) (out 2) (sorts "Digits" "Digits" "Digits"))
(infer to-zero --- (power $a ("Zero") ("Odd" ("Zero"))))
(compute (power $a $b) (power $a $b))
'''
    one = '("Odd" ("Zero"))'
    two = f'("Even" {one})'
    exponent = one
    for _ in range(70):
        exponent = f'("Even" {exponent})'
    def proof(power, result):
        return f"(derivation (computed (sequent 0 (arguments {two} {power} {result}) (context))))"
    script = work / "replay-limits.metta"
    script.write_text("\n".join([open_module, *(
        f'!(gslt:check-receiving-proof {json.dumps(program)} {proof(power, result)} "")'
        for power, result in ((exponent, one), (one, two), (one, one))), ""]))
    loaded, limited, right, wrong = run(binary, script).splitlines()
    assert loaded == "true"
    assert limited == f"(TransportPending target {proof(exponent, one)})", limited
    assert right == f"(Transported {proof(one, two)})", right
    assert wrong.startswith('(gslt:invalid "the target does not replay the image instance" ((judgment-proof invalid'), wrong


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--gslt-source", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    fixtures = Path(__file__).parent.resolve()
    source = fixtures / "theory_maps.module"
    library = fixtures.parents[1] / "lib/tcalc_gslt_theory_maps.metta"
    source_path = json.dumps(str(source))
    open_module = f'!(import! &self {json.dumps(str(library))})'
    check_map_syntax(binary, work, open_module, source_path)
    check_renamed_formals(binary, work, fixtures, open_module)
    check_limits(binary, work, open_module)
    # OneName's impossible premise blocks every use. Its declaration
    # still has a direct image, just like the inhabited TwoNames.
    points = json.dumps(str(fixtures / "judgment_apartness.module"))
    identifies = work / "identify-points.metta"
    identifies.write_text(open_module + rf'''
(= (point-uses $mapping)
   (case $mapping
     (((TheoryMapWitnesses $_ $_ $_ $_)
       (uses (gslt:instantiate-transform-image $mapping "TwoNames" () (derivation) () "budget=6000")
             (gslt:instantiate-transform-image $mapping "OneName" () (derivation) () "budget=6000")))
      ($bad $bad))))
!(point-uses (gslt:check-inference-map ({points} "Points") ({points} "Points") LNil
   (interpret (sorts) (operators) (judgments)) ""))
!(point-uses (gslt:check-inference-map ({points} "Points") ({points} "Points") LNil
   (interpret (sorts ("Point" "Point") ("Other" "Other"))
    (operators ("Left" "\"Left\"()") ("Right" "\"Left\"()") ("Outside" "\"Outside\"()"))
    (judgments ("separate" "separate") ("scoped" "scoped") ("same" "same"))) ""))
''')
    loaded, identity, quotient = run(binary, identifies).splitlines()
    assert loaded == "true"
    for verdict in (identity, quotient):
        assert verdict.startswith("(uses (Transported (derivation ") and "(fresh 0 2)" in verdict, verdict
        assert verdict.endswith('(gslt:invalid "an image identifies terms required to be apart" "OneName"))'), verdict

    doubling = '''(interpret (sorts ("Even" "Nat"))
       (operators ("Zero" "\\"Nil\\"()") ("Twice" "\\"Step\\"(\\"Step\\"(x))"))
       (judgments ("even" "nat")))'''
    good = f'(gslt:check-inference-map ({source_path} "Reusing") ({source_path} "Steps") LNil (doubling) "")'
    refused = good.replace('"Steps"', '"EmptyStep"')
    binder_map = '''(interpret (sorts ("Even" "Nat") ("Body" "Scope"))
       (operators ("Zero" "\\"Nil\\"()") ("Twice" "\\"Step\\"(\\"Step\\"(x))") ("Pack" "\\"Bind\\"(^x.?f[x])"))
       (judgments ("even" "nat") ("packed" "scoped") ("copied" "copyScoped")))'''
    driver = work / "theory-maps.metta"
    preamble = f'''{open_module}
(= (doubling) {doubling})
(= (checked) {good})
(= (under-binder) (gslt:check-inference-map ({source_path} "UnderBinder")
   ({source_path} "UnderTargetBinder") LNil {binder_map} ""))
'''
    driver.write_text(preamble + f'''
(= (nil-proof $mapping) (gslt:instantiate-transform-image $mapping "EvenZero" () (derivation) () ""))
(= (twice-proof $mapping $term $proof $parent)
   (gslt:instantiate-transform-image $mapping "EvenTwice" ($term) $proof ($parent) ""))
!(let (TheoryMapWitnesses $map $target $observer $proofs) (checked)
   (witnesses (gslt:list-to-tuple $proofs)))
!{refused}
!{good.replace('LNil (doubling) ""', 'LNil (doubling) "budget=1"')}
!{good.replace('(doubling)', doubling.replace('\\"Step\\"(\\"Step\\"(x))', '\\"Step\\"()'))}
!(let* (($map (checked))
        ((Transported $nil) (nil-proof $map))
        ((Transported $two) (twice-proof $map ("Nil") $nil 1))
        ((Transported $four) (twice-proof $map ("Step" ("Step" ("Nil"))) $two 3)))
   (chain-proof $four))
!(let* (($map (checked))
        ((Transported $nil) (nil-proof $map))
        ((Transported $two) (twice-proof $map ("Nil") $nil 1)))
   (gslt:instantiate-transform-image $map "Keep" (("Nil")) $two (1) ""))
!(let* (($map (checked)) ((Transported $proof) (nil-proof $map)))
   (twice-proof $map ("Step" ("Nil")) $proof 1))
!(let* (($map (checked)) ((Transported $proof) (nil-proof $map)))
   (twice-proof $map ("Nil") $proof 2))
!(let* (($map (under-binder)) ((Transported $proof) (nil-proof $map)))
   (gslt:instantiate-transform-image $map "PackTwice" (("Nil")) $proof (1) ""))
{compile_theory(source, "Steps", work / "steps.tcalc")}
{compile_theory(source, "UnderTargetBinder", work / "binder.tcalc")}
{compile_theory(source, "Doubling", work / "doubling.tcalc")}
{compile_theory(source, "UnderBinder", work / "binder-source.tcalc")}
{compile_theory(source, "Ticks", work / "ticks.tcalc")}
{compile_theory(source, "SeparatePremises", work / "separate.tcalc")}
{compile_theory(source, "CoincidentPremises", work / "coincident.tcalc")}
{compile_theory(source, "ScopedProofAtSeed", work / "scoped-proof-source.tcalc")}
{compile_theory(source, "ScopedProofTarget", work / "scoped-proof-target.tcalc")}
{compile_theory(source, "NewSeed", work / "new-seed.tcalc")}
''')
    observed = run(binary, driver).splitlines()
    assert len(observed) == 20, observed
    assert observed[1].startswith('(witnesses '), observed
    assert '(assumption ' in observed[1] and '("Step" ("Step" @0))' in observed[1], observed
    assert observed[2:4] == ['(gslt:invalid "the target cannot derive the image of the rule" "EvenTwice")',
                            '(TransportPending image "EvenZero")'], observed
    assert observed[4].startswith('(gslt:invalid "an operation image has the wrong type" ("Twice"'), observed

    four = observed[5].removeprefix('(chain-proof ')[:-1]
    assert four.startswith('(derivation ') and four.count('(inference ') == 5, observed
    assert '("Step" ("Step" ("Step" ("Step" ("Nil")))))' in four, four
    reused = observed[6]
    assert reused.startswith('(Transported ') and reused.count('(inference ') == 1, reused
    assert observed[7].startswith('(gslt:invalid "the image needs a proof of this premise"'), observed[7]
    assert observed[8].startswith('(gslt:invalid "an image premise needs an earlier target proof"'), observed[8]
    binder = observed[9].removeprefix('(Transported ')[:-1]
    assert binder.startswith('(derivation ') and '(lam ("Step" ("Step" ("Nil"))))' in binder, observed

    for label, proof, judgment in (("steps", four, "nat"), ("binder", binder, "scoped")):
        program = (work / f"{label}.tcalc").read_text()
        _, trace = query(binary, work, label, program, f'(read-judgment {proof})')
        assert trace[0].startswith(f'(judgment-proof checked ({judgment} '), trace
    false_site = four.replace(' 1 (fresh 0 0) (parents 4)', ' 0 (fresh 0 0) (parents 4)')
    assert false_site != four
    _, checked = query(binary, work, "false-site", (work / "steps.tcalc").read_text(),
                       f'(read-judgment {false_site})')
    assert checked == ['(judgment-proof invalid)'], checked
    program = (work / "doubling.tcalc").read_text()
    statuses, trace = query(binary, work, "source", program, '(derive even ("Twice" ("Twice" ("Zero"))))')
    [original] = [line for line in trace if line.startswith('(derivation ')]
    assert statuses == ['(queried even answered)'] and original.count('(inference ') == 3, trace
    wrong_parent = original.replace('(parents 2)', '(parents 1)')
    _, checked = query(binary, work, "unverified-bindings", program, f'(read-judgment {wrong_parent} (instances))')
    assert checked == ['(judgment-proof invalid)'], checked
    _, checked = query(binary, work, "bindings", program, f'(read-judgment {original} (instances))')
    assert checked[1] == '(instances (instance 1 0 ()) (instance 2 1 (("x" ("Zero")))) ' \
                         '(instance 3 1 (("x" ("Twice" ("Zero"))))))', checked

    program = (work / "binder-source.tcalc").read_text()
    statuses, trace = query(binary, work, "closed-binder-source", program,
                            '(derive copied ("Pack" (a. ("Twice" ("Zero")))))')
    [original_binder] = [line for line in trace if line.startswith('(derivation ')]
    repeated = re.search(r'\(parents (\d+) \1\)', original_binder)
    assert statuses == ['(queried copied answered)'] and repeated, trace
    _, binder_bindings = query(binary, work, "binder-bindings", program, f'(read-judgment {original_binder} (instances))')
    assert '("f" (lam ("Twice" ("Zero"))))' in binder_bindings[1], binder_bindings
    program = (work / "separate.tcalc").read_text()
    statuses, trace = query(binary, work, "separate-premises", program, '(derive choose ("A") ("B"))')
    [original_distinct] = [line for line in trace if line.startswith('(derivation ')]
    assert statuses == ['(queried choose answered)'] and '(parents 1 2)' in original_distinct, trace
    scoped_proof_source = (work / "scoped-proof-source.tcalc").read_text()
    statuses, trace = query(binary, work, "scoped-source-proof", scoped_proof_source, '(derive proved ("Seed"))')
    [source_scope] = [line for line in trace if line.startswith('(derivation ')]
    assert statuses == ['(queried proved answered)'], trace

    witness_driver = work / "transport-source.metta"
    witness_driver.write_text(preamble + f'''
(= (ticks) (gslt:check-inference-map ({source_path} "Steps") ({source_path} "Ticks") LNil
   (interpret (sorts ("Nat" "Time"))
     (operators ("Nil" "\\"Start\\"()") ("Step" "\\"Tick\\"(\\"Tick\\"(x))"))
     (judgments ("nat" "time"))) ""))
!(let $map (checked) (gslt:transport-theory-proof $map {original} ""))
!(let $map (checked) (gslt:transport-theory-proof $map {wrong_parent} ""))
!(let $map (checked) (gslt:transport-theory-proof $map {original} "budget=1"))
!(let (Transported $four) (gslt:transport-theory-proof (checked) {original} "")
   (gslt:transport-theory-proof (ticks) $four ""))
!(gslt:transport-theory-proof (under-binder) {original_binder} "")
!(gslt:check-inference-map ({source_path} "OpenRule") ({source_path} "AtZero") LNil
   (interpret (sorts) (operators) (judgments)) "")
!(let $map (gslt:check-inference-map ({source_path} "SeparatePremises") ({source_path} "CoincidentPremises") LNil
            (interpret (sorts) (operators ("A" "\\"Only\\"()") ("B" "\\"Only\\"()")) (judgments)) "")
   (gslt:transport-theory-proof $map {original_distinct} ""))
!(case (gslt:check-inference-map ({source_path} "ScopedSource") ({source_path} "ScopedTarget") LNil
          (interpret (sorts) (operators) (judgments)) "")
   (((TheoryMapWitnesses $map $target $observer (LCons ("Finish" (ImageWitness $first $count $proof $computations)) LNil))
     (let ($target-ok $observer-ok) ((fs:write {json.dumps(str(work / "scoped-target.tcalc"))} $target)
                                   (fs:write {json.dumps(str(work / "scoped-observer.tcalc"))} $observer))
       (scope-proof $proof)))
    ($bad $bad)))
!(gslt:check-inference-map ({source_path} "ScopedSource") ({source_path} "WrongLocal") LNil
   (interpret (sorts) (operators) (judgments)) "")
!(case (gslt:check-inference-map ({source_path} "ScopedProofAtSeed") ({source_path} "ScopedProofTarget") LNil
          (interpret (sorts) (operators) (judgments)) "")
   (((TheoryMapWitnesses $map $target $observer $proofs)
     (gslt:transport-theory-proof (TheoryMapWitnesses $map $target $observer $proofs) {source_scope} ""))
    ($bad $bad)))
!(gslt:check-inference-map ({source_path} "WithInversion") ({source_path} "Steps") LNil
   (interpret (sorts) (operators) (judgments)) "")
!(gslt:transport-theory-proof
   (gslt:check-inference-map ({source_path} "Steps") ({source_path} "NewSeed") LNil
     (interpret (sorts) (operators) (judgments)) "") {four} "")
!(gslt:check-inference-map ({source_path} "ScopedProofSource") ({source_path} "ScopedProofTarget") LNil
   (interpret (sorts) (operators) (judgments)) "")
''')
    results = run(binary, witness_driver).splitlines()
    assert len(results) == 14, results
    # The original third binder denotes a new name. The fixed Seed
    # requested by the target is available only in the AtSeed variant.
    assert results[13] == '(gslt:invalid "the target cannot derive the image of the rule" "FinishAt")', results
    assert results[1] == f'(Transported {four})', results
    assert results[2] == '(gslt:invalid "the source derivation does not replay" ((judgment-proof invalid)))', results
    assert results[3].startswith('(TransportPending source '), results
    assert results[4].startswith('(Transported ') and results[4].count('(inference ') == 9, results
    eighth = '("Tick" ' * 8 + '("Start")' + ')' * 8
    assert eighth in results[4], results
    assert results[5].startswith('(Transported ') and '(lam ("Step" ("Step" ("Nil"))))' in results[5], results
    assert re.search(r'\(parents (\d+) \1\)', results[5]), results
    assert results[6] == '(gslt:invalid "the target cannot derive the image of the rule" "FromNat")', results
    assert results[7].startswith('(Transported ') and '(parents 2)' in results[7], results
    assert '(parents 1)' not in results[7], results
    scope_proof = results[8].removeprefix('(scope-proof ')[:-1]
    assert scope_proof.startswith('(derivation ') and '(arguments (arguments @0 @1))' in scope_proof, results
    assert results[9] == '(gslt:invalid "the target cannot derive the image of the rule" "Finish")', results
    assert results[10].startswith('(Transported ') and '(arguments ("Seed") @1 @0 ("Seed"))' in results[10], results
    assert results[10].count('(assumption ') == 3 and '(fresh 0 2)' in results[10], results
    assert '(fresh 2 1)' in results[10], results
    assert results[11] == '(gslt:invalid "the target cannot derive the image of the rule" "InvertStep")', results
    assert results[12].startswith('(Transported '), results
    new_seed = (work / "new-seed.tcalc").read_text()
    verdicts, _ = query(binary, work, "inversion-after-extension", new_seed,
                        '(query nat ("Step" ("Bad")))', '(query nat ("Bad"))')
    assert verdicts == ['(queried nat answered)', '(queried nat refused)'], verdicts
    scoped_proof_target = (work / "scoped-proof-target.tcalc").read_text()
    modes = re.findall(r'^\(mode (\S+) ', scoped_proof_target, re.MULTILINE)
    families = re.findall(r'^\(family (\S+) ', scoped_proof_target, re.MULTILINE)
    assert f'(hypothesis {families.index("remembered")} {modes.index("remembered")} (arguments @0) arguments)' in results[10]
    assert f'(hypothesis {families.index("local")} {modes.index("local")} (arguments @2) arguments)' in results[10]
    scoped_observer = (work / "scoped-observer.tcalc").read_text()
    _, scope_steps = query(binary, work, "scoped-image", scoped_observer,
                           f'(read-judgment {scope_proof} (instances scopes))')
    assert scope_steps[0].startswith('(judgment-proof checked (Image0 '), scope_steps
    assert ('(openings @0 @1) (changes (with (binding @0 "Mark")) (with (binding @1 "Mark")) '
            '(with (hypothesis 0 0 (arguments @0) arguments)) ') in scope_steps[-1], scope_steps
    scoped_target = (work / "scoped-target.tcalc").read_text()
    statuses, _ = query(binary, work, "scoped-original-target", scoped_target, '(query finished)')
    assert statuses == ['(queried finished refused)'], statuses
    for label, line, judgment in (("ticks", results[4], "time"), ("binder", results[5], "copyScoped"),
                                  ("coincident", results[7], "choose"), ("scoped-proof-target", results[10], "proved")):
        program = (work / f"{label}.tcalc").read_text()
        proof = line.removeprefix('(Transported ')[:-1]
        _, trace = query(binary, work, f"verified-{label}", program, f'(read-judgment {proof})')
        assert trace[0].startswith(f'(judgment-proof checked ({judgment} '), trace
    captured = results[10].removeprefix('(Transported ')[:-1].replace('(fresh 2 1)', '(fresh 1 1)')
    _, checked = query(binary, work, "captured-fresh-name", scoped_proof_target, f'(read-judgment {captured})')
    assert checked == ['(judgment-proof invalid)'], checked
    print("Schematic witnesses transport whole derivations, including scoped terms and repeated citations.")
    check_shared_parameter(binary, work, fixtures, open_module)
    check_fresh_images(binary, work, source, open_module)
    check_indexed_images(binary, work, fixtures, open_module)
    if options.gslt_source:
        examples = options.gslt_source.resolve(strict=True) / "examples"
        check_retained_scopes(binary, work, fixtures, open_module, examples)
        check_step_and_path_images(binary, work, examples, open_module)


if __name__ == "__main__":
    main()
