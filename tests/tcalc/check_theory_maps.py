#!/usr/bin/env python3
"""Check a derived operation and the target derivations of its source rules."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    fixtures = Path(__file__).parent.resolve()
    source = fixtures / "theory_maps.module"
    library = fixtures.parents[1] / "lib/tcalc_gslt_theory_maps.metta"
    source_path = json.dumps(str(source))
    open_module = f'!(import! &self {json.dumps(str(library))})'
    # Even on fresh formal arguments the OneName inference needs x /= x.
    # The map must reject it before any concrete instance is transported.
    # check_apart_images exercises distinct inputs with a common image.
    points = json.dumps(str(fixtures / "judgment_apartness.module"))
    identifies = work / "identify-points.metta"
    identifies.write_text(open_module + rf'''
!(gslt:check-transform-map ({points} "Points") ({points} "Points") LNil
   (interpret (sorts ("Point" "Point") ("Other" "Other"))
    (operators ("Left" "\"Left\"()") ("Right" "\"Left\"()") ("Outside" "\"Outside\"()"))
    (judgments ("separate" "separate") ("scoped" "scoped") ("same" "same"))) "")
''')
    verdict = run(binary, identifies).splitlines()[-1]
    assert verdict == '(gslt:refused "an image identifies terms required to be apart" "OneName")', verdict

    doubling = '''(interpret (sorts ("Even" "Nat"))
       (operators ("Zero" "\\"Nil\\"()") ("Twice" "\\"Step\\"(\\"Step\\"(x))"))
       (judgments ("even" "nat")))'''
    good = f'(gslt:check-transform-map ({source_path} "Reusing") ({source_path} "Steps") LNil (doubling) "")'
    refused = good.replace('"Steps"', '"EmptyStep"')
    binder_map = '''(interpret (sorts ("Even" "Nat") ("Body" "Scope"))
       (operators ("Zero" "\\"Nil\\"()") ("Twice" "\\"Step\\"(\\"Step\\"(x))") ("Pack" "\\"Bind\\"(^x.?f[x])"))
       (judgments ("even" "nat") ("packed" "scoped") ("copied" "copyScoped")))'''
    driver = work / "theory-maps.metta"
    preamble = f'''{open_module}
(= (doubling) {doubling})
(= (checked) {good})
(= (under-binder) (gslt:check-transform-map ({source_path} "UnderBinder")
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
{compile_theory(source, "ScopedProofSource", work / "scoped-proof-source.tcalc")}
{compile_theory(source, "ScopedProofTarget", work / "scoped-proof-target.tcalc")}
{compile_theory(source, "NewSeed", work / "new-seed.tcalc")}
''')
    observed = run(binary, driver).splitlines()
    assert len(observed) == 20, observed
    assert observed[1].startswith('(witnesses '), observed
    assert '(assumption ' in observed[1] and '("Step" ("Step" @0))' in observed[1], observed
    assert observed[2:4] == ['(gslt:refused "the target cannot derive the image of the rule" "EvenTwice")',
                            '(TransportPending image "EvenZero")'], observed
    assert observed[4].startswith('(gslt:refused "an operation image has the wrong type" ("Twice"'), observed

    four = observed[5].removeprefix('(chain-proof ')[:-1]
    assert four.startswith('(derivation ') and four.count('(inference ') == 5, observed
    assert '("Step" ("Step" ("Step" ("Step" ("Nil")))))' in four, four
    reused = observed[6]
    assert reused.startswith('(Transported ') and reused.count('(inference ') == 1, reused
    assert observed[7].startswith('(gslt:refused "the image needs a proof of this premise"'), observed[7]
    assert observed[8].startswith('(gslt:refused "an image premise needs an earlier target proof"'), observed[8]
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
(= (ticks) (gslt:check-transform-map ({source_path} "Steps") ({source_path} "Ticks") LNil
   (interpret (sorts ("Nat" "Time"))
     (operators ("Nil" "\\"Start\\"()") ("Step" "\\"Tick\\"(\\"Tick\\"(x))"))
     (judgments ("nat" "time"))) ""))
!(let $map (checked) (gslt:transport-theory-proof $map {original} ""))
!(let $map (checked) (gslt:transport-theory-proof $map {wrong_parent} ""))
!(let $map (checked) (gslt:transport-theory-proof $map {original} "budget=1"))
!(let (Transported $four) (gslt:transport-theory-proof (checked) {original} "")
   (gslt:transport-theory-proof (ticks) $four ""))
!(gslt:transport-theory-proof (under-binder) {original_binder} "")
!(gslt:check-transform-map ({source_path} "OpenRule") ({source_path} "AtZero") LNil
   (interpret (sorts) (operators) (judgments)) "")
!(let $map (gslt:check-transform-map ({source_path} "SeparatePremises") ({source_path} "CoincidentPremises") LNil
            (interpret (sorts) (operators ("A" "\\"Only\\"()") ("B" "\\"Only\\"()")) (judgments)) "")
   (gslt:transport-theory-proof $map {original_distinct} ""))
!(case (gslt:check-transform-map ({source_path} "ScopedSource") ({source_path} "ScopedTarget") LNil
          (interpret (sorts) (operators) (judgments)) "")
   (((TheoryMapWitnesses $map $target $observer (LCons ("Finish" (ImageWitness $first $count $proof $computations)) LNil))
     (let ($target-ok $observer-ok) ((fs:write {json.dumps(str(work / "scoped-target.tcalc"))} $target)
                                   (fs:write {json.dumps(str(work / "scoped-observer.tcalc"))} $observer))
       (scope-proof $proof)))
    ($bad $bad)))
!(gslt:check-transform-map ({source_path} "ScopedSource") ({source_path} "WrongLocal") LNil
   (interpret (sorts) (operators) (judgments)) "")
!(case (gslt:check-transform-map ({source_path} "ScopedProofSource") ({source_path} "ScopedProofTarget") LNil
          (interpret (sorts) (operators) (judgments)) "")
   (((TheoryMapWitnesses $map $target $observer $proofs)
     (gslt:transport-theory-proof (TheoryMapWitnesses $map $target $observer $proofs) {source_scope} ""))
    ($bad $bad)))
!(gslt:check-transform-map ({source_path} "WithInversion") ({source_path} "Steps") LNil
   (interpret (sorts) (operators) (judgments)) "")
!(gslt:transport-theory-proof
   (gslt:check-transform-map ({source_path} "Steps") ({source_path} "NewSeed") LNil
     (interpret (sorts) (operators) (judgments)) "") {four} "")
''')
    results = run(binary, witness_driver).splitlines()
    assert len(results) == 13, results
    assert results[1] == f'(Transported {four})', results
    assert results[2] == '(gslt:refused "the source derivation does not replay" ((judgment-proof invalid)))', results
    assert results[3].startswith('(TransportPending source '), results
    assert results[4].startswith('(Transported ') and results[4].count('(inference ') == 9, results
    eighth = '("Tick" ' * 8 + '("Start")' + ')' * 8
    assert eighth in results[4], results
    assert results[5].startswith('(Transported ') and '(lam ("Step" ("Step" ("Nil"))))' in results[5], results
    assert re.search(r'\(parents (\d+) \1\)', results[5]), results
    assert results[6] == '(gslt:refused "the target cannot derive the image of the rule" "FromNat")', results
    assert results[7].startswith('(Transported ') and '(parents 2)' in results[7], results
    assert '(parents 1)' not in results[7], results
    scope_proof = results[8].removeprefix('(scope-proof ')[:-1]
    assert scope_proof.startswith('(derivation ') and '(arguments (arguments @0 @1))' in scope_proof, results
    assert results[9] == '(gslt:refused "the target cannot derive the image of the rule" "Finish")', results
    assert results[10].startswith('(Transported ') and '(arguments ("Seed") @1 @0 ("Seed"))' in results[10], results
    assert results[10].count('(assumption ') == 3 and '(fresh 0 2)' in results[10], results
    assert '(fresh 2 1)' in results[10], results
    assert results[11] == '(gslt:refused "the target cannot derive the image of the rule" "InvertStep")', results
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


if __name__ == "__main__":
    main()
