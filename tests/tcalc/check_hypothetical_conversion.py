#!/usr/bin/env python3
"""Transport exact proof premises and formation-indexed guarded laws."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run


def derive(binary, work, name, program, request):
    statuses, trace = query(binary, work, name, program, f"(derive {request})")
    assert statuses[-1].endswith(" answered)"), trace
    [receipt] = [line for line in trace if line.startswith("(derivation ")]
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    tests = Path(__file__).resolve().parent
    library = tests.parents[1] / "lib/tcalc_gslt_theory_maps.metta"
    hypothetical = tests / "hypothetical_conversion.module"
    formation = tests / "formation_equations.module"
    opening = f'!(import! &self {json.dumps(str(library))})'
    entries = ((hypothetical, "Source", 5), (hypothetical, "Target", 6), (hypothetical, "Beta", 5),
               (hypothetical, "ScopedSource", 6), (hypothetical, "ScopedTarget", 7),
               (hypothetical, "ScopedExtended", 8), (hypothetical, "ScopedFinal", 7),
               (hypothetical, "FinalExtended", 8), (hypothetical, "WrongFrame", 7),
               (formation, "Base", 13), (formation, "Extended", 14))
    paths = {theory: work / f"{theory}.tcalc" for _, theory, _ in entries}
    driver = work / "compile.metta"
    driver.write_text("\n".join((opening, *(compile_theory(module, theory, paths[theory])
                                             for module, theory, _ in entries), "")))
    assert run(binary, driver).splitlines()[1:] == [f'(compiled "{theory}" {count} 0)'
                                                     for _, theory, count in entries]
    programs = {name: path.read_text() for name, path in paths.items()}
    source, target, beta = (programs[name] for name in ("Source", "Target", "Beta"))
    scoped_source, scoped_target, scoped_extended, wrong_frame = (programs[name] for name in (
        "ScopedSource", "ScopedTarget", "ScopedExtended", "WrongFrame"))
    base, extended = programs["Base"], programs["Extended"]
    at_seed = derive(binary, work, "closed", source,
                     'convertible ("Alias" ("Seed")) ("Seed") (out ("Here"))')
    below_binder = derive(binary, work, "opened", source,
                          'lifted ("Box" (lam ("Alias" ^0))) ("Box" (lam ^0))')
    cited = derive(binary, work, "formed-cited", base,
                   'convertible ("Wrap" ("Left")) ("Wrap" ("Alias")) (out ("Here"))')
    exact_step = derive(binary, work, "formed-exact", base,
                       'convertible ("Right") ("Left") (out ("Here"))')
    assert cited.count("(inference ") == 6 and "(parents 1 2 3 4)" in cited, cited
    assert "(computed " in exact_step and '"Advance"' in exact_step, exact_step
    reduced = derive(binary, work, "beta-binder-places", beta,
                     'convertible ("App" ("Lam" (lam ^0)) ("Seed")) ("Seed") (out ("Here"))')
    assert ' 4 (fresh ' in reduced, reduced
    _, checked = query(binary, work, "replay-beta", beta, f"(read-judgment {reduced})")
    assert checked[0].startswith("(judgment-proof checked (convertible "), checked
    for label, program, wrapper, alias, application in (
        ("source", scoped_source, "Box", "Alias", '("Pair" ("Alias" ^1) ^0)'),
        ("target", scoped_target, "Keep", "Top", '("Pair" ^0 ("Top" ^1))'),
    ):
        lhs = f'("{wrapper}" (lam ("{wrapper}" (lam {application}))))'
        rhs = lhs.replace(f'("{alias}" ^1)', '^1')
        scoped_proof = derive(binary, work, f"exact-in-{label}-scope", program, f"enclosed {lhs} {rhs}")
        assert scoped_proof.count("(computed ") == 1, scoped_proof
        _, exact = query(binary, work, f"replay-{label}-scope", program, f"(read-judgment {scoped_proof})")
        assert exact[0].startswith("(judgment-proof checked (enclosed "), exact
        if label == "target":
            assert "(parents 1 1)" in scoped_proof, scoped_proof
            _, stale = query(binary, work, "different-local-hypothesis", wrong_frame, f"(read-judgment {scoped_proof})")
            assert stale == ["(judgment-proof invalid)"], stale
        else:
            scoped_origin = scoped_proof

    for label, program in (("source", source), ("target", target)):
        _, syntax = query(binary, work, f"syntax-{label}", program, '(prove "Expr" ("Seed") = ("Other"))')
        assert syntax[-1].startswith("(proof proved "), syntax
        statuses, _ = query(binary, work, f"cross-fiber-{label}", program,
                            '(query convertible ("Seed") ("Other") (out ("Here")))')
        assert statuses == ["(queried convertible refused)"], statuses

    hypo_path = json.dumps(str(hypothetical))
    formation_path = json.dumps(str(formation))
    wrap = json.dumps('"Wrap"("Wrap"(a))')
    driver = work / "transport.metta"
    driver.write_text(f'''{opening}
(= (exact-map)
   (gslt:check-transform-map ({hypo_path} "Source") ({hypo_path} "Target") LNil
     (interpret (sorts) (operators ("Alias" "\\"Top\\"(a)") ("Box" "\\"Keep\\"(^v.?f[v])")) (judgments)) "budget=6000"))
(= (formation-map)
   (gslt:check-transform-map ({formation_path} "Base") ({formation_path} "Extended") LNil
     (interpret (sorts) (operators ("Wrap" {wrap})) (judgments)) "budget=6000"))
!(gslt:transport-theory-proof (exact-map) (parse {json.dumps(at_seed)}) "budget=6000")
!(gslt:transport-theory-proof (exact-map) (parse {json.dumps(below_binder)}) "budget=6000")
!(gslt:transport-theory-proof (formation-map) (parse {json.dumps(cited)}) "budget=6000")
!(gslt:transport-theory-proof (formation-map) (parse {json.dumps(exact_step)}) "budget=6000")
''')
    images = run(binary, driver).splitlines()[1:]
    assert len(images) == 4 and all(image.startswith("(Transported ") for image in images), images
    closed, opened, formed, proper = [image.removeprefix("(Transported ")[:-1] for image in images]
    assert all(proof.count("(computed ") == 1 and "(parents 1 3 2 1)" in proof for proof in (closed, opened)), images
    assert '("Top" @0) = @0' in opened and '(fresh 0 1)' in opened, opened
    assert '(hypothesis 0 0 (arguments @0) (arguments ("Here")))' in opened, opened
    assert '("Wrap" ("Wrap" ("Left")))' in formed and '(parents 1 2 3 4)' in formed, formed
    assert '(arguments "Phase" ("Start") ~> ("Done"))' in proper and '"Advance"' in proper, proper

    for label, program, proof, root in (("closed", target, closed, "convertible"),
                                       ("opened", target, opened, "lifted"),
                                       ("formed", extended, formed, "convertible"),
                                       ("proper", extended, proper, "convertible")):
        _, trace = query(binary, work, f"replay-{label}", program, f"(read-judgment {proof})")
        assert trace[0].startswith(f"(judgment-proof checked ({root} "), trace
    broken = opened.replace('"TopMiddle"', '"UnknownLaw"', 1)
    _, checked = query(binary, work, "tampered-proof", target, f"(read-judgment {broken})")
    assert checked == ["(judgment-proof invalid)"], checked

    observer_file = work / "scoped-map-observer.tcalc"
    witness_file = work / "scoped-map-witness.proof"
    receipt_file = work / "scoped-map-receipt.proof"
    composed_file = work / "composed-map-receipt.proof"
    pair = json.dumps('"Pair"(r,l)')
    nested_pair = json.dumps('"Pair"(l,"Pair"(r,"Seed"()))')
    driver = work / "scoped-map.metta"
    driver.write_text(f'''{opening}
(= (scoped-map $target)
   (gslt:check-transform-map ({hypo_path} "ScopedSource") ({hypo_path} $target) LNil
     (interpret (sorts) (operators ("Alias" "\\"Top\\"(a)") ("Box" "\\"Keep\\"(^v.?f[v])") ("Pair" {pair})) (judgments)) "budget=6000"))
!(let $map (scoped-map "ScopedTarget")
   (case $map
     (((TheoryMapWitnesses $source $target $observer $proofs)
       (let* (((some (ImageWitness $first $count $proof $evidence)) (gslt:lookup-type $proofs "Deep"))
              ($_ (fs:write {json.dumps(str(observer_file))} $observer))
              ($_ (fs:write {json.dumps(str(witness_file))} (repr $proof))))
         (case (gslt:transport-theory-proof $map (parse {json.dumps(scoped_origin)}) "budget=6000")
           (((Transported $receipt)
             (let $_ (fs:write {json.dumps(str(receipt_file))} (repr $receipt))
               (gslt:transport-transform-proof
                 (gslt:compile-transform-route {hypo_path} "ScopedTarget" "LaterScoped" LNil)
                 $receipt "budget=6000")))
            ($bad $bad)))))
      ($bad $bad))))
!(case (gslt:transport-theory-proof
         (gslt:check-transform-map ({hypo_path} "ScopedTarget") ({hypo_path} "ScopedFinal") LNil
           (interpret (sorts) (operators ("Pair" {nested_pair})) (judgments ("enclosed" "covered"))) "budget=6000")
         (parse (fs:read-text {json.dumps(str(receipt_file))})) "budget=6000")
   (((Transported $receipt)
     (let $_ (fs:write {json.dumps(str(composed_file))} (repr $receipt))
       (gslt:transport-transform-proof (gslt:compile-transform-route {hypo_path} "ScopedFinal" "LaterFinal" LNil)
         $receipt "budget=6000")))
    ($bad $bad)))
!(case (scoped-map "WrongFrame")
   (((TheoryMapWitnesses $source $target $observer $proofs) unexpected-witness)
    ($bad $bad)))
''')
    good, composed, bad = run(binary, driver).splitlines()[1:]
    assert good.startswith("(Transported (with-lemmas "), good
    assert '"Deep"' in bad and bad.startswith(("(TransportPending image ", "(gslt:refused ")), bad
    transported = receipt_file.read_text()
    later = good.removeprefix("(Transported ")[:-1]
    assert '"Value"' in later and '"Front"' in later and '"Expr"' not in later, later
    for label, program, receipt in (("scoped-concrete", scoped_target, transported),
                                    ("scoped-after-extension", scoped_extended, later)):
        assert receipt.count("(parameter ImageArgument") == 1, receipt
        assert "(arguments @1 @0)" in receipt and "(parents 4 4)" in receipt, receipt
        _, checked = query(binary, work, label, program, f"(read-judgment {receipt})")
        assert checked[0] == "(parameter ImageArgument0 checked)", checked
        assert checked[-1].startswith("(judgment-proof checked (enclosed "), checked
    assert composed.startswith("(Transported (with-lemmas "), composed
    final_proof = composed_file.read_text()
    final_extended = composed.removeprefix("(Transported ")[:-1]
    assert final_proof.count("(parameter ImageArgument") == 1, final_proof
    assert '("Pair" ("Top" @0) ("Seed"))' in final_proof and '(parents 4 4)' in final_proof, final_proof
    assert '"Value"' in final_extended and '"Front"' in final_extended and '(parents 4 4)' in final_extended, final_extended
    for theory, receipt in (("ScopedFinal", final_proof), ("FinalExtended", final_extended)):
        _, checked = query(binary, work, f"replay-{theory}", programs[theory],
                           f"(read-judgment {receipt} (instances scopes computations definitions))")
        assert checked[0] == "(parameter ImageArgument0 checked)" and checked[1].startswith(
            "(judgment-proof checked (covered "), checked
        assert checked[-1].count("(definition ") == 1 and '(computation 1 (openings @0 @1)' in checked[-1], checked
    broken = transported.replace('"MiddleDone"', '"UnknownLaw"', 1)
    assert broken != transported, transported
    _, checked = query(binary, work, "tampered-shared-body", scoped_target, f"(read-judgment {broken})")
    assert checked == ["(parameter ImageArgument0 invalid)"], checked
    swapped = transported.replace("proof-arguments (arguments (arguments @1 @0))",
                                 "proof-arguments (arguments (arguments @0 @1))", 1)
    assert swapped != transported, transported
    _, checked = query(binary, work, "swapped-proof-arguments", scoped_target,
                       f"(read-judgment {swapped} (instances scopes computations definitions))")
    assert checked == ["(parameter ImageArgument0 checked)", "(judgment-proof invalid)"], checked
    certified = witness_file.read_text()
    assert "(proof-binding @0 @1)" in certified and "(arguments @0 @1 @3 @2)" in certified, certified
    assert re.search(r"\(parents (\d+) \1\)", certified), certified
    observer = observer_file.read_text()
    _, checked = query(binary, work, "scoped-map-witness", observer, f"(read-judgment {certified})")
    assert checked[-1].startswith("(judgment-proof checked (Image5 "), checked
    forged, count = re.subn(r"(\(computed \(sequent \d+ proof-arguments .*?\) \d+ )\d+(\))",
                           r"\g<1>1\2", certified, count=1)
    assert count == 1 and forged != certified, certified
    _, rejected = query(binary, work, "forged-parameter-selection", observer, f"(read-judgment {forged})")
    assert rejected[-1] == "(judgment-proof invalid)", rejected

    local = '''(step one)
(native-binder lam)
(result-sort "A" "Term")
(result-sort "B" "Term")
(result-sort "Index" "Fiber")
(mode local (in))
(mode bare (in))
(mode ill (in))
(family assumed (prove))
(infer Local (with (assumed "Term" ("A") = ("B")) (prove "Term" ("A") = ("B"))) --- (local))
(infer Bare (prove "Term" ("A") = ("B")) --- (bare))
(infer Ill (with (assumed "Term" ("A") = ("Index")) (prove "Term" ("A") = ("Index"))) --- (ill))
'''
    answers, _ = query(binary, work, "exact-assumptions", local,
                       "(query local)", "(query bare)", "(query ill)")
    assert answers == ["(queried local answered)", "(queried bare refused)", "(queried ill refused)"], answers
    print("Exact proof hypotheses replay with their sorts, binders, and formation guards.")


if __name__ == "__main__":
    main()
