#!/usr/bin/env python3
"""Transport a computed equality in a shared, scoped derivation."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import refuses_calls, run


def derivation(binary, work, name, program, goal):
    _, trace = query(binary, work, name, program, f"(derive {goal})")
    [proof] = [line for line in trace if line.startswith("(derivation ")]
    return proof


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    directory = Path(__file__).resolve().parent
    module = directory / "equation_images.module"
    library = directory.parents[1] / "lib/tcalc_gslt_theory_maps.metta"
    imports = f'!(import! &self {json.dumps(str(library))})'
    names = ("ComparisonSource", "ComparisonTarget", "ComparisonExtended", "ReadySource", "ReadyTarget")
    paths = {name: work / f"{name}.tcalc" for name in names}
    driver = work / "computed-programs.metta"
    driver.write_text("\n".join((imports, *(compile_theory(module, name, paths[name]) for name in names), "")))
    assert run(binary, driver).splitlines()[1:] == [f'(compiled "{name}" {count} 0)'
                                                     for name, count in zip(names, (2, 3, 4, 1, 1))]
    source, target, later, ready_source, ready_target = (paths[name].read_text() for name in names)
    before = '("Box" (x. ("Box" (y. ("Together" ("Both" ("Fold" x)) y)))))'
    after = '("Box" (x. ("Box" (y. ("Together" ("Both" x) y)))))'
    original = derivation(binary, work, "closed-source", source, f"abstracted {before} {after}")
    assert original.count("(computed ") == 1 and '(parents 1 1)' in original, original
    _, original_reading = query(binary, work, "source-computations", source,
                                f'(read-judgment {original} (instances scopes computations))')
    assert original_reading[0].startswith("(judgment-proof checked (abstracted "), original_reading
    assert original_reading[-1].startswith('(computations (computation 1 (openings @0 @1) (scope '), original_reading
    ready = derivation(binary, work, "source-ready", ready_source, 'ready ("Seed")')

    location = json.dumps(str(module))
    syntax = {
        "Fold": '"Top"(x)', "Both": '"Pair"(x,x)', "Together": '"Pair"(r,l)',
        "Hide": '"Seed"()', "Box": '"Keep"(^v.?f[v])',
    }
    heads = " ".join(f'("{name}" {json.dumps(body)})' for name, body in syntax.items())
    driver = work / "transport-computations.metta"
    maps = f'''{imports}
(= (mapping $source $target $operators $judgments)
   (gslt:check-transform-map ({location} $source) ({location} $target) LNil
     (interpret (sorts) $operators $judgments) "budget=6000"))
(= (comparison)
   (mapping "ComparisonSource" "ComparisonTarget" (operators {heads}) (judgments ("sourceEq" "targetEq"))))
'''
    refuses_calls(binary, work / "proof-call.metta", maps,
                  '(gslt:transport-theory-proof (comparison) (parse $record) "budget=6000")', original, '(parents 1 1)')
    driver.write_text(f'''{maps}
!(gslt:transport-theory-proof (comparison) (parse {json.dumps(original)}) "budget=6000")
!(let (Transported $proof) (gslt:transport-theory-proof (comparison) (parse {json.dumps(original)}) "budget=6000")
   (gslt:transport-theory-proof (mapping "ComparisonTarget" "ComparisonTarget" (operators) (judgments))
     $proof "budget=6000"))
!(let (Transported $proof) (gslt:transport-theory-proof (comparison) (parse {json.dumps(original)}) "budget=6000")
   (gslt:transport-transform-proof
     (gslt:compile-transform-route {location} "ComparisonTarget" "MoreComparisons" LNil) $proof "budget=6000"))
!(gslt:transport-theory-proof (mapping "ReadySource" "ReadyTarget" (operators {heads}) (judgments))
     (parse {json.dumps(ready)}) "budget=6000")
''')
    results = run(binary, driver).splitlines()[1:]
    assert len(results) == 4 and all(line.startswith("(Transported ") for line in results), results
    image, composed, extended, inferred = [line.removeprefix("(Transported ")[:-1] for line in results]
    assert image.count("(computed ") == 1 and '(parents 1 1)' in image, image
    assert '(computed (sequent 2 (arguments ("Pair" @0 ("Pair" ("Top" @1) ("Top" @1))))' in image, image
    boundary, *bound = re.search(r'(\(hypothesis 0 4 \(arguments @1\) arguments\) (\(binding @\d "Term"\))'
                                 r' (\(binding @\d "Term"\))\)\)) 4 \(witness ', image).groups()
    assert sorted(bound) == ['(binding @0 "Term")', '(binding @1 "Term")'], image
    assert re.findall(r"\(at ([\d ]+)\)", image) == ["1 0", "1 0", "1 1", "1 1"], image
    for label, proof in (("relative-computation", image), ("second-transport", composed)):
        _, readings = query(binary, work, label, target, f'(read-judgment {proof} (instances scopes computations))')
        assert readings[0].startswith('(judgment-proof checked (abstracted '), readings
        assert readings[-1].startswith('(computations (computation 1 (openings @0 @1) (scope '), readings
        assert '("Pair" ^1 ("Pair" ("Top" ^0) ("Top" ^0)))' in readings[-1], readings
    assert '(scope (sorts "Value" "Value")' in extended and extended.count('"Front"') > 2, extended
    _, later_reading = query(binary, work, "later-stage", later, f'(read-judgment {extended})')
    assert later_reading[0].startswith('(judgment-proof checked (abstracted '), later_reading
    assert '(computed (sequent 1 (arguments "Term" ("Top" ("Seed")) = ("Seed")) arguments (context)) 1 ' in inferred
    _, ready_reading = query(binary, work, "receiving-primitive", ready_target, f'(read-judgment {inferred})')
    assert ready_reading == ['(judgment-proof checked (ready (arguments ("Seed")) arguments))'], ready_reading

    wrong_place = image.replace("(at 1 0)", "(at 0 0)", 1)
    foreign_name = image.replace('("Middle" @1)', '("Middle" @2)', 1)
    wrong_site = image.replace(f'{boundary} 4 (witness ', f'{boundary} 3 (witness ', 1)
    for label, bad in (("wrong-place", wrong_place), ("foreign-name", foreign_name), ("wrong-site", wrong_site)):
        assert bad != image
        _, refused = query(binary, work, label, target, f'(read-judgment {bad} (instances scopes computations))')
        assert refused == ['(judgment-proof invalid)'], (label, refused)

    local = '''(step one)
(native-binder lam)
(result-sort "A" "Term")
(result-sort "B" "Term")
(mode equal (in $a) (out $b) (sorts "Term" "Term") (observe =))
(mode hypothetical (in))
(family assumed equal)
(infer Read (with (assumed ("A") ("B")) (equal ("A") ("B"))) --- (hypothetical))
'''
    answers, _ = query(binary, work, "hypothetical-computation", local, '(query hypothetical)',
                       '(query equal ("A") (out ("B")))')
    assert answers == ['(queried hypothetical answered)', '(queried equal refused)'], answers
    malformed = work / "unwitnessed-computed-conclusion.tcalc"
    malformed.write_text(local + '(infer Assert --- (equal ("A") ("B")))\n(query hypothetical)\n')
    rejected = subprocess.run([binary, "--lang", "tcalc", malformed], capture_output=True, text=True)
    assert rejected.returncode and "a computed judgment is defined by its declared computation" in rejected.stderr
    print("Computed derivations transport across reordered scopes and replay against the receiving sequents.")


if __name__ == "__main__":
    main()
