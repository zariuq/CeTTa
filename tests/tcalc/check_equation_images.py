#!/usr/bin/env python3
"""Replay checked equation images through native contexts and binders."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import refuses_calls, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    directory = Path(__file__).resolve().parent
    source = directory / "equation_images.module"
    library = directory.parents[1] / "lib/tcalc_gslt_theory_maps.metta"
    module = json.dumps(str(source))
    syntax = {
        "Fold": '"Top"(x)', "Both": '"Pair"(x,x)', "Together": '"Pair"(l,r)',
        "Hide": '"Seed"()', "Box": '"Keep"(^v.?f[v])',
    }
    heads = " ".join(f'("{head}" {json.dumps(body)})' for head, body in syntax.items())
    driver = work / "equation-programs.metta"
    target_path = work / "target.tcalc"
    source_path = work / "source.tcalc"
    reading = f'''!(import! &self {json.dumps(str(library))})
(= (interpretation) (interpret (sorts) (operators {heads}) (judgments)))
(= (checked)
   (gslt:check-transform-map ({module} "Source") ({module} "Target") LNil (interpretation) ""))
'''
    driver.write_text(reading + "\n".join((
        compile_theory(source, "Source", source_path),
        compile_theory(source, "Target", target_path),
    )))
    assert run(binary, driver).splitlines()[1:] == ['(compiled "Source" 0 0)', '(compiled "Target" 0 0)']
    original = source_path.read_text()
    target = target_path.read_text()
    before = '("Both" ("Fold" ("Seed")))'
    after = '("Both" ("Seed"))'
    _, first = query(binary, work, "copy-source", original, f'(prove "Term" {before} = {after})')
    assert first[-1].startswith("(proof proved "), first
    copy = f'(prove "Term" {before} = {after} {first[0]})'
    erase = ('(prove "Term" ("Hide" ("Fold" ("Seed"))) = ("Hide" ("Seed")) '
             '(witness (forward "Unfold" (at 0) ("Hide" ("Seed")))))')
    hidden = ('(prove "Term" ("Hide" ("Fold" ("Seed"))) = ("Seed") '
              '(witness (forward "Hidden" (at) ("Seed"))))')
    under = ('(prove "Term" ("Box" (lam ("Both" ("Fold" ^0)))) = ("Box" (lam ("Both" ^0))) '
             '(witness (forward "Unfold" (at 0 0 0) ("Box" (lam ("Both" ^0))))))')
    exact = ('(prove "Term" ("Together" ("Fold" ("Seed")) ("Fold" ("Seed"))) '
             '= ("Together" ("Seed") ("Fold" ("Seed"))) '
             '(witness (forward "Unfold" (at 0) ("Together" ("Seed") ("Fold" ("Seed"))))))')
    inverse = f'''(prove "Term" {after} = {before}
      (witness (symmetry {before} (forward "Unfold" (at 0) {after}))))'''
    scoped = ('(scope (sorts "Term") (lam (prove "Term" ("Both" ("Fold" ^0)) = ("Both" ^0) '
              '(witness (forward "Unfold" (at 0) ("Both" ^0))))))')
    wrong_place = exact.replace("(at 0)", "(at 1)")
    cases = {
        "copy": (copy, ["0", "0", "1", "1"]),
        "erase": (erase, []),
        "hidden": (hidden, []),
        "under-binder": (under, ["0 0 0", "0 0 0", "0 0 1", "0 0 1"]),
        "equal-siblings": (exact, ["0", "0"]),
        "inverse": (inverse, ["0", "0", "1", "1"]),
        "scoped": (scoped, ["0", "0", "1", "1"]),
    }
    driver = work / "equation-images.metta"
    commands = [
        f'!(let $map (checked) (gslt:transport-theory-computation $map (parse {json.dumps(claim)}) ""))'
        for claim, _ in (*cases.values(), (wrong_place, []))
    ]
    commands.append(
        f'!(gslt:check-transform-map ({module} "Source") ({module} "First") LNil (interpretation) "")'
    )
    refuses_calls(binary, work / "computation-call.metta", reading,
                  '(gslt:transport-theory-computation (checked) $record "")', copy, '"Term"')
    driver.write_text(reading + "\n".join(commands) + "\n")
    outputs = run(binary, driver).splitlines()[1:]
    assert len(outputs) == len(cases) + 2, outputs
    for (name, (_, ports)), result in zip(cases.items(), outputs):
        assert result.startswith("(Transported "), (name, result)
        claim = result.removeprefix("(Transported ")[:-1]
        assert re.findall(r"\(at ([\d ]+)\)", claim) == ports, (name, claim)
        assert claim.count('"TopMiddle"') == claim.count('"MiddleDone"') == len(ports) // 2, (name, claim)
        _, trace = query(binary, work, name, target, f'(read-proof {claim})')
        assert trace[-1].startswith("(proof checked "), (name, trace)
        if name == "equal-siblings":
            changed = claim.replace("(at 0)", "(at 1)", 1)
            _, rejected = query(binary, work, "receiving-wrong-place", target, f'(read-proof {changed})')
            assert rejected[-1].startswith("(proof invalid-witness "), rejected
    assert outputs[-2].startswith('(gslt:refused "the source computation does not replay"'), outputs[-2]
    assert outputs[-1] == '(gslt:refused "the target cannot derive the image of the equation" "Unfold")', outputs
    print("Equation images replay through copying, erasure, symmetry, and native binder scope.")


if __name__ == "__main__":
    main()
