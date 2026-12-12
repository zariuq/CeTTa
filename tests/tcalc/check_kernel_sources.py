#!/usr/bin/env python3
"""Lower authored HOL, Megalodon and MM0 modules and replay representative claims."""

import argparse
import json
from pathlib import Path
import re

from check_contextual_gslt import run
from check_declared_equations import write_goal


KERNELS = ("HOLLightKernel", "MegalodonKernel", "MM0Kernel")


def lower_kernels(binary, modules, work):
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"
    forms = [f"!(import! &self {json.dumps(str(library))})"]
    for name in KERNELS:
        source, target, imports = map(json.dumps, map(str, (modules / f"{name}.module", work / f"{name}.tcalc", modules)))
        forms.append(f'''!(let* (((gslt:language (language $name $types $terms $equations $source-rules))
               (gslt:read-module-in by-sort {source} "" (LCons {imports} LNil)))
             ((Compiled $rules $frames $text)
               (gslt:transform-language (language $name $types $terms $equations $source-rules)))
             ($saved (fs:write {target} $text)))
      (lowered {json.dumps(name)} (gslt:length $source-rules) $rules $frames))''')
    driver = work / "lower-kernels.metta"
    driver.write_text("\n".join(forms) + "\n")
    output = run(binary, driver)
    counts = re.findall(r'\(lowered "(\w+)" (\d+) (\d+) (\d+)\)', output)
    assert [name for name, *_ in counts] == list(KERNELS), output
    for _, source, rewrites, frames in counts:
        assert int(source) == int(rewrites) + int(frames), counts
    return {name: (work / f"{name}.tcalc").read_text() for name in KERNELS}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    programs = lower_kernels(binary, options.modules.resolve(strict=True), work)

    def observe(name, kernel, goal, witness=None):
        path = write_goal(work, name, programs[kernel], goal, witness)
        return run(binary, "--lang", "tcalc", "--profile", "budget=4000000", path)

    mm0 = programs["MM0Kernel"]
    assert re.search(r'\(rewrite "ns-eq-cc" .*\("bool.eq" \$b1 \$b2\)', mm0)
    suffix = '("ns.nil") ("ns.nil")'
    mm0_query = f'(prove "Bool" ("ns.eq" ("ns.node" ("bool.f") {suffix}) ("ns.node" ("bool.t") {suffix})) ~> '
    mm0_goal = mm0_query + '("bool.f"))'
    witness, status = observe("mm0-distinct", "MM0Kernel", mm0_goal).splitlines()
    assert '"ns-eq-cc"' in witness and '"beq-ft"' in witness and status.startswith("(proof proved "), status
    assert witness.count('"ns-eq-nn"') == 2, witness
    assert observe("mm0-replay", "MM0Kernel", mm0_goal, witness).startswith("(proof checked ")
    assert observe("mm0-wrong", "MM0Kernel", mm0_query + '("bool.t"))').startswith("(proof refused ")

    variable = '("hl:Var" ("hl:nnil") ("hl:Tyvar" ("hl:nnil")))'
    refl = f'("hl:REFL" {variable})'
    successor, status = observe("hol-refl", "HOLLightKernel", f'(successors "Thm" {refl})').splitlines()
    assert status.startswith("(successors complete "), status
    target, proof = successor.removeprefix("(successor ")[:-1].split(" (witness ", 1)
    proof = "(witness " + proof
    assert target.startswith('("hl:Sequent" ("hl:tmnil")') and '"REFL" (at)' in proof, proof
    assert observe("hol-replay", "HOLLightKernel", f'(prove "Thm" {refl} ~> {target})', proof).startswith("(proof checked ")
    wrong = f'(prove "Thm" {refl} ~> ("hl:Sequent" ("hl:tmnil") {variable}))'
    assert observe("hol-wrong", "HOLLightKernel", wrong, proof).startswith("(proof invalid-witness ")

    atom = '("Tm.db" ("nat.z"))'
    context = f'("ctx" ("nat.z") ("tps.nil") ("tms.cons" {atom} ("tms.nil")))'
    hypothesis = f'(prove "Tm" ("pf.ref" ((Free "Thy") "T") {context} ("Pf.hyp" ("nat.z"))) ~> {atom})'
    witness, status = observe("megalodon-hyp", "MegalodonKernel", hypothesis).splitlines()
    assert '"HYP"' in witness and '"TMS-NTH-Z"' in witness and status.startswith("(proof proved "), status
    assert observe("megalodon-replay", "MegalodonKernel", hypothesis, witness).startswith("(proof checked ")
    wrong = hypothesis.replace('("Pf.hyp" ("nat.z"))', '("Pf.hyp" ("nat.s" ("nat.z")))')
    assert observe("megalodon-wrong", "MegalodonKernel", wrong).startswith("(proof refused ")

    proposition = f'("Tm.all" ("Tp.prop") {atom})'
    application = f'("Tm.app" ("Tm.lam" ("Tp.prop") {atom}) {proposition})'
    beta = f'(prove "Whnf" ("tm.whnf" {application}) ~> ("wh" {proposition} ("sp.nil")))'
    witness, status = observe("megalodon-beta", "MegalodonKernel", beta).splitlines()
    assert '"WHNF-LAM-BETA"' in witness and '"TM-INST-DB-EQ"' in witness and status.startswith("(proof proved "), status
    assert observe("megalodon-beta-replay", "MegalodonKernel", beta, witness).startswith("(proof checked ")
    wrong = beta.replace(f'("wh" {proposition}', f'("wh" {atom}')
    assert observe("megalodon-wrong-beta", "MegalodonKernel", wrong).startswith("(proof refused ")
    print("The authored HOL, Megalodon and MM0 declarations lower 1:1. All four witnesses replay, including Megalodon's beta run.")


if __name__ == "__main__":
    main()
