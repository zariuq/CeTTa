#!/usr/bin/env python3
"""A shared origin contributes once. Two independent rules keep distinct citations."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_declared_equations import write_goal


def check_citations(binary, work, declarations, names, claims):
    """Both origins are observable in proofs even when the source labels coincide."""
    def execute(key, claim, witness=None):
        path = write_goal(work, key, declarations, claim, witness)
        return run(binary, "--lang", "tcalc", path).splitlines()

    seen = set()
    for target, claim in claims.items():
        witness, result = execute(target, claim)
        assert result.startswith("(proof proved "), result
        [used] = [name for name in names if f'(rewrite "{name}" ' in witness]
        seen.add(used)
        [other] = set(names) - {used}
        [checked] = execute(target + "-replay", claim, witness)
        [refused] = execute(target + "-swapped", claim, witness.replace(used, other))
        assert checked.startswith("(proof checked "), checked
        assert refused.startswith("(proof invalid-witness "), refused
    assert seen == set(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary, work = options.cetta.resolve(strict=True), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).with_name("rule_origins.module").resolve(strict=True)
    compiler = source.parents[2] / "lib/tcalc_gslt_transform.metta"
    program = work / "together.tcalc"
    driver = work / "join.metta"
    driver.write_text(f'''!(import! &self {json.dumps(str(compiler))})
{compile_theory(source, "", program)}
!(gslt:compile-transform {json.dumps(str(source))} "Ambiguous" LNil)
''')
    imported, compiled, duplicate = run(binary, driver).splitlines()
    assert imported == "true" and compiled == '(compiled "" 3 0)', compiled
    assert duplicate.startswith('(gslt:refused "a join of declarations that collide" (collision (lbl rewrite "Pick@'), duplicate
    declarations = program.read_text()
    assert declarations.count('(rewrite "@Shared" ') == 1
    names = re.findall(r'^\(rewrite "(@@Pick@\d+:rewrite)"', declarations, re.M)
    assert len(set(names)) == len(names) == 2, declarations

    path = write_goal(work, "choices", declarations, '(successors "Term" ("A"))')
    *answers, status = run(binary, "--lang", "tcalc", path).splitlines()
    assert status.startswith("(successors complete "), status
    assert len(answers) == 2, answers
    assert {answer.split()[1] for answer in answers} == {'("B")', '("C")'}, answers

    claims = {target: f'(prove "Term" ("A") ~> ("{target}"))' for target in ("B", "C")}
    check_citations(binary, work, declarations, names, claims)

    # Type-checking the parameter of Interface constructs two private
    # instances. Only the applications in Together may assign origins.
    text = source.read_text()
    fields = text[text.index("  Theory Base()"):text.index("    Rewrites")]
    interface = fields.replace("Theory Base", "Theory Shape") + "  }\n  Theory Interface(s:Shape) { s }\n"
    through = work / "interface.module"
    through.write_text(text.replace("  Theory Left(base:Base)", interface + "  Theory Left(base:Interface)"))
    checked = work / "through-interface.tcalc"
    driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n{compile_theory(through, "", checked)}\n')
    assert run(binary, driver).splitlines() == ["true", compiled]
    assert checked.read_text() == declarations
    print("Both choices replay, a swapped citation fails, and shared declarations occur once.")


if __name__ == "__main__":
    main()
