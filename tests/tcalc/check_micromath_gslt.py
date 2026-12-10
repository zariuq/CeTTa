#!/usr/bin/env python3
"""Run Micromath's authored rules through the contextual Transform interpreter."""

import argparse
import json
from pathlib import Path
import re

from check_contextual_gslt import run
from check_declared_equations import Goal, lower_goal, write_goal


def claims(*clauses):
    symbols = {'0': '"X"', '1': '"Y"', '2': 'sym_'}
    return '#{' + ','.join('"EQ"(' + ','.join(symbols[c] for c in clause) + ')' for clause in clauses) + '}'


FIRST = claims("0001", "0101")
FIRST_MORE = claims("0001", "0101", "0000")
SECOND = claims("0000", "0011", "0101")
SECOND_MORE = claims("0000", "0011", "0101", "0001")
WORLD = '''
(relation-table "InScope" (sorts "MmWorld" "MmSymbol") (tuple ("World0") ("X")) (tuple ("World0") ("Y")))
(relation-table "FreshSymbol" (sorts "MmWorld" "MmSymbol") (tuple ("World0") ((Free "MmSymbol") "sym_")))
'''
MEMBERS = '(collection-members "collection-member" (sorts (HashSet "MmClaim") "MmClaim"))\n'


def step(name, source, target, label, sort="MmStore"):
    return Goal(name, "MicromathKernel", "~>", source, target, 0, (label,) if label else (), sort=sort)


GOALS = (
    step("first", '"AdmitProj1"("X","Y",#{})', claims("0001"), "Proj1Rule"),
    step("second", '"AdmitProj2"("X","Y",#{})', claims("1101"), "Proj2Rule"),
    step("refl", '"AdmitRefl"("X",#{})', claims("0001"), "ReflRule"),
    step("sub1", FIRST, FIRST_MORE, "Sub1"),
    step("sub2", SECOND, SECOND_MORE, "Sub2"),
    step("opaque", '"AdmitOpaque"("World0",#{})', '"Config"("WorldOpaque"("World0",sym_),#{})',
         "OpaqueRule", "MmConfig"),
    step("define", '"AdmitDefine"("X","X","Y","World0",#{})',
         f'"Config"("WorldDefine"("World0",sym_,"X","X","Y"),{claims("2001")})', "DefineRule", "MmConfig"),
    step("define-as", '"AdmitDefineAs"(sym_,"X","X","Y","World0",#{})',
         f'"Config"("WorldDefine"("World0",sym_,"X","X","Y"),{claims("2001")})', "DefineAsRule", "MmConfig"),
    step("config", f'"Config"("World0",{FIRST})', f'"Config"("World0",{FIRST_MORE})', "Sub1", "MmConfig"),
    step("empty", '#{}', FIRST_MORE, ""),
    step("old-symbol", '"AdmitDefineAs"("X","X","X","Y","World0",#{})',
         f'"Config"("WorldDefine"("World0","X","X","X","Y"),{claims("0001")})', "", "MmConfig"),
    step("out-of-scope", '"AdmitDefine"(sym_,"X","Y","World0",#{})',
         f'"Config"("WorldDefine"("World0",sym_,sym_,"X","Y"),{claims("2201")})', "", "MmConfig"),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    module = options.module.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib"
    paths = {goal.name: work / f"{goal.name}.tcalc" for goal in GOALS}
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    driver = work / "lower-micromath.metta"
    driver.write_text("\n".join(imports + [
        lower_goal(goal, module.parent, paths[goal.name], module_path=module,
                   free='(LCons ("sym_" (tbase "MmSymbol")) LNil)')
        for goal in GOALS
    ]) + "\n")
    output = run(binary, driver).splitlines()
    assert [line for line in output if line.startswith("(lowered ")] == [
        f'(lowered "{goal.name}")' for goal in GOALS
    ], output

    def observe(path):
        return run(binary, "--lang", "tcalc", path)

    witnesses = {}
    for goal in GOALS:
        declarations, statement = paths[goal.name].read_text().rstrip().rsplit("\n", 1)
        assert declarations.count("(rewrite ") == 8 and declarations.count('(context "Config" 1)') == 1
        program = declarations + WORLD
        path = write_goal(work, f"{goal.name}-with-members", program + MEMBERS, statement)
        result = observe(path).splitlines()
        if not goal.labels:
            assert len(result) == 1 and result[0].startswith("(proof refused "), (goal.name, result)
            continue
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (goal.name, result)
        assert f'"{goal.labels[0]}" (at' in result[0], result[0]
        replay = write_goal(work, f"{goal.name}-replay", program + MEMBERS, statement, result[0])
        assert observe(replay).startswith("(proof checked "), (goal.name, result[0])
        witnesses[goal.name] = (program, statement, result[0])

    assert '(rewrite "Sub1" (at 1)' in witnesses["config"][2]
    for name in ("sub1", "sub2", "config"):
        assert witnesses[name][2].count("(member-proof ") == 4
    program, statement, proof = witnesses["sub1"]
    bad = re.sub(r"\(member-proof \d+\)", "(member-proof 2)", proof, count=1)
    altered = write_goal(work, "wrong-member", program + MEMBERS, statement, bad)
    assert observe(altered).startswith("(proof invalid-witness ")
    other = re.sub(r"\(member-proof ([01])\)", lambda match: f"(member-proof {1 - int(match[1])})", proof, count=1)
    altered = write_goal(work, "different-member", program + MEMBERS, statement, other)
    assert observe(altered).startswith("(proof invalid-witness ")
    absent = write_goal(work, "missing-interpretation", program, statement)
    assert observe(absent).startswith("(proof unfinished ")
    wrong_provider = write_goal(work, "different-interpretation", program + MEMBERS.replace("collection-members", "relation-table"),
                                statement, proof)
    assert observe(wrong_provider).startswith("(proof invalid-witness ")

    print("The nine authored Micromath rules run as eight rewrites and one typed frame. All nine witnesses replay.")


if __name__ == "__main__":
    main()
