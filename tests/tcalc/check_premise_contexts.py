#!/usr/bin/env python3
"""Replay premise evidence for opened binders and declared relation tuples."""

import argparse
import json
from pathlib import Path
import subprocess

from check_contextual_gslt import run
from check_declared_equations import Goal, lower_goal, write_goal


SCOPE = Goal("scoped", "ScopedPremises", "~>", '"InName"(^x."InValue"(^y."Want"(x,y)))',
             '"InName"(^u."InValue"(^v."Done"(u,v)))', 0, ("Request", "Return"), sort="State")
PROJECTION = Goal("projected", "ScopedPremises", SCOPE.relation, SCOPE.source, SCOPE.target,
                  0, ("ViaProjection", "ReadPair"), sort="State")
CCS = Goal("constant", "CCSRec", "~>", '"CCall"("CZ","CArgCons"(a,"CArgNil"))',
           '"CCall"("CS"("CZ"),"CArgNil")', 4, ("CallTau",))
RHO = Goal("allocate", "RhoWithNew", "~>", '"Config"("World0","PNew"(^x."POutput"(x,"PZero")))',
           '"Config"("WorldExtend"("World0",a),"POutput"(a,"PZero"))', 1, ("Allocate",), sort="Configuration")

BODY = ('"CZ"', '"CArgCons"(a,"CArgNil")', '"CSum"({"CTau"("CCall"("CS"("CZ"),"CArgNil")), "CAct"(a,"CNil")})')
EXTENSION = ('"CS"("CZ")', '"CArgNil"', '"CSum"({"CTau"("CNil")})')


def metta_list(items):
    result = "LNil"
    for item in reversed(items):
        result = f"(LCons {item} {result})"
    return result


def render_table(module, modules, path, name, types, tuples):
    module, library, output, label = map(json.dumps, (str(module), str(modules), str(path), name))
    signature = metta_list([f'(tbase {json.dumps(sort)})' for sort in types])
    data = metta_list([metta_list(list(map(json.dumps, row))) for row in tuples])
    return f'''!(let* (((gslt:language $lang)
                        (gslt:read-module-in by-sort {module} "" (LCons {library} LNil)))
                       ($free (LCons ("a" (tbase "Name")) LNil))
                       ($table (gslt:transform-relation-table $lang {label} {signature} $free {data}))
                       ($written (fs:write {output} $table)))
                  (table {label}))'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    modules = options.modules.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib"
    scoped = Path(__file__).with_name("scoped_premises.module").resolve(strict=True)
    goals = (SCOPE, PROJECTION, CCS, RHO)
    paths = {goal.name: work / f"{goal.name}.tcalc" for goal in goals}
    tables = {"body": work / "body-table.tcalc", "extended": work / "extended-table.tcalc",
              "empty": work / "empty-table.tcalc", "fresh": work / "fresh-table.tcalc",
              "enabled": work / "enabled-table.tcalc"}
    driver = work / "lower-metta.metta"
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    commands = [lower_goal(goal, modules, paths[goal.name], module_path=scoped if goal.module == SCOPE.module else None,
                           theory="Projected" if goal == PROJECTION else "")
                for goal in goals]
    for name, tuples in (("body", [BODY]), ("extended", [EXTENSION, BODY]), ("empty", [])):
        commands.append(render_table(modules / "CCSRec.module", modules, tables[name],
                                     "Body", ("Const", "Args", "Proc"), tuples))
    commands.append(render_table(modules / "RhoWithNew.module", modules, tables["fresh"],
                                 "FreshAtom", ("World", "Name"), [('"World0"', "a")]))
    commands.append(render_table(scoped, modules, tables["enabled"], "Enabled", (), [()]))
    driver.write_text("\n".join(imports + commands) + "\n")
    output = run(binary, driver).splitlines()
    assert [line for line in output if line.startswith("(lowered ")] == [
        f'(lowered "{goal.name}")' for goal in goals
    ], output
    assert [line for line in output if line.startswith("(table ")] == [
        '(table "Body")', '(table "Body")', '(table "Body")', '(table "FreshAtom")', '(table "Enabled")'
    ], output

    def prove(goal, name, table=""):
        declarations, statement = paths[goal.name].read_text().rstrip().rsplit("\n", 1)
        program = write_goal(work, name, f"{declarations}\n{table}", statement)
        result = run(binary, "--lang", "tcalc", "--profile", "budget=1000000", program).splitlines()
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (goal.name, result)
        assert all(f'"{label}" (at' in result[0] for label in goal.labels), result[0]
        replay = write_goal(work, f"{name}-replay", f"{declarations}\n{table}", statement, result[0])
        assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked "), goal.name
        return declarations, statement, result[0]

    enabled = tables["enabled"].read_text()
    declarations, statement, witness = prove(SCOPE, "scoped-positive", enabled)
    declarations += "\n" + enabled
    assert '(scope (sorts "Name" "Value") (lam (lam (step "State" ("Have" ^1 ^0)' in witness, witness
    assert '(fact "Enabled" (sorts) (tuple))' in witness, witness
    assert '\x00' not in witness
    wrong = write_goal(work, "scoped-wrong-sorts", declarations, statement,
                       witness.replace('(sorts "Name" "Value")', '(sorts "Value" "Name")'))
    assert run(binary, "--lang", "tcalc", wrong).startswith("(proof invalid-witness ")
    wrong = write_goal(work, "scoped-wrong-owner", declarations, statement,
                       witness.replace('("Have" ^1 ^0)', '("Have" ^0 ^1)'))
    assert run(binary, "--lang", "tcalc", wrong).startswith("(proof invalid-witness ")

    projection = '''(relation-step "Projection" (sorts "Value" "Name" "Name" "Value")
  (from "ProjectionRequest" "PairRequest" 1 0) (to "ProjectionReply" "PairReply" 3 2))'''
    declarations, statement, witness = prove(PROJECTION, "projected-positive", projection)
    assert '(step (sorts "ProjectionRequest" "ProjectionReply") ("PairRequest" ^1 ^0) ("PairReply" ^0 ^1)' in witness
    wrong = write_goal(work, "other-output-constructor", declarations + "\n" + projection.replace('"PairReply"', '"PairNone"'),
                       statement, witness)
    assert run(binary, "--lang", "tcalc", wrong).startswith("(proof invalid-witness ")

    body = tables["body"].read_text()
    declarations, statement, witness = prove(CCS, "body-positive", body)
    assert '(fact "Body" (sorts "Const" "Args" "Proc") (tuple' in witness, witness
    assert '("CAct" ((Free "Name") "a") ("CNil"))' in witness, witness
    for extension, verdict in (("extended", "checked"), ("empty", "invalid-witness")):
        replay = write_goal(work, f"body-{extension}-replay", f"{declarations}\n{tables[extension].read_text()}",
                            statement, witness)
        assert run(binary, "--lang", "tcalc", replay).startswith(f"(proof {verdict} "), extension
    empty = write_goal(work, "body-empty", f"{declarations}\n{tables['empty'].read_text()}", statement)
    assert run(binary, "--lang", "tcalc", empty).startswith("(proof refused ")
    assert run(binary, "--lang", "tcalc", paths[CCS.name]).startswith("(proof unfinished ")
    ill_formed = write_goal(work, "body-ill-formed",
                            declarations + '\n(relation-table "Body" (sorts "Const" "Args" "Proc") '
                            '(tuple ("CZ") ("CArgNil") ("CArgNil")))', statement)
    refused = subprocess.run([binary, "--lang", "tcalc", ill_formed], text=True, capture_output=True)
    assert refused.returncode != 0 and "tuple must be formed at its declared sorts" in refused.stderr

    _, _, witness = prove(RHO, "fresh-positive", tables["fresh"].read_text())
    assert '(fact "FreshAtom" (sorts "World" "Name") (tuple ("World0") ((Free "Name") "a")))' in witness, witness

    print("Premise replay preserves opened names, carrier selection and the declared relation environment.")


if __name__ == "__main__":
    main()
