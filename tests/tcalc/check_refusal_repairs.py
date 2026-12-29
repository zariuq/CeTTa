#!/usr/bin/env python3
"""Pair each expected source refusal with a successful, minimally changed reading."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from direct_cases import REFUSALS


# Fix the invalid declaration in place. Keep the original module entry,
# even when there is also a separate, well-typed entry in the same file.
MODULE_CHANGES = {
    "control/refused_sort_mismatch": [('c:Ctx |- "g"', 'c:Prop |- "g"')],
    "gslt/AllOk": [('|- #0 ~>', '|- "Succ"("Zero"()) ~>')],
    "gslt/Chains": [('"App" . g:Term,', '"App" . g:Term -> Term,'),
                    ('"Invoke" . g:Term,', '"Invoke" . g:Term -> Term,'),
                    ('"Opaque" . g:Term,', '"Opaque" . g:Term -> Term,')],
    "gslt/refused_collection_equation": [('"store" xs : D;', '"store" xs : D ![wrapped];')],
    "gslt/refused_collection_rewrite": [('"store" xs : D;', '"store" xs : D ![wrapped];')],
    "gslt/refused_declared_binding": [('^x.P)) =', '^y.P)) =')],
    "gslt/refused_equation_untyped": [('"F"(#0)', '"F"("Zero"())')],
    "gslt/refused_exports": [('x:Elem', 'x:Proc')],
    "gslt/refused_ill_sorted": [('x:A, y:B', 'x:A, y:A')],
    "gslt/refused_import": [],  # supply the missing module beside its importer
    "gslt/refused_inductives": [(', f : A)', ', a : A)')],
    "gslt/refused_inductive_shadowing": [('Cons (Zero : Nat, a : A, xs : Vec A Zero) : Vec A (Succ Zero)',
                                          'Cons (n : Nat, a : A, xs : Vec A n) : Vec A (Succ n)')],
    "gslt/refused_not_instance": [('theory Processes(Others())', 'theory Processes(Names())')],
    "gslt/refused_rest_of_result": [(', ys:HashBag(T)', ''), ('{...ys}', '{"Zero"(), ...xs}')],
    "gslt/refused_rewrite_binder_scope": [('^z.p', '^x.p')],
    "gslt/refused_rewrite_binder_sort": [('^y."DataNu"(^x.p)', '^x."DataNu"(^y.p)')],
    "gslt/refused_two_instances": [(r'Processes(Names()) \/ Channels(Names())', r'let n = Names() in Processes(n) \/ Channels(n)')],
    "gslt/refused_unsorted_variable": [('"Bad" .', '"Bad" . x:T')],
}


CHANGES = {f"modules/{key}": edits for key, edits in MODULE_CHANGES.items()}
CHANGES["refused_inductive_cross_block_shadow"] = MODULE_CHANGES["gslt/refused_inductive_shadowing"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).parent.resolve()
    library = here.parents[1] / "lib/tcalc_gslt_transform.metta"
    (work / "Missing.module").write_text("Module Missing { Theory Supplied() { Types { Data; } } theory Supplied() }\n")
    assert CHANGES.keys() == REFUSALS.keys(), (CHANGES.keys() ^ REFUSALS.keys())
    commands = [f'!(import! &self {json.dumps(str(library))})']
    for key, edits in CHANGES.items():
        body = (here / f"{key}.module").read_text()
        for old, new in edits:
            assert old in body, (key, old)
            body = body.replace(old, new)
        source = work / f"{Path(key).name}.module"
        source.write_text(body)
        commands.append(compile_theory(source, "", source.with_suffix(".tcalc")))
    script = work / "controls.metta"
    script.write_text("\n".join(commands) + "\n")
    loaded, *answers = run(args.cetta.resolve(), "--lang", "petta", script).splitlines()
    assert loaded == "true" and len(answers) == len(CHANGES), answers
    failures = [(name, answer) for name, answer in zip(CHANGES, answers, strict=True)
                if not answer.startswith("(compiled ")]
    assert not failures, failures
    print(f"All {len(CHANGES)} corrected inputs compile at their original entry.")


if __name__ == "__main__":
    main()
