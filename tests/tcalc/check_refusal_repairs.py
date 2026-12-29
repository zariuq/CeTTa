#!/usr/bin/env python3
"""Pair each expected source diagnostic with a successful, minimally changed reading."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from direct_cases import INVALID_CASES


# Fix the invalid declaration in place. Keep the original module entry,
# even when there is also a separate, well-typed entry in the same file.
CHANGES = {
    "control/refused_sort_mismatch": [('c:Ctx |- "g"', 'c:Prop |- "g"')],
    "gslt/AllOk": [('|- #0 ~>', '|- "Succ"("Zero"()) ~>')],
    "gslt/Chains": [('"App" . g:Term,', '"App" . g:Term -> Term,'),
                    ('ObjectApp(g:Term,', 'ObjectApp(g:Term -> Term,'),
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

# Each shorthand negative is a named theory in a file with positive
# controls. Keep the same selector and change just its offending row.
SHORT = {
    "BinderInCall": ("value((Var w))", "value((Var (N)))"),
    "BinderInBoth": ("value((Var w))", "value((Var (N)))"),
    "RestBelow": ("R:", "R(r:HashBag(Term)):"),
    "AskedOutside": ("R:", "R(t:Term):"),
    "StepOutside": ("R:", "R(t:Term):"),
    "EqualOutside": ("R:", "R(t:Term):"),
    "OtherBinder": ("(Var x)", "(Var a)"),
    "TwoSorts": ("then value(a)", "then value((Var a))"),
    "NoSort": ("R:", "R(f:Term -> Term, a:Term, b:Term):"),
    "NameAndBinder": ("^x.t", "^y.t"),
    "NoSuchSign": ("s ∈ t", "s ≡ t"),
    "TwoAlike": ("same(Term, Term) ::= _ ≡ _", "same(Term, Term) ::= _ ∈ _"),
    "MentionedW": ("eval(p, q)", "eval(W, p, q)"),
    "TwoChanges": ("step(p, q), step(q, r) then step(p, r)",
                   "step(W, p, V, q), step(V, q, U, r) then step(W, p, U, r)"),
    "ReadLater": ("step(p, q), eval(q, r) then step(p, r)",
                  "step(W, p, V, q), eval(V, q, r) then step(W, p, V, r)"),
    "ChangeLost": ("then eval(p, q)", "then step(p, q)"),
    "NothingHandsOn": ("eval(p, q)", "eval((Void), p, q)"),
    "InARewrite": ("eval(p, q)", "eval((Void), p, q)"),
    "NoSuchPart": ("context 2", "context 1"),
    "NoSuchWord": ("congruent", "context"),
    "NotWritten": ("^x.P", "^x:P.P"),
    "NotListed": ("F(a)", "F(a,b)"),
    "NoLists": ("lists", 'Cons . P ::= P "::" P; lists'),
    "NoLaws": (" ![flatten]", ""),
}
WORDS = {
    "Mentioned": ("if p → q", "if W ⊢ p → q"),
    "Outside": ("?k[v]", "?k[u]"),
}
EXTRA = {
    "short_forms": SHORT,
    "short_forms_in_words": WORDS,
    "refused_inductive_cross_block_shadow": {"Vecs": CHANGES["gslt/refused_inductive_shadowing"][0]},
}


def repair_selectors(here, folder):
    """Keep naming, dependencies and the default entry of each original file."""
    for stem, edits in EXTRA.items():
        lines = (here / f"{stem}.module").read_text().splitlines(keepends=True)
        for key, (old, new) in edits.items():
            if stem == "refused_inductive_cross_block_shadow":
                places = [i for i, line in enumerate(lines) if old in line]
            else:
                places = [i for i, line in enumerate(lines) if line.lstrip().startswith(f"Theory {key} {{")]
            assert len(places) == 1 and lines[places[0]].count(old) == 1, (stem, key)
            lines[places[0]] = lines[places[0]].replace(old, new)
        path = folder / f"{stem}.module"
        path.write_text("".join(lines))
        yield stem, path, set(edits)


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
    assert CHANGES.keys() == INVALID_CASES.keys(), (CHANGES.keys() ^ INVALID_CASES.keys())
    commands = [f'!(import! &self {json.dumps(str(library))})']
    labels = list(CHANGES)
    for key, edits in CHANGES.items():
        body = (here / "modules" / f"{key}.module").read_text()
        for old, new in edits:
            assert old in body, (key, old)
            body = body.replace(old, new)
        source = work / f"{Path(key).name}.module"
        source.write_text(body)
        commands.append(compile_theory(source, "", source.with_suffix(".tcalc")))
    for stem, source, selectors in repair_selectors(here, work):
        for selector in sorted(selectors):
            labels.append(f"{stem}.{selector}")
            commands.append(compile_theory(source, selector, work / f"{stem}-{selector}.tcalc"))
    script = work / "controls.metta"
    script.write_text("\n".join(commands) + "\n")
    loaded, *answers = run(args.cetta.resolve(), "--lang", "petta", script).splitlines()
    assert loaded == "true" and len(answers) == len(labels), answers
    failures = [(name, answer) for name, answer in zip(labels, answers, strict=True)
                if not answer.startswith("(compiled ")]
    assert not failures, failures
    print(f"All {len(labels)} corrected inputs compile at their original selectors.")


if __name__ == "__main__":
    main()
