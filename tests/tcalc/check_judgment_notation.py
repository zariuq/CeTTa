#!/usr/bin/env python3
"""Compare scoped judgment notation with its explicit expansion in Transform."""

import argparse
import json
import re
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from guest_derivations import forms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("gslt", type=Path, help="directory containing examples and tools")
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    short = (args.gslt / "examples/BinderNotation.module").read_text()
    expanded = (args.gslt / "tools/BinderExpansion.module").read_text()
    eq = "eq ::= _ ≡ _ : _;"
    use = "Symm . x:Expr, y:Expr, A:Expr | "
    scoped = "fresh x:Expr with x ∈ A in { x ≡ x : A }, "
    explicit = "fresh x:Expr in {with lookup(x, A) in {eq(x, x, A)}}, "
    variants = {
        "short": short,
        "expanded": expanded,
        "quoted": short.replace("≡", '"has equal value"').replace("∈", '":::"'),
        "shadow": short.replace(use, use + scoped),
        "shadow_expanded": expanded.replace(use, use + explicit),
    }
    rejected = {
        "unbound": (short.replace(eq, ""), "undeclared judgment notation"),
        "wrong_shape": (short.replace(eq, "eq ::= _ ≡ _;"), "undeclared judgment notation"),
        "duplicate": (short.replace(eq, eq + " other ::= _ ≡ _ : _;"), "duplicate judgment notation"),
        "late": (short.replace(use, "compare ::= _ ≈ _; " + use), "judgment notation must precede"),
        "with_typo": (short.replace("x:Expr with", "x:Expr whith"), "an assumption premise begins"),
        "fresh_typo": (short.replace("fresh x:Expr", "fresch x:Expr"), "a binder premise begins"),
        "leak": (short.replace(use, "} Inferences { " + use), "undeclared judgment notation"),
        "arity": (short.replace(eq, "lookup ::= _ ≡ _ : _;"), "an inference call has the wrong number"),
    }
    cases = variants | {name: case for name, (case, _) in rejected.items()}
    assert len(set(cases.values())) == len(cases), "fixture mutation had no effect"
    lines = [f'!(import! &self {json.dumps(str(library))})']
    for name, text in cases.items():
        path = work / f"{name}.module"
        path.write_text(text)
        lines.append(compile_theory(path, "Typed", work / f"{name}.tcalc", firings=True))
    driver = work / "judgment-notation.metta"
    driver.write_text("\n".join(lines) + "\n")
    answers = run(binary, driver).splitlines()
    assert len(answers) == 1 + len(cases) and answers[0] == "true", answers
    programs = {}
    for name, answer in zip(cases, answers[1:]):
        if name in rejected:
            reason = rejected[name][1]
            if answer.startswith('(gslt:invalid "several clauses are invalid" '):
                # Each affected inference reports the same missing notation.
                problems = re.findall(r'\(LCons \("([^"]+)" ', answer)
                assert len(problems) >= 2 and all(msg.startswith(reason) for msg in problems), (name, answer)
            else:
                assert answer.startswith(f'(gslt:invalid "{reason}'), (name, answer)
        else:
            programs[name] = (work / f"{name}.tcalc").read_bytes()
            # The three source declarations share one entry and return
            # protocol, plus five operations for the lexical context.
            labels = [json.loads(row[1]) for row in forms(programs[name].decode()) if row[0] == "transform"]
            assert answer == '(compiled "Typed" 10 0)' and len(labels) == 10, (name, answer, labels)
            assert set(labels) == {"Var", "Symm", "Beta", "Enter", "Return", "Local_Here", "Local_There",
                                   "Local_Start_eq", "Local_Start_lookup", "Local_Given_lookup"}, (name, labels)
    assert programs["short"] == programs["expanded"] == programs["quoted"]
    assert programs["shadow"] == programs["shadow_expanded"] != programs["short"]
    print("Judgment notation passed for five compilations and eight refusals.")


if __name__ == "__main__":
    main()
