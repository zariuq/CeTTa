#!/usr/bin/env python3
"""Check stock source declarations and their typed equalities in the authored logic."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess

from check_contextual_gslt import run
from guest_derivations import compile_source, execute, fold_table, forms, lexical
import lean_course


HERE = Path(__file__).parent.resolve()
THEOREMS = {
    "ICL03.imp_self": "Lam",
    "ICL03.imp_trans": "App",
    "L07.myId": "LevelOne",
    "IdentityAtNat": "ConstId",
    "SourceIrrel": "ProofIrrel",
    "SourceEta": "Eta",
    "SourceBeta": "Beta",
}
KERNEL = [
    *THEOREMS,
    "ICL03.and_comm",
    "ICL03.or_comm",
    "ICL03.not_not_intro",
    "ICL03.false_elim",
    "ICL03.exists_zero",
    "ICL03.exists_elim",
    "L07.myId_eq",
    "L07.addRec",
    "L07.addRec_zero",
    "SourceNumber",
    "SourceText",
]
BLOCKS = ["Nat", "Bool", "Eq", "And", "Or", "False", "Exists", "L07.Pair"]


def source(course):
    """The two anonymous rfl examples receive names in the export session."""
    conversion = (course / "14_proof_irrelevance_eta.lean").read_text()
    examples = []
    for prefix, name in (("(p : Prop)", "SourceIrrel"), ("(f : Nat", "SourceEta")):
        [line] = [s for s in conversion.splitlines() if s.startswith("example " + prefix)]
        examples.append("theorem " + name + line.removeprefix("example"))
    return "\n".join(
        [
            (HERE / "lean_terms.lean").read_text(),
            "#eval TransformReadback.KernelSource.before ["
            + ", ".join("`" + n for n in KERNEL + ["L07.Pair"])
            + "]",
            (course / "03_propositions.lean").read_text(),
            (course / "07_universes_recursors.lean").read_text(),
            "def IdentityAtNat : Nat := @id Nat Nat.zero",
            conversion,
            *examples,
            "theorem SourceBeta (p : Prop) (h : p) : (fun _ : p => h) h = h := rfl",
            "def SourceNumber : Nat := 37",
            'def SourceText : String := "α and x₁"',
            *(f"#eval TransformReadback.emit `{n} {str(n.startswith('Source')).lower()}" for n in THEOREMS),
            *(
                f"#eval TransformReadback.KernelSource.emit `{n} {str(n in THEOREMS and n.startswith('Source')).lower()}"
                for n in KERNEL
            ),
            *(f"#eval TransformReadback.KernelSource.block `{n}" for n in BLOCKS),
            "#eval TransformReadback.KernelSource.quotient",
            "#eval TransformReadback.KernelSource.controls",
            "#eval TransformReadback.KernelSource.imported [`String, `Char, `Char.ofNat, `List, `List.nil, `List.cons, `String.ofList]",
            "",
        ]
    )


def check_identifiers(binary, module, work):
    program = compile_source(binary, module, work)
    for label, x, y in (("Greek", "α", "x₁"), ("Primes", "x'", "v′"), ("Script", "_π", "𝔸")):
        for first in (x, y):
            term = f'("Lam" ({x}. ("Lam" ({y}. ("Pair" {first} {y})))))'
            if first == x:
                assert f'(rewrite "{label}" (at "Term" {term} ~> ("Ok")))' in program
            request = f'(prove "Term" {term} ~> ("Ok") (witness (rewrite "{label}" (at) ("Ok"))))'
            [verdict] = execute(binary, program, request, 200000)
            assert verdict.startswith("(proof checked " if first == x else "(proof invalid-witness ")


def compile_views(binary, module, work):
    """Read the very same declarations with checking and synthesis as input modes."""
    compiler = HERE.parents[1] / "lib/tcalc_gslt_transform.metta"
    driver = work / "lower.metta"
    lines = [f"!(import! &self {json.dumps(str(compiler))})"]
    paths = {}
    for inputs in ("0 1", "0 1 2"):
        path = work / f"view-{len(paths)}.tcalc"
        paths[inputs] = path
        lines.append(f"""!(case (gslt:compile-transform-observing {json.dumps(str(module))} ""
             (LCons {json.dumps(str(module.parent))} LNil) (("eq" ({inputs})) ("lookup" (0))))
           (((Compiled $rules $frames $text)
             (let $saved (fs:write {json.dumps(str(path))} $text) (compiled $rules $frames)))
            ($bad $bad)))""")
    driver.write_text("\n".join(lines) + "\n")
    answers = run(binary, driver).splitlines()
    assert answers == ["true", "(compiled 17 0)", "(compiled 17 0)"], answers
    synthesize, check = (path.read_text() for path in paths.values())
    assert check == synthesize.replace("(mode eq (in 0 1) (out 2)", "(mode eq (in 0 1 2) (out)")
    return synthesize, check


def normalized(term, names=()):
    """Translate a named binder to the index counted from the innermost binder."""
    if isinstance(term, str):
        return "^" + str(names.index(term)) if term in names else term
    if len(term) == 2 and isinstance(term[0], str) and term[0].endswith("."):
        return "lam", normalized(term[1], (term[0][:-1], *names))
    return tuple(normalized(child, names) for child in term)


def check_root(checked, claim):
    """Compare every argument in the replayed root with the original source."""
    [(tag, status, (mode, terms, sequent))] = forms(checked)
    assert (tag, status, mode, terms[0]) == ("judgment-proof", "checked", "shared", "terms")
    _, judgment, args, context = sequent
    assert (judgment, args[0], context) == ("0", "arguments", ("context",))
    [expected] = forms(claim)
    obtained = ("eq", *(fold_table(terms[1:], slot, lexical) for slot in args[1:]))
    assert obtained == normalized(expected), (obtained, normalized(expected))


def source_refusals(lean, build, course, work):
    cases = {
        "bad_quot_lift": ("Type mismatch", "SameLen xs ys"),
        "binder_capture_claim": ("Tactic `rfl` failed", "shift 1"),
        "empty_vec_head": ("Application type mismatch", "Vec.nil"),
        "failed_rfl": ("Not a definitional equality",),
        "illtyped_app": ("Application type mismatch", "Bool"),
        "missing_instance": ("failed to synthesize instance", "Foo String"),
        "nonexhaustive": ("Missing cases", "false"),
        "sorry": ("declaration uses",),
        "tactic_gap": ("Type mismatch", "Q"),
        "type_mismatch": ("Type mismatch", "Bool"),
    }
    assert {f.stem for f in course.glob("neg_*.lean")} == {"neg_" + label for label in cases}
    for label, marks in cases.items():
        file = course / f"neg_{label}.lean"
        result = subprocess.run(
            [lean, "--stdin"], input=file.read_text(), cwd=build, capture_output=True, text=True
        )
        details = result.stdout + result.stderr
        (work / f"neg_{label}.log").write_text(details)
        if result.returncode != 1 or not all(mark in details for mark in marks):
            raise ValueError(f"{label} did not reach its expected error: {details[:200]}")
    print(len(cases), "expected refusals from the stock Lean source checker")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--lean", default="lean")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument(
        "--curriculum", action="store_true", help="check the complete Lean chapter inventory"
    )
    selection.add_argument("--chapter", action="append", choices=[f"{i:02}" for i in range(1, 17)])
    parser.add_argument("--require-complete", action="store_true")
    options = parser.parse_args()
    binary, module, work = (
        options.cetta.resolve(strict=True),
        options.module.resolve(strict=True),
        options.work.resolve(),
    )
    project = module.parents[3]
    course = project / "MettaKernel/Curriculum/Lean"
    build = project / "lean/mettapedia"
    work.mkdir(parents=True, exist_ok=True)
    synthesize, check = compile_views(binary, module, work)
    check_identifiers(binary, module.parent.parent / "tools/IdentifierSpellings.module", work)
    lean = shutil.which(options.lean)
    if not lean or not (build / "lean-toolchain").is_file() or not course.is_dir():
        raise SystemExit("the source checker and the Lean curriculum are required")

    source_refusals(lean, build, course, work)
    checker = lean_course.Checker(binary, module.parent, work, lean, build)
    if options.curriculum or options.chapter:
        checker.chapters(course, options.chapter)
        return
    exports = checker.inventory("Propositions", source(course), [*KERNEL, *BLOCKS, "Quot"])
    claims = [json.loads(s.removeprefix("SOURCE ")) for s in exports if s.startswith("SOURCE ")]
    assert [record[0] for record in claims] == list(THEOREMS)
    assert [json.loads(s[5:])["label"] for s in exports if s.startswith("DECL ")] == KERNEL
    assert [json.loads(s[6:])["label"] for s in exports if s.startswith("BLOCK ")] == [*BLOCKS, "Quot"]
    count = 0
    for name, a, b, T in claims:
        if name == "L07.myId":
            assert "(α." in a and "(α." in T
        claim = f"(eq {a} {b} {T})"
        program, hints = synthesize, ""
        if name == "SourceIrrel":
            program = check
            hints = ' (suggest ("lean:zero") ("lean:succ" ("lean:zero")))'
        query = f"(derive {claim}{hints} (shared))"
        (work / f"{name}.tcalc").write_text(program + "\n" + query + "\n")
        result = execute(binary, program, query, 300000)
        assert result[-1] == "(queried eq answered)", (name, result[-1])
        proofs = [line for line in result if line.startswith("(derivation ")]
        assert proofs and len(proofs) == len(set(proofs)), (name, result[-1])
        labels = re.findall(r"^\(infer (\S+)", program, re.MULTILINE)
        wrong = f'(eq {a} {b} ("lean:sort" ("lean:zero")))'
        sizes = []
        used = set()
        for ordinal, proof in enumerate(proofs):
            [tree] = forms(proof)
            sizes.append(len(tree) - 2)
            for node in tree[2:]:
                if node[0] == "inference":
                    site = node[2]
                    if isinstance(site, tuple):
                        assert site[0] == "instance", node
                        site = site[1]
                    used.add(labels[int(site)])
            replay = f"(read-judgment {proof} (conclusion {claim}))"
            (work / f"{name}-replay-{ordinal}.tcalc").write_text(program + "\n" + replay + "\n")
            [checked] = execute(binary, program, replay, 300000)
            [changed] = execute(binary, program, f"(read-judgment {proof} (conclusion {wrong}))", 300000)
            assert changed == "(judgment-proof invalid)", (name, ordinal, changed)
            check_root(checked, claim)
            count += 1
        assert THEOREMS[name] in used, (name, used)
        print(name, sizes, "nodes per proof", "with level suggestions" if hints else "ordinary search")
    print(f"Checked {count} native derivations for {len(claims)} source claims and refused every changed type.")
    checker.check_inventory(KERNEL, [*BLOCKS, "Quot"])
    checker.dependencies()
    checker.bad_values()


if __name__ == "__main__":
    main()
