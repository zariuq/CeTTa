#!/usr/bin/env python3
"""Replay Lean kernel expressions in the authored typed judgment and back in Lean."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess

from check_contextual_gslt import run
from guest_derivations import compile_source, execute, forms
import lean_declarations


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


RETURN = """import Lean
open Lean
private def checkReturned (n : Name) (a b T : Expr) (diagonal : Bool) : CoreM Unit := do
  let env ← getEnv
  let .ok (.sort u) := Kernel.check env {} T | throwError "ill-formed type"
  for term in [a, b] do
    let .ok actual := Kernel.check env {} term | throwError "ill-typed term"
    let .ok true := Kernel.isDefEq env {} actual T | throwError "wrong type"
    let .ok false := Kernel.isDefEq env {} actual (mkSort .zero)
      | throwError "changed type survived"
  let .ok true := Kernel.isDefEq env {} a b | throwError "wrong equality"
  let type := if diagonal then T else mkApp3 (mkConst ``Eq [u]) T a b
  let value := if diagonal then a else mkApp2 (mkConst ``Eq.refl [u]) T a
  if diagonal && !u.isZero then
    addDecl (.defnDecl {name := n, type, value, levelParams := [], hints := .abbrev, safety := .safe})
  else
    addDecl (.thmDecl {name := n, type, value, levelParams := []})
"""


def readback(checked, index):
    """Decode only the replayed root, keeping subterms shared in kernel code."""
    [(tag, status, (mode, terms, sequent))] = forms(checked)
    assert (tag, status, mode, terms[0]) == ("judgment-proof", "checked", "shared", "terms")
    _, judgment, args, context = sequent
    assert (judgment, args[0], context) == ("0", "arguments", ("context",))
    left, right, typ = args[1:]
    lines = ["run_cmd Elab.Command.liftCoreM do"]
    for i, t in enumerate(terms[1:], 1):
        if isinstance(t, str):
            # A symbol in the table names its enclosing constructor.
            continue
        if t[0] == "bound":
            expr = f"mkBVar {int(t[1])}"
        elif t[0] == "lam":
            # The binder belongs to its enclosing Pi or lambda.
            continue
        elif t[:2] == ("app", '"Vec"'):
            assert len(t) == 3 and terms[int(t[2])] == '"Level"'
            continue
        else:
            assert t[:2] == ("app", '"@tuple"')
            head = terms[int(t[2])]
            operands = [int(x) for x in t[3:]]
            if head == '"lean:zero"':
                assert not operands
                expr = "Level.zero"
            elif head == '"lean:succ"':
                [level] = operands
                expr = f"Level.succ e{level}"
            elif head == '"lean:sort"':
                [level] = operands
                expr = f"mkSort e{level}"
            elif head == '"lean:app"':
                f, x = operands
                expr = f"mkApp e{f} e{x}"
            elif head in ('"lean:lam"', '"lean:pi"'):
                domain, body = operands
                lam, value = terms[body]
                assert lam == "lam"
                op = "mkLambda" if head == '"lean:lam"' else "mkForall"
                expr = f"{op} `x{i} .default e{domain} e{int(value)}"
            elif head == '"lean:const"':
                name, levels = operands
                assert terms[levels][:2] == ("app", '"@tuple"')
                assert terms[int(terms[levels][2])][:2] == ("app", '"Vec"')
                instances = ", ".join(f"e{int(slot)}" for slot in terms[levels][3:])
                expr = f"mkConst e{name} [{instances}]"
            elif head == '"lean:anonymous"':
                assert not operands
                expr = "Name.anonymous"
            elif head == '"lean:str"':
                base, part = operands
                assert terms[part][:2] == ("app", '"@tuple"') and len(terms[part]) == 3
                word = terms[int(terms[part][2])]
                assert word in ('"Nat"', '"zero"', '"id"')
                expr = f"Name.str e{base} {word}"
            elif head in ('"Nat"', '"zero"', '"id"') or isinstance(head, tuple):
                # The string component and the level vector are read by their users.
                continue
            else:
                raise ValueError(f"unhandled kernel expression {t}")
        lines.append(f"  let e{i} := {expr}")
    n = f"returned{index}"
    lines.append(f"  checkReturned `{n} e{int(left)} e{int(right)} e{int(typ)} {str(left == right).lower()}")
    lines.append(f"#print axioms {n}")
    return "\n".join(lines) + "\n"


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
    parser.add_argument(
        "--search-budget",
        type=int,
        default=1900000,
        help="Transform work for proposing a chapter declaration",
    )
    parser.add_argument(
        "--kernel-fuel", type=int, default=32, help="the chapter checker's declared recursion fuel"
    )
    parser.add_argument("--require-complete", action="store_true")
    parser.add_argument("--certify-arithmetic", type=Path, help="directory for checked operation families")
    parser.add_argument("--operation", action="append", help="requested natural operation, default add")
    parser.add_argument(
        "--typed-derivations",
        action="store_true",
        help="try a checked typed declaration when the bounded algorithm runs out",
    )
    parser.add_argument(
        "--typed-proposals", type=Path, help="directory of per-chapter typed receipts to recheck"
    )
    options = parser.parse_args()
    certificates = options.certify_arithmetic
    if options.operation and not certificates:
        parser.error("--operation requires --certify-arithmetic")
    inventory = (
        options.curriculum
        or options.chapter
        or certificates
        or options.typed_derivations
        or options.typed_proposals
    )
    if options.typed_proposals and not options.typed_proposals.is_dir():
        parser.error("--typed-proposals must name an existing directory")
    if options.search_budget < 1:
        parser.error("--search-budget must be positive")
    if options.kernel_fuel < 0:
        parser.error("--kernel-fuel must be a natural number")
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
        print("SKIP stock Lean, need Lean and the curriculum tree")
        if options.require_complete or inventory:
            raise SystemExit(1)
        return

    def stock(label, code):
        (work / f"{label}.lean").write_text(code)
        p = subprocess.run([lean, "--stdin"], input=code, cwd=build, capture_output=True, text=True)
        if p.returncode:
            raise ValueError((p.stdout + p.stderr)[-2000:])
        return p.stdout.splitlines()

    source_refusals(lean, build, course, work)
    if inventory:
        import lean_course

        lean_course.run(
            binary,
            module.with_name("LeanKernel.module"),
            course,
            stock,
            work / "course",
            options.search_budget,
            options.chapter,
            options.kernel_fuel,
            certificates,
            options.typed_derivations,
            options.operation,
            options.typed_proposals,
        )
        return
    exports = stock("source", source(course))
    claims = [json.loads(s.removeprefix("SOURCE ")) for s in exports if s.startswith("SOURCE ")]
    assert [record[0] for record in claims] == list(THEOREMS)
    assert [json.loads(s[5:])["label"] for s in exports if s.startswith("DECL ")] == KERNEL
    assert [json.loads(s[6:])["label"] for s in exports if s.startswith("BLOCK ")] == [*BLOCKS, "Quot"]
    returned = RETURN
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
            returned += readback(checked, count)
            count += 1
        assert THEOREMS[name] in used, (name, used)
        print(name, sizes, "nodes per proof", "with level suggestions" if hints else "ordinary search")
    verdict = stock("returned", returned)
    for i in range(count):
        assert f"'returned{i}' does not depend on any axioms" in verdict, verdict
    print(f"Stock Lean checked {count} returned terms for {len(claims)} claims and refused every changed type.")
    lean_declarations.replay(
        binary,
        module.with_name("LeanKernel.module"),
        exports,
        stock,
        work / "kernel",
        typed=options.require_complete,
    )


if __name__ == "__main__":
    main()
