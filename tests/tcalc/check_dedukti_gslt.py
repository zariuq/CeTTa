#!/usr/bin/env python3
"""Check Dedukti documents and replay the proof of every accepted document."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from guest_derivations import forms, term_table


HERE = Path(__file__).parent.resolve()
COMPILER = HERE.parents[1] / "lib/tcalc_gslt_transform.metta"


def compile_kernel(binary, source, work):
    driver = work / "compile.metta"
    target = work / "DeduktiKernel.tcalc"
    driver.write_text(
        f"!(import! &self {json.dumps(str(COMPILER))})\n" + compile_theory(source, "Kernel", target) + "\n"
    )
    output = run(binary, driver).splitlines()
    labels = []
    for field in ("Rewrites", "Inferences"):
        section = source.read_text().split(f"{field} {{", 1)[1].split("\n    }", 1)[0]
        labels.extend(re.findall(r"^      (\w+) \.", section, re.MULTILINE))
    if output != ["true", f'(compiled "Kernel" {len(labels)} 0)']:
        raise RuntimeError(output)
    program = target.read_text()
    actual = re.findall(r'^\((?:infer|rewrite) "?(\w+)"? ', program, re.MULTILINE)
    assert Counter(actual) == Counter(labels), (
        Counter(labels) - Counter(actual),
        Counter(actual) - Counter(labels),
    )
    print(f"{len(labels)} authored rules, {len(actual)} rules in plain Transform.")
    return program


def execute(binary, program, query, budget=20000000):
    p = subprocess.run(
        [binary, "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"],
        input=program + "\n" + query + "\n",
        text=True,
        capture_output=True,
    )
    if p.returncode:
        raise RuntimeError(f"Transform request failed: {p.stderr[:500]}")
    return p.stdout.splitlines()


def check_document(binary, program, label, document, expect, budget=20000000):
    trace = execute(binary, program, f"(derive (accepted {document}) (shared))", budget)
    target = "(queried accepted answered)" if expect else "(queried accepted refused)"
    if trace[-1:] != [target]:
        raise AssertionError((label, target, str(trace[-1:])[:200]))
    if not expect:
        assert len(trace) == 1, (label, trace[0][:150])
        return
    [receipt] = [line for line in trace if line.startswith("(derivation (terms ")]
    conclusion = f"(conclusion (accepted {document}))"
    checked = execute(binary, program, f"(read-judgment {receipt} {conclusion})", budget)
    if len(checked) != 1 or not checked[0].startswith("(judgment-proof checked (shared "):
        raise ValueError(f"{label} replay returned {checked[0][:160] if checked else 'no result'}")
    count = receipt.count("(inference ") + receipt.count("(computed ") + receipt.count("(assumption ")
    assert trace[0] == f"(answer accepted (root {count}))", (label, trace[0][:140])
    print(f"{label} checked, {count} proof nodes, {len(receipt.encode())} receipt bytes")
    return returned_document(checked[0], document)


def names_from_source(original, checked, bound=()):
    """Restore only the spelling of binders. Variable owners come from the checked root."""
    if isinstance(checked, str):
        if checked.startswith("^"):
            return bound[int(checked[1:])]
        return checked
    if checked[0] == "lam":
        assert original[0].endswith(".")
        return original[0], names_from_source(original[1], checked[1], (original[0][:-1], *bound))
    return tuple(names_from_source(x, y, bound) for x, y in zip(original, checked, strict=True))


def returned_document(checked, original):
    [(_, _, (mode, terms, root))] = forms(checked)
    assert mode == "shared" and root[4] == ("context",)
    values = term_table(terms[1:])
    head, doc = values[int(root[2])]
    assert head == "arguments" and values[int(root[3])] == "arguments"
    [written] = forms(original)
    restored = names_from_source(written, doc)
    assert restored == written
    return restored


def write_module(document, name):
    def identifier(value):
        assert isinstance(value, str) and value.startswith('"')
        return json.loads(value)

    def qualified(key):
        _, module, local = key
        prior, symbol = identifier(module), identifier(local)
        return symbol if prior == name else f"{prior}.{symbol}"

    def term(t):
        if isinstance(t, str):
            return t
        op, *args = t
        if op == '"Srt"':
            return json.loads(args[0][0])
        if op == '"Const"':
            return qualified(args[0])
        if op == '"PVar"':
            return identifier(args[0])
        if op == '"App"':
            return f"({term(args[0])} {term(args[1])})"
        if op in ('"Lam"', '"Pi"', '"ULam"', '"PatLam"'):
            binder, body = args[-1]
            domain = " : " + term(args[0]) if len(args) == 2 else ""
            arrow = "->" if op == '"Pi"' else "=>"
            return f"({binder[:-1]}{domain} {arrow} {term(body)})"
        raise ValueError(f"unreadable term {op}")

    def command(cmd):
        op, *args = cmd
        if op == '"Register"':
            return None
        if op == '"Import"':
            return f"#REQUIRE {identifier(args[0])}."
        if op in ('"Declare"', '"Define"'):
            key, status, access, A, *body = args
            local = "private " if access == ('"Private"',) else ""
            kind = {'"Static"': "", '"Definable"': "def ", '"Opaque"': "thm ", '"Injective"': "injective "}[
                status[0]
            ]
            # "private" already declares a definable symbol.
            prefix = local + ("" if local and kind == "def " else kind) + identifier(key)
            if op == '"Declare"':
                return f"{prefix} : {term(A)}."
            annotation = f" : {term(A[1])}" if A[0] == '"Some"' else ""
            return f"{prefix}{annotation} := {term(body[0])}."
        if op == '"AssertType"':
            return f"#ASSERT {term(args[0])} : {term(args[1])}."
        if op == '"AssertEquality"':
            keyword = "#ASSERT" if args[2] == ('"Yes"',) else "#ASSERTNOT"
            return f"{keyword} {term(args[0])} == {term(args[1])}."
        if op == '"InferType"':
            return f"#INFER {term(args[0])}."
        if op != '"RuleGroup"':
            raise ValueError(f"unreadable command {op}")
        rules = args[0]
        block = []
        while rules[0] == '"MoreRules"':
            _, (_, annotations, key, operands, rhs), rules = rules
            context = []
            while annotations[0] == '"Annotate"':
                _, x, A, annotations = annotations
                ty = f" : {term(A[1])}" if A[0] == '"Some"' else ""
                context.append(identifier(x) + ty)
            lhs = qualified(key)
            while operands[0] == '"Cons"':
                _, operand, operands = operands
                lhs += " " + term(operand)
            block.append(f"[{', '.join(reversed(context))}] {lhs} --> {term(rhs)}")
        return "\n".join(block) + "."

    lines = []
    while document[0] == '"Then"':
        _, document, module, current = document
        if identifier(module) == name and (line := command(current)) is not None:
            lines.append(line)
    assert document[0] == '"Begin"'
    return "\n".join(reversed(lines)) + "\n"


def direct_controls(binary, program):
    def name(x):
        return json.dumps(x)

    home = name("Main")
    ty = '("Srt" ("Type"))'
    decl = f'("Declare" {name("A")} ("Static") ("Public") {ty})'
    base = f'("Then" ("Begin" ("LF")) {home} {decl})'
    check_document(binary, program, "declare", base, True)
    check_document(binary, program, "duplicate", f'("Then" {base} {home} {decl})', False)
    check_document(
        binary, program, "missing import", f'("Then" {base} {home} ("Import" {name("Lib")}))', False
    )

    # A name changes its meaning only at its source occurrence. Replacing
    # a bound name by a constant is visible to the reduction.
    a = f'("Const" ("KeyOf" {home} {name("A")}))'
    x = f'("Const" ("KeyOf" {home} {name("x")}))'
    redex = f'("App" ("Lam" {a} (x. ("ULam" (y. x)))) {x})'
    claim = f'(beta {redex} ("ULam" (y. {x})))'
    proof = execute(binary, program, f"(derive {claim} (shared))")
    assert proof[-1] == "(queried beta answered)" and '"Beta"' in proof[1], proof[-1]
    wrong = f'(beta {redex} ("ULam" (y. y)))'
    assert execute(binary, program, f"(read-judgment {proof[1]} (conclusion {wrong}))") == [
        "(judgment-proof invalid)"
    ]

    # Overlapping rewrite laws expose two reducts. The head evaluation
    # judgment follows the first matching law in the same declaration.
    key = f'("KeyOf" {home} {name("f")})'
    pv = f'("PVar" {name("u")})'

    def law(rhs):
        return f'("Rewrite" ("NoAnnotations") {key} ("Cons" {pv} ("Nil")) {rhs})'

    rules = f'("MoreRules" {law(pv)} ("MoreRules" {law(x)} ("NoRules")))'
    y = f'("Const" ("KeyOf" {home} {name("y")}))'
    signature = '("EmptySignature")'
    for k, status, typ, rs in (
        (f'("KeyOf" {home} {name("A")})', "Static", ty, '("NoRules")'),
        (f'("KeyOf" {home} {name("x")})', "Static", a, '("NoRules")'),
        (f'("KeyOf" {home} {name("y")})', "Static", a, '("NoRules")'),
        (key, "Definable", f'("Pi" {a} (t. {a}))', rules),
    ):
        signature = f'("Extend" {k} ("Declared" ("{status}") ("Public") {typ} ("None") {rs}) {signature})'
    env = f'("Here" ("LF") {home} {signature})'
    term = f'("App" ("Const" {key}) {y})'
    for relation, expected in (("contract", {x, y}), ("weak", {y})):
        replies = execute(binary, program, f"(query {relation} {env} {term})")
        got = [
            line.split("(arguments ", 1)[1].split(") (evidence ", 1)[0]
            for line in replies
            if line.startswith("(answer ")
        ]
        assert set(got) == expected and len(got) == len(expected), (relation, got)
        for value in expected:
            claim = f"({relation} {env} {term} {value})"
            proof = execute(binary, program, f"(derive {claim} (shared))")
            assert proof[-1] == f"(queried {relation} answered)", proof[-1]
            [result] = execute(binary, program, f"(read-judgment {proof[1]} (conclusion {claim}))")
            assert result.startswith("(judgment-proof checked "), result[:150]


def samples():
    prelude = "nat : Type.\nz : nat.\ns : nat -> nat.\n"
    use = prelude + "def use : (nat -> nat) -> nat.\n"
    constant = use + "[f] use (x => f) --> f.\n"
    yield "constant-value", "LF", True, constant + "#ASSERT use (x : nat => z) == z."
    yield "constant-miss", "LF", True, constant + "#ASSERTNOT use (x : nat => x) == z."
    reduced = "use (x : nat => (y : nat => z) x) == z."
    yield "constant-beta", "LF", True, constant + "#ASSERT " + reduced
    yield "constant-beta-negative", "LF", False, constant + "#ASSERTNOT " + reduced
    yield (
        "later-match",
        "LF",
        True,
        use + ("[f] use (x => f) --> f\n[g] use g --> s z.\n#ASSERT use (x : nat => x) == s z."),
    )
    fibers = prelude + "V : nat -> Type.\nv : n:nat -> V n.\n"
    yield (
        "dependent-pattern",
        "LF",
        True,
        fibers
        + (
            "def first : (n:nat -> V n) -> V z.\n[f] first (x => f x) --> f z.\n"
            "#ASSERT first (x : nat => v x) == v z."
        ),
    )
    yield (
        "dependent-reorder",
        "LF",
        False,
        fibers + ("def outer : (x:nat -> V x -> nat) -> nat.\n[f] outer (x => y => f y x) --> z."),
    )
    repeated = prelude + "def both : (nat -> nat) -> (nat -> nat) -> nat.\n"
    yield "arity-disagreement", "LF", False, repeated + "[f] both f (x => f x) --> f z."
    repeated += "[f] both (x => f x) (y => f y) --> f z.\n"
    yield "repeated-positive", "LF", True, repeated + "#ASSERT both (x:nat => s x) (y:nat => s y) == s z."
    yield "repeated-negative", "LF", True, repeated + "#ASSERTNOT both (x:nat => s x) (y:nat => y) == s z."
    select = prelude + "def hold : (nat -> nat -> nat) -> nat.\n"
    inner = select + "[f] hold (x => y => f y) --> f z.\n"
    yield "inner-miss", "LF", True, inner + "#ASSERTNOT hold (x:nat => y:nat => x) == z."
    yield "inner-hit", "LF", True, inner + "#ASSERT hold (x:nat => y:nat => s y) == s z."
    yield (
        "outer-hit",
        "LF",
        True,
        select + ("[f] hold (x => y => f x) --> f z.\n#ASSERT hold (x:nat => y:nat => s x) == s z."),
    )
    yield "applied", "LF", True, use + "[f] use (x => f x) --> f z."
    yield (
        "applied-beta",
        "LF",
        True,
        use + "[f] use (x => f x) --> f z.\n#ASSERT use (x : nat => s x) == s z.",
    )
    yield (
        "nested",
        "LF",
        True,
        use + "[f] use (x => s (f x)) --> f z.\n#ASSERT use (x : nat => s (s x)) == s z.",
    )
    yield "constant-pattern", "LF", False, use + "[f] use (x => f) --> f.\n#ASSERT use (x : nat => x) == z."
    yield (
        "missing-argument",
        "LF",
        False,
        use + "def hold : (nat -> nat) -> nat.\n[f] use (x => f x) --> hold f.",
    )
    yield "non-variable", "LF", False, use + "[f] use (x => f z) --> f z."
    yield "repeated-variable", "LF", False, use + "[f] use (x => f x x) --> f z z."
    yield "bound-pattern", "LF", True, use + "[] use (x => x) --> z.\n#ASSERT use (x : nat => x) == z."
    swap = prelude + "def swap : (nat -> nat -> nat) -> nat.\n[f] swap (x => y => f y x) --> f z (s z).\n"
    yield "permuted", "LF", True, swap + "#ASSERT swap (x : nat => y : nat => x) == s z."
    yield "wrong-order", "LF", False, swap + "#ASSERT swap (x : nat => y : nat => x) == z."
    poly = "def id : A:Type -> A -> A := A:Type => x:A => x."
    yield "lf", "LF", False, poly
    yield "coc", "CoC", True, poly
    yield "binder", "LF", True, prelude + "def id : nat -> nat := x => x.\n#ASSERT id z == z."
    yield "wrong-binder", "LF", False, prelude + "def id : nat -> nat := x => nat."
    yield "implicit-definition", "LF", True, prelude + "def id := x:nat => x.\n#ASSERT id z == z."
    yield "kind", "LF", False, prelude + "def bad := Type."
    yield "opaque", "LF", True, prelude + "thm hidden : nat := z.\n#ASSERTNOT hidden == z."
    yield "wrong-equality", "LF", False, prelude + "#ASSERT z == s z."
    yield "negative-equality", "LF", True, prelude + "#ASSERTNOT z == s z."
    yield "wrong-negative", "LF", False, prelude + "#ASSERTNOT z == z."
    yield "wrong-domain", "LF", False, prelude + "#ASSERT s nat : nat."
    yield "declaration", "LF", False, prelude + "nat : Type."
    yield "patterns", "LF", True, prelude + "def f : nat -> nat.\n[x] f (s x) --> x.\n#ASSERT f (s z) == z."
    yield "static", "LF", False, prelude + "f : nat -> nat.\n[x] f x --> x."
    yield (
        "nonlinear",
        "LF",
        True,
        prelude
        + "def f : nat -> nat -> nat.\n[x] f x x --> z.\n#ASSERT f (s z) (s z) == z.\n#ASSERTNOT f z (s z) == z.",
    )
    yield "bad-group", "LF", False, prelude + "def f : nat -> nat.\n[] f z --> z\n[x] f (s x) --> nat."
    yield "annotation", "LF", True, prelude + "def f : nat -> nat.\n[x:nat] f x --> x."
    yield "bad-annotation", "LF", False, prelude + "b : Type.\ndef f : nat -> nat.\n[x:b] f x --> x."
    yield (
        "pi-clash",
        "LF",
        False,
        prelude + "b : Type.\nf : nat -> b.\ndef use : (nat -> nat) -> nat.\n[] use f --> z.",
    )
    yield (
        "pi-solve",
        "LF",
        True,
        prelude
        + "Vec : nat -> Type.\nf : nat -> Vec z.\nv : Vec z.\ndef use : n:nat -> (nat -> Vec n) -> Vec n.\n[n] use n f --> v.",
    )
    yield (
        "pi-occurs",
        "LF",
        False,
        prelude
        + "Vec : nat -> Type.\nf : n:nat -> nat -> Vec (s n).\ndef use : n:nat -> (nat -> Vec n) -> nat.\n[n] use n (f n) --> z.",
    )
    yield (
        "annotation-ref",
        "LF",
        True,
        prelude + "vec : nat -> Type.\ndef m : n:nat -> vec n -> nat.\n[x : nat, v : vec x] m x v --> x.",
    )
    yield "private", "LF", True, prelude + "private hidden : nat.\n#ASSERT hidden : nat."
    yield "injective", "LF", True, prelude + "injective f : nat -> nat.\n[x] f x --> x.\n#ASSERT f z == z."
    yield "unknown-rhs", "LF", False, prelude + "def f : nat -> nat.\n[x] f x --> missing."
    yield (
        "good-group",
        "LF",
        True,
        prelude + "def f : nat -> nat.\n[] f z --> z\n[x] f (s x) --> x.\n#ASSERT f (s z) == z.",
    )
    yield (
        "group-atomic",
        "LF",
        False,
        prelude + "def f : nat -> nat.\ndef g : nat -> nat.\n[] f z --> z\n[x] g (s x) --> nat.",
    )
    yield (
        "nonlinear-bad",
        "LF",
        False,
        prelude + "def f : nat -> nat -> nat.\n[x] f x x --> z.\n#ASSERT f (s z) z == z.",
    )
    yield (
        "shadow",
        "LF",
        True,
        prelude + "def k : nat -> nat -> nat := x:nat => x:nat => x.\n#ASSERT k z (s z) == s z.",
    )
    yield (
        "wrong-shadow",
        "LF",
        False,
        prelude + "def k : nat -> nat -> nat := x:nat => x:nat => x.\n#ASSERT k z (s z) == z.",
    )
    yield "bad-opaque", "LF", False, prelude + "thm hidden := z.\n#ASSERT hidden == z."
    yield "negative-ill-typed", "LF", False, prelude + "#ASSERTNOT s nat == z."
    yield (
        "extra-args",
        "LF",
        True,
        prelude + "def k : nat -> nat -> nat.\n[x] k x --> y:nat => x.\n#ASSERT k z (s z) == z.",
    )
    yield "inferred", "LF", True, prelude + "#INFER s z."
    yield (
        "fresh-codomain",
        "LF",
        False,
        prelude
        + "P : nat -> Type.\ng : x:nat -> P x.\ndef f : n:nat -> (nat -> P n) -> nat.\n[n] f n g --> z.",
    )


def compare_stock(binary, program, course, work, dk, additional, budget):
    adapter = work / "dedukti_terms.ml"
    shutil.copyfile(HERE / adapter.name, adapter)
    reader = work / "read-dk"
    subprocess.run(
        [
            "ocamlfind",
            "ocamlopt",
            "-package",
            "dedukti.parsers,yojson",
            "-linkpkg",
            adapter.name,
            "-o",
            reader.name,
        ],
        cwd=work,
        check=True,
    )

    counts = Counter()

    def compare(path, profile, expected, *, imported=(), export=False):
        cmd = [dk, "check", "--type-lhs"]
        if profile == "CoC":
            cmd.append("--coc")
        if export:
            cmd.append("-e")
        stock = subprocess.run([*cmd, path.name], cwd=path.parent, text=True, capture_output=True)
        if stock.returncode != (0 if expected else 255) or (
            not expected and "ERROR CODE:" not in stock.stderr
        ):
            raise AssertionError((path.name, stock.returncode, stock.stdout[-200:], stock.stderr[-300:]))
        doc = f'("Begin" ("{profile}"))'
        for part in (*imported, path):
            lines = run(reader, part).splitlines()
            if not lines:
                raise ValueError(f"{part.name} has no entries")
            for line in lines:
                module, command = line.split("\t", 1)
                doc = f'("Then" {doc} {module} {command})'
            if part != path or export:
                doc = f'("Then" {doc} {module} ("Register"))'
        document = check_document(binary, program, path.name, doc, expected, budget)
        if expected:
            returned = path.parent / "returned"
            returned.mkdir(exist_ok=True)
            target = returned / path.name
            target.write_text(write_module(document, path.stem))
            submitted = subprocess.run([*cmd, target.name], cwd=returned, text=True, capture_output=True)
            if submitted.returncode or run(reader, target) != run(reader, path):
                raise ValueError(f"Dedukti readback changed {path.name}: {submitted.stderr[-320:]}")
        counts[expected] += 1

    for src in sorted(course.glob("*.dk")):
        path = work / src.name
        shutil.copyfile(src, path)
        profile = "CoC" if path.name == "10_kernel_curriculum_positive.dk" else "LF"
        compare(path, profile, not path.stem.startswith("neg_"))
    for label, profile, expected, text in samples():
        path = work / (label.replace("-", "_") + ".dk")
        path.write_text(text + "\n")
        compare(path, profile, expected)
    prelude = work / "Prelude.dk"
    prelude.write_text("nat : Type.\nz : nat.\nprivate hidden : nat.\n")
    compare(prelude, "LF", True, export=True)
    for label, item, expected in (("Public", "z", True), ("Hidden", "hidden", False)):
        path = work / (label + ".dk")
        path.write_text(f"#REQUIRE Prelude.\n#ASSERT Prelude.{item} : Prelude.nat.\n")
        compare(path, "LF", expected, imported=(prelude,))
    print(
        f"Dedukti --type-lhs and direct GSLT agree on {counts[True]} acceptances and {counts[False]} refusals."
    )
    for i, original in enumerate(additional):
        directory = work / f"additional-{i}"
        directory.mkdir(exist_ok=True)
        source = directory / original.name
        shutil.copyfile(original, source)
        compare(source, "LF", True)
        print(f"Additional stock LF theory {original.name} replayed and returned.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--course", type=Path)
    parser.add_argument("--dk", default=os.environ.get("DK", "dk"))
    parser.add_argument(
        "--theory", type=Path, action="append", default=[], help="additional standalone LF file"
    )
    parser.add_argument("--budget", type=int, default=20000000, help="work per derivation or replay")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    module = args.module.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    program = compile_kernel(binary, module, work)
    direct_controls(binary, program)
    course = args.course or module.parents[3] / "MettaKernel/Curriculum/DeduktiLambdapi"
    dk = shutil.which(args.dk)
    if (
        not dk
        or not shutil.which("ocamlfind")
        or subprocess.run(["ocamlfind", "query", "dedukti.parsers", "yojson"], capture_output=True).returncode
        or not list(course.glob("*.dk"))
    ):
        print(
            "SKIP stock Dedukti comparison: need dk, ocamlfind, dedukti.parsers, yojson and the .dk curriculum"
        )
        if args.require_complete or args.theory:
            raise SystemExit(1)
        return
    compare_stock(binary, program, course, work, dk, args.theory, args.budget)


if __name__ == "__main__":
    main()
