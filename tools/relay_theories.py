#!/usr/bin/env python3
"""Package the existing scoped GSLT compiler's results as Relay data.

Only the build uses the file reader. A Relay program can inspect these
declarations, run them with Transform and check a derivation in a new
session. No mathematical statement or rule is supplied by this tool.
"""
import argparse
from collections import defaultdict
from itertools import chain, groupby
import json
from pathlib import Path
import re
import subprocess

from gslt2parse_schema_v1 import StringLiteral, Symbol, parse_sexprs, render

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "lib/relay_theories.metta"
MODULES = {"Material": ["Shared", "Common", "Foundation", "Aczel", "Compact", "HOTG"],
           "Dependent": ["Core", "CubicalPaths", "SimpleFunctions", "ExplicitPaths", "ScopedEquations"]}
# Only these proof-input interfaces are public theories. Every source
# additionally has a recording view and an independent receiving view.
CHECKERS = {"Dependent": "DependentProofs", "ExplicitPaths": "ExplicitPathsProofs"}
PAGES = [name if name != "Core" else module for module, names in MODULES.items() for name in names]
PAGES += ["RequestReplay", "Sealed"]
VIEWS = {name: name + "Proofs" for name in PAGES}


def compile_entries(binary):
    sources = [(name if name != "Core" else module, Path("langdef/relay") / f"{module}.module", name)
               for module, names in MODULES.items() for name in names]
    sources.append(("RequestReplay", Path("langdef/definitions/Relay.module"), "RequestReplay"))
    sources.append(("Sealed", Path("langdef/relay/Sealed.module"), "Syntax"))
    images = compile_sources(binary, sources)
    # Each checker comes from exactly the same declaration as discovery.
    checks = [(VIEWS[name], path, entry) for name, path, entry in sources]
    images.update(compile_sources(binary, checks, projection="article:proof-interface"))
    programs = {}
    for role, method, entries in (("plain", "gslt:compile-transform", sources),
                                  ("record", "gslt:compile-witness-recorder", checks),
                                  ("instances", "gslt:compile-instances", checks),
                                  ("guide", "gslt:compile-witness-guide", checks),
                                  ("check", "gslt:compile-with-proofs", checks)):
        for target, text in compile_sources(binary, entries, projection=method).items():
            if any(not line.startswith(("(transform ", "(step ", "(native-binder "))
                   for line in text.splitlines() if line.strip()):
                raise ValueError(f"{target} {role} has declarations outside the Transform program")
            programs[role, target] = text
    # A recorded firing word carries both an address and a label. The
    # two observations must preserve every take pattern in order.
    for target in VIEWS.values():
        require_matching_steps(target, programs["guide", target], programs["record", target])
    return images, programs


def require_matching_steps(name, guide, recorder):
    def sites(program):
        for row in parse_sexprs(program):
            yield row[:3] if row[0] == Symbol("transform") else row

    if list(sites(guide)) != list(sites(recorder)):
        raise ValueError(f"{name}: the guide and recorder disagree on step positions")


def compile_sources(binary, sources, *, projection="article:page"):
    library = "tcalc_gslt_proofs"
    driver = [f'!(import! &self "lib/{library}.metta")']
    project = projection
    if projection.startswith("article:"):
        driver.append('!(import! &self "lib/gslt/interpretation/checker_signatures.metta")')
        driver.append('!(import! &self "lib/gslt/interpretation/articles.metta")')
        project = "article:load " + projection
    imports = len(driver)
    entries = []
    for label, path, entry in sources:
        driver.append(f'!({project} {json.dumps(str(path))} {json.dumps(entry)} LNil)')
        entries.append(label)
    if len(set(entries)) != len(entries):
        raise ValueError("ambiguous profile names")
    run = subprocess.run([binary, "--lang", "petta", "-e", "\n".join(driver)],
                         cwd=ROOT, text=True, capture_output=True, check=True)
    data = run.stdout
    prefix = "true\n" * imports
    if not data.startswith(prefix):
        raise ValueError(f"compiler import: {data[:300]}")
    decoder = json.JSONDecoder(strict=False)
    images = {}
    pos = len(prefix)
    tag = "Declarations" if projection.startswith("article:") else "Compiled"
    for name in entries:
        found = re.compile(rf"\({tag} (\d+) (\d+) ").match(data, pos)
        if not found:
            raise ValueError(f"{name}: {data[pos:pos+420]}")
        program, pos = decoder.raw_decode(data, found.end())
        if not isinstance(program, str) or not data.startswith(")\n", pos):
            raise ValueError(f"{name}: malformed image")
        pos += 2
        images[name] = program
    if data[pos:].strip():
        raise ValueError(f"extra compiler result: {data[pos:pos+100]}")
    return images


def compile_views(binary, sources, *, declarations=None):
    """Emit the immutable declaration, search and proof views of each source."""
    images = [declarations if declarations is not None else compile_sources(binary, sources)]
    images.extend(compile_sources(binary, sources, projection=op)
                  for op in ("gslt:compile-transform", "article:proof-interface",
                             "gslt:compile-instances", "gslt:compile-with-proofs"))
    result = {}
    for key, _, _ in sources:
        decls, plain, schema, record, check = (d[key] for d in images)
        for text in (plain, record, check):
            if any(not line.startswith(("(transform ", "(step ", "(native-binder "))
                   for line in text.splitlines() if line.strip()):
                raise ValueError(f"{key}: expected a pure Transform image")
        values = (Symbol("Images"), StringLiteral(decls), StringLiteral(plain),
                  (Symbol("Receivers"), StringLiteral(schema), StringLiteral(record), StringLiteral(check)))
        result[key] = render(values)
    return result


def field_sorts(*programs):
    """Keep the argument sorts already emitted by the binding compiler."""
    fields = defaultdict(dict)
    for line in chain.from_iterable(program.splitlines() for program in programs):
        if not line.startswith("(congruence "):
            continue
        record, = parse_sexprs(line)
        _, name, index, sort, *_ = record
        if not isinstance(name, StringLiteral):
            raise ValueError(f"unnamed field in {line}")
        pos = int(render(index))
        if fields[name].setdefault(pos, sort) != sort:
            raise ValueError(f"conflicting field sorts in {line}")
    for name, slots in fields.items():
        sorts = tuple(slots[i] for i in range(len(slots)))
        yield f"(= (theory:ports {render(name)}) (quote {render(sorts)}))"


def proof_layout(source, checker):
    """Project replayed assignments onto the proof constructor's fields.

    The proof compiler chooses which assignments to retain. The remaining
    fields are premise proofs, possibly under object and hypothesis binders.
    """
    rules = [r for r in parse_sexprs(source) if r[0] == Symbol("rule-site")]
    declarations = parse_sexprs(checker)
    layouts = [r for r in declarations if r[0] == Symbol("proof-fields")]
    # The source itself may already have an object sort called Proof.
    proof_sorts = {r[4][1] for r in declarations if r[0] == Symbol("ports")}
    if len(proof_sorts) != 1:
        raise ValueError(f"expected a shared proof sort, got {proof_sorts!r}")
    proof_sort, = proof_sorts

    def binders(ty):
        scope = []
        while isinstance(ty, tuple) and ty[0] == Symbol("Arrow"):
            _, domain, ty = ty
            scope.append(Symbol("Hyp" if domain == proof_sort else "Var"))
        if ty != proof_sort:
            raise ValueError(f"expected premise proof, found {render(ty)}")
        return tuple(scope)

    result = []
    for r, p in zip(rules, layouts, strict=True):
        original, extended = r[2], p[2]
        if r[1] != p[1] or r[3] != p[3] or extended[:len(original)] != original:
            raise ValueError(f"unaligned proof rule {render(p[1])}")
        op, *fields = p[4]
        data = [x for x, _ in original]
        slots = tuple(data.index(x) for x in fields if x in data)
        premises = extended[len(original):]
        if fields != [data[i] for i in slots] + [x for x, _ in premises]:
            raise ValueError(f"unexpected proof fields for {render(p[1])}")
        result.append((op, slots, tuple(binders(t) for _, t in premises)))
    return tuple(result)


def shapes(images):
    """The constructor vocabulary is relative to the installed signature.

    Share descriptions, including higher-order fields, but never let a
    constructor from a larger page count as a term on a smaller one.
    """
    uses = defaultdict(lambda: defaultdict(list))
    for page, image in images.items():
        fields = defaultdict(dict)
        results = {}
        for line in image.splitlines():
            if line.startswith("(result-sort "):
                (_, op, sort), = parse_sexprs(line)
                if op in results and results[op] != sort:
                    raise ValueError(f"{page}: overloaded constructor {op}")
                results[op] = sort
            if line.startswith("(congruence "):
                (_, op, i, ty, *_), = parse_sexprs(line)
                if fields[op].setdefault(i, ty) != ty:
                    raise ValueError(f"{page}: incompatible field {op} {i}")
        for op, sort in results.items():
            f = fields[op]
            uses[op][sort, tuple(f[i] for i in range(len(f)))].append(page)
    for op, variants in uses.items():
        body = "Unknown"
        for (sort, fields), pages in variants.items():
            body = (f"(if (theory:member $page ({' '.join(pages)})) "
                    f"(quote (Shape {render(sort)} {render(fields)})) {body})")
        yield f"(= (theory:shape $page {render(op)}) {body})"


def generate(binary):
    images, programs = compile_entries(binary)
    layouts = {name: proof_layout(images[name], images[target]) for name, target in VIEWS.items()}
    for target in VIEWS.values():
        images[target] = "".join(line for line in images[target].splitlines(keepends=True)
                                 if not line.startswith("(proof-fields "))
    # Separate judgment signatures from rule sites so a child adding
    # a port can still share the entire inherited block.
    # Duplicate occurrences still occupy two sites in the image.
    consumers = defaultdict(set)
    for name, program in chain(images.items(), programs.items()):
        for line in program.splitlines(keepends=True):
            consumers[line].add(name)
    blocks = {}
    out = ["; Generated by tools/relay_theories.py from langdef/relay and langdef/definitions/Relay.module.",
           "; Run the source check before distributing a changed presentation.",
           "(= (theory:names) (" + " ".join([*PAGES, *CHECKERS.values()]) + "))"]
    def partition(program):
        pieces = []
        def segment(line):
            return consumers[line], line.startswith("(ports ")

        for _, lines in groupby(program.splitlines(keepends=True), segment):
            block = "".join(lines)
            pieces.append(blocks.setdefault(block, len(blocks)))
        return " ".join(map(str, pieces))

    for name, program in images.items():
        order = partition(program)
        out.append(f"(= (theory:blocks {name}) ({order}))")
        # A question only needs the declared port arities. Keep the
        # declarations themselves, not another parser for their types.
        modes = "".join(line for line in program.splitlines(keepends=True)
                        if line.startswith("(ports "))
        if not modes:
            raise ValueError(f"{name}: no judgment declarations")
        out.append(f"(= (theory:modes {name}) {json.dumps(modes, ensure_ascii=False)})")
    out.append("")
    # The proof and object fields share one reader. A repeated name
    # must have the same field sorts in every page using that reader.
    out.append("(= (theory:checkers) (" + " ".join(CHECKERS.values()) + "))")
    out.extend(shapes(images))
    out.append("")
    out.extend(field_sorts(images["ScopedEquations"], *(images[p] for p in CHECKERS.values())))
    for name, checker in VIEWS.items():
        layout = layouts[name]
        out.append(f"(= (theory:proof-layout {name}) (quote (ProofLayout {checker} {render(layout)})))")
        names = tuple(r[1] for r in parse_sexprs(images[name]) if r[0] == Symbol("rule-site"))
        out.append(f"(= (theory:proof-family {checker}) (quote (For {name} {render(names)})))")
        for (op, slots, scopes), label in zip(layout, names, strict=True):
            out.append(f"(= (theory:proof-site {checker} {render(op)}) "
                       f"(quote (Site {render(label)} {len(slots)} {len(scopes)})))")
    out.append("")
    for (role, checker), program in programs.items():
        out.append(f"(= (theory:instructions {checker} {role}) ({partition(program)}))")
    out.append("")
    for block, number in blocks.items():
        out.append(f"(= (theory:block {number}) {json.dumps(block, ensure_ascii=False)})")
    return "\n".join(out) + "\n"


def superposition(binary):
    source = Path("examples/atp/Superposition.module")
    image = compile_views(binary, [("Replay", source, "")])["Replay"]
    return (f"; Generated by tools/relay_theories.py from {source}.\n"
            f"(= (refute:program) {image})\n")


def formation(binary):
    """Use the ordinary formation compiler's scoped environment and lookup rules."""
    source = ('!(import! &self "lib/tcalc_gslt_transform.metta")\n'
              '!(gslt:inference-text (gslt:step-lines "formation." (formation:basics) LNil))')
    text = subprocess.run([binary, "--lang", "petta", "-e", source], cwd=ROOT, check=True,
                          text=True, capture_output=True).stdout
    if not text.startswith("true\n"):
        raise ValueError(f"formation compiler import: {text[:180]}")
    program = json.loads(text[5:], strict=False)
    # A closed simple signature has no free parameters or dependent
    # type constructors. Its only non-constructor steps inspect a field,
    # open an arrow and look up a local. Keep their original source.
    rules = {}
    for row in program.splitlines():
        if row.strip():
            declaration, = parse_sexprs(row)
            if declaration[0] != Symbol("transform") or declaration[1] in rules:
                raise ValueError("unexpected formation prelude")
            rules[declaration[1]] = row
    used = ("inspect", "lambda", "variable", "here", "there")
    program = "".join(rules[StringLiteral("formation." + key)] + "\n" for key in used)
    return ("; Generated by tools/relay_theories.py from formation:basics.\n"
            f"(= (syntax:formation) {json.dumps(program, ensure_ascii=False)})\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    text = generate(binary)
    files = {OUT: text,
             OUT.with_name("relay_superposition.metta"): superposition(binary),
             OUT.with_name("relay_formation.metta"): formation(binary)}
    if args.check:
        if any(not target.exists() or target.read_text() != value for target, value in files.items()):
            raise SystemExit("Relay theory images differ: run make relay-theories")
        print("PASS: Relay theory images match the GSLT compiler")
    else:
        for target, value in files.items():
            target.write_text(value)


if __name__ == "__main__":
    main()
