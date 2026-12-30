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
PROGRAMS = OUT.with_name("relay_proof_programs.metta")
MODULES = {"Material": ["Shared", "Common", "Foundation", "Aczel", "Compact", "HOTG"],
           "Dependent": ["Core", "CubicalPaths", "SimpleFunctions", "ExplicitPaths", "ScopedEquations"]}
CHECKERS = {"Dependent": "DependentProofs", "ExplicitPaths": "ExplicitPathsProofs"}


def compile_entries(binary):
    sources = [(name if name != "Core" else module, Path("langdef/relay") / f"{module}.module", name)
               for module, names in MODULES.items() for name in names]
    sources.append(("RequestReplay", Path("langdef/definitions/Relay.module"), "RequestReplay"))
    sources.append(("Sealed", Path("langdef/relay/Sealed.module"), "Syntax"))
    images = compile_sources(binary, sources)
    # Each checker comes from exactly the same declaration as discovery.
    checks = [(CHECKERS[name], path, entry) for name, path, entry in sources if name in CHECKERS]
    images.update(compile_sources(binary, checks, proofs=True))
    return images, compile_sources(binary, checks, proofs=True, firings=True)


def compile_sources(binary, sources, *, proofs=False, firings=False):
    library = "tcalc_gslt_proofs" if proofs else "tcalc_gslt_transform"
    compiler = "gslt:compile-with-proofs" if proofs else "gslt:compile-inferences"
    driver = [f'!(import! &self "lib/{library}.metta")']
    entries = []
    for label, path, entry in sources:
        target = " Firings" if firings else ""
        driver.append(f'!({compiler} {json.dumps(str(path))} {json.dumps(entry)} LNil{target})')
        entries.append(label)
    if len(set(entries)) != len(entries):
        raise ValueError("ambiguous profile names")
    run = subprocess.run([binary, "--lang", "petta", "-e", "\n".join(driver)],
                         cwd=ROOT, text=True, capture_output=True, check=True)
    data = run.stdout
    if not data.startswith("true\n"):
        raise ValueError(f"compiler import: {data[:300]}")
    decoder = json.JSONDecoder(strict=False)
    images = {}
    pos = 5
    for name in entries:
        found = re.compile(r"\(Compiled (\d+) (\d+) ").match(data, pos)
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
    def rules(program):
        return [r for r in parse_sexprs(program) if r[0] == Symbol("infer")]

    def columns(rule):
        return rule[2] if isinstance(rule[2], tuple) and isinstance(rule[2][0], tuple) else ()

    def binders(ty):
        scope = []
        while isinstance(ty, tuple) and ty[0] == Symbol("Arrow"):
            _, domain, ty = ty
            scope.append(Symbol("Hyp" if domain == StringLiteral("Proof") else "Var"))
        if ty != StringLiteral("Proof"):
            raise ValueError(f"expected premise proof, found {render(ty)}")
        return tuple(scope)

    result = []
    for r, p in zip(rules(source), rules(checker), strict=True):
        original, extended = columns(r), columns(p)
        if r[1] != p[1] or r[-1][0] != p[-1][0] or extended[:len(original)] != original:
            raise ValueError(f"unaligned proof rule {render(p[1])}")
        op, *fields = p[-1][1]
        data = [x for x, _ in original]
        slots = tuple(data.index(x) for x in fields if x in data)
        premises = extended[len(original):]
        if fields != [data[i] for i in slots] + [x for x, _ in premises]:
            raise ValueError(f"unexpected proof fields for {render(p[1])}")
        result.append((op, slots, tuple(binders(t) for _, t in premises)))
    return tuple(result)


def image_blocks(images, prefix, *, include_modes):
    # Keep judgment signatures separate from their rules. A child
    # can insert new modes before the inherited rules. Without this
    # boundary the parent's longer block cannot be shared with it.
    # Duplicate occurrences still occupy two sites in the image.
    consumers = defaultdict(set)
    for name, program in images.items():
        for line in program.splitlines(keepends=True):
            consumers[line].add(name)
    blocks = {}
    out = ["; Generated by tools/relay_theories.py from langdef/relay and langdef/definitions/Relay.module.",
           "; Run the source check before distributing a changed presentation.",
           f"(= ({prefix}:names) (" + " ".join(images) + "))"]
    for name, program in images.items():
        pieces = []
        def segment(line):
            return consumers[line], line.startswith("(mode ")

        for _, lines in groupby(program.splitlines(keepends=True), segment):
            block = "".join(lines)
            pieces.append(blocks.setdefault(block, len(blocks)))
        order = " ".join(map(str, pieces))
        out.append(f"(= ({prefix}:blocks {name}) ({order}))")
        if not include_modes:
            continue
        # A question only needs the declared port arities. Keep the
        # declarations themselves, not another parser for their types.
        modes = "".join(line for line in program.splitlines(keepends=True)
                        if line.startswith("(mode "))
        if not modes:
            raise ValueError(f"{name}: no judgment declarations")
        out.append(f"(= ({prefix}:modes {name}) {json.dumps(modes, ensure_ascii=False)})")
    out.append("")
    return out, blocks


def emit_blocks(out, blocks, prefix):
    for block, number in blocks.items():
        out.append(f"(= ({prefix}:block {number}) {json.dumps(block, ensure_ascii=False)})")
    return "\n".join(out) + "\n"


def generate(binary):
    images, programs = compile_entries(binary)
    out, blocks = image_blocks(images, "theory", include_modes=True)
    # The proof and object fields share one reader. A repeated name
    # must have the same field sorts in every page using that reader.
    out.extend(field_sorts(images["ScopedEquations"], *(images[p] for p in CHECKERS.values())))
    for name, checker in CHECKERS.items():
        layout = proof_layout(images[name], images[checker])
        out.append(f"(= (theory:proof-layout {name}) (quote (ProofLayout {checker} {render(layout)})))")
    out.append("")
    # Import the executable checkers only when requested. Preserve
    # the compiler's order and check the target form before packaging.
    for name, program in programs.items():
        rows = parse_sexprs(program)
        heads = [row[0] for row in rows]
        start = heads.index(Symbol("object-signature")) + 1
        if start == len(rows) or any(h != Symbol("transform") for h in heads[start:]):
            raise ValueError(f"{name}: expected Transform rules after the signature")
    code, chunks = image_blocks(programs, "checker", include_modes=False)
    return emit_blocks(out, blocks, "theory"), emit_blocks(code, chunks, "checker")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    text, programs = generate(binary)
    # The ATP theory has an explicit symbol table, which theory:lower does not write.
    source = Path("examples/atp/Superposition.module")
    program = compile_sources(binary, [("Replay", source, "")])["Replay"]
    replay = (f"; Generated by tools/relay_theories.py from {source}.\n"
              f"(= (refute:program) {json.dumps(program, ensure_ascii=False)})\n")
    target = OUT.with_name("relay_superposition.metta")
    if args.check:
        if (OUT.read_text() != text or not target.exists() or target.read_text() != replay or
                not PROGRAMS.exists() or PROGRAMS.read_text() != programs):
            raise SystemExit("Relay theory images differ: run make relay-theories")
        print("PASS: Relay theory images match the GSLT compiler")
    else:
        OUT.write_text(text)
        PROGRAMS.write_text(programs)
        target.write_text(replay)


if __name__ == "__main__":
    main()
