#!/usr/bin/env python3
"""Compare preparation, loading, first lookup and repeated queries over the same facts.

The Linux measurement includes process startup and file validation. Every
answer, including repeated hits and misses, is checked before reporting.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from process_metrics import digest, measure


def observations(n, repeats, space):
    for j in range(repeats):
        i = (n-1 - 7919*j) % n
        yield f"!(collapse (match {space} (item key{i} $v) $v))", f"(value{i})"
        yield f"!(collapse (match {space} (item missing{j} $v) $v))", "()"
    yield f"!(let $r (collapse (match {space} (item $x $y) yes)) (size-atom $r))", str(n)


def compare(args, work):
    binary = args.binary.resolve()
    packer = args.packer.resolve()
    n = args.size
    rows = work / "rows.tsv"
    text = work / "rows.metta"
    with rows.open("w") as tsv, text.open("w") as metta:
        for i in range(n):
            print(f"item\tkey{i}\tvalue{i}", file=tsv)
            print(f"(item key{i} value{i})", file=metta)
    base = {"binary": digest(binary), "size": n, "records": digest(rows)}

    def emit(**fields):
        print(json.dumps({**base, **fields}), flush=True)

    inputs = []
    if not args.mapped_only:
        inputs.append(("text", text))
    for mode in ("sf1", "mork"):
        image = work / mode
        cmd = [packer, image, "0,1"] if mode == "sf1" else [packer, "--mork-set", image]
        with rows.open("rb") as data:
            out, record = measure(cmd, work, args, data)
        if out:
            raise AssertionError(out[:1])
        emit(mode=mode, action="pack", packer=digest(packer), bytes=image.stat().st_size, **record)
        inputs.append((mode, image))
    programs = {}
    for rounds in sorted({1, args.queries}):
        for mode, source in inputs:
            space = "&self" if mode == "text" else "&facts"
            questions, expected = zip(*observations(n, rounds, space))
            script = work / f"{mode}-{rounds}.metta"
            with script.open("wb") as file:
                if mode == "text":
                    with source.open("rb") as facts:
                        for block in iter(lambda: facts.read(1 << 20), b""):
                            file.write(block)
                file.write(("\n".join(questions) + "\n").encode())
            programs[mode, rounds] = (script, expected)
    for j in range(args.repeat):
        for lang in ("petta", "he"):
            for mode, source in (inputs if j % 2 == 0 else reversed(inputs)):
                cmd = [binary, "--lang", lang]
                if mode != "text":
                    cmd += ["--space-file", "facts", source]
                for rounds in sorted({1, args.queries}):
                    script, expected = programs[mode, rounds]
                    out, record = measure([*cmd, script], work, args)
                    expected = list(expected) if lang == "petta" else [f"[{answer}]" for answer in expected]
                    if out != expected:
                        raise AssertionError((lang, mode, rounds, out[:5], expected[:5], out[-2:]))
                    emit(mode=mode, action="query", lang=lang, pairs=rounds,
                         trial=j+1, answers=len(out), bytes=source.stat().st_size, **record)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--packer", type=Path, default=Path("runtime/cetta-pack-space"))
    parser.add_argument("--size", type=int, default=100000)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--queries", type=int, default=100)
    parser.add_argument("--timeout", type=float)
    parser.add_argument("--perf", action="store_true")
    parser.add_argument("--mapped-only", action="store_true")
    args = parser.parse_args()
    if min(args.size, args.repeat, args.queries) <= 0:
        parser.error("size, repeat and queries must be positive")
    with TemporaryDirectory() as work:
        compare(args, Path(work))
