#!/usr/bin/env python3
"""Replay a stock proof with the authored Micromath rewrites in the plain interpreter.

The trusted inputs are the compiled theory, the receiver's challenge snapshot
and the interpretation of InScope and FreshSymbol. No result equation is
taken from the proof. Only this test client understands the instruction file.
"""

import argparse
from pathlib import Path
import json
import struct
import subprocess
import sys
import time

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_micromath_gslt import MEMBERS

ROOT = Path(__file__).resolve().parents[2]
SORTS = '(sorts "MmWorld" "MmSymbol")'


def symbol(n):
    if n < 2:
        return ('("X")', '("Y")')[n]
    return f'((Free "MmSymbol") "{n}")'


def claim(values):
    return '("EQ" ' + ' '.join(map(symbol, values)) + ')'


def snapshot(data, proof_header):
    # The format rename changed both eight-byte markers together.
    # Keep the header of the input proof on the return trip.
    if len(data) < 56 or (data[:8], proof_header) not in (
            (b"MiMATH\0\4", b"MiPROOF\1"), (b"MLMETA\0\4", b"MLPROOF\1")):
        raise ValueError("expected matching v4 challenge and v1 proof headers")
    frontier, size = struct.unpack_from("<QQ", data, 8)
    end = 24 + 32 * size
    if end + 32 > len(data):
        raise ValueError("truncated challenge")
    truth, falsehood, goal, metadata = struct.unpack_from("<QQQQ", data, end)
    if (end + 32 + metadata != len(data) or len({truth, falsehood, goal}) != 3 or
            not all(1 < i <= frontier for i in (truth, falsehood, goal))):
        raise ValueError("invalid challenge roles or length")
    grants = list(struct.iter_unpack("<QQQQ", data[24:end]))
    if not any(out == goal and max(f, x, y) < goal for out, f, x, y in grants):
        raise ValueError("no definition of the challenge")
    return frontier, grants, (truth, goal, 0, 1)


def instructions(frontier, grants, steps):
    """The current slot environment selects previous occurrences, including repeats."""
    active = {i: i + 1 for i in range(len(grants))}
    yield '("Store" ' + ' '.join(map(claim, grants)) + ')'
    number = len(grants)
    dummy = None
    for op, args in steps:
        if op in (6, 7):
            # Every unwritten slot reads the same projection in stock
            # Micromath. Derive it once, at its first actual use.
            if dummy is None and any(k not in active for k in args[:4]):
                number += 1
                dummy = number
                yield '("Proj1Rule" ("AdmitProj1" ("X") ("X")) ())'
            reads = " ".join(str(active.get(k, dummy)) for k in args[:4])
            yield f'("Sub{op - 5}" () ({reads}))'
        elif op in (3, 4, 5):
            name = ("Proj1", "Proj2", "Refl")[op - 3]
            inputs = " ".join(map(symbol, args[:-1]))
            yield f'("{name}Rule" ("Admit{name}" {inputs}) ())'
        elif op in (1, 2):
            # Only these ground membership questions can be asked at this step.
            world = f'((Free "MmWorld") "{frontier}")'
            if frontier == 2**64 - 1:
                raise ValueError("symbol space exhausted")
            fresh = f'(relation-table "FreshSymbol" {SORTS} (tuple {world} {symbol(frontier + 1)}))'
            if op == 1:
                if args[0] != frontier + 1:
                    raise ValueError("opaque name mismatch")
                yield f'("OpaqueRule" ("AdmitOpaque" {world}) () {fresh})'
            else:
                inputs = " ".join(map(symbol, args[:4]))
                tuples = " ".join(f'(tuple {world} {symbol(x)})'
                                  for x in sorted(set(args[1:4])) if x <= frontier)
                scope = f'(relation-table "InScope" {SORTS} {tuples})'
                yield f'("DefineAsRule" ("AdmitDefineAs" {inputs} {world}) () {scope} {fresh})'
            frontier += 1
        else:
            raise ValueError("bad opcode")
        number += 1
        if op != 1:
            active[args[-1]] = number


def compile_module(cetta, source, work):
    theory = work / "micromath.tcalc"
    driver = work / "compile-micromath.metta"
    library = ROOT / "lib/tcalc_gslt_transform.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(library))})\n' +
                      compile_theory(source, "", theory) + "\n")
    output = run(cetta, driver)
    if '(compiled "" 8 1)' not in output:
        raise ValueError(output)
    return theory.read_text() + '\n' + MEMBERS


def measure(binary, mode, text, limit, expected=0, timeout=None):
    before = time.monotonic()
    p = subprocess.run([binary, mode, str(limit)], input=text, capture_output=True,
                       timeout=timeout)
    wall = time.monotonic() - before
    if p.returncode != expected:
        raise ValueError((mode, p.returncode, p.stderr[-500:], p.stdout[-240:]))
    print(f"{mode} {wall:.3f}s  {p.stderr.decode().strip()}", flush=True)
    return p.stdout.splitlines()


def check(binary, theory, frontier, grants, steps, target, prefix):
    initial, *commands = instructions(frontier, grants, steps)
    data = (theory + "\n".join([initial, *commands, claim(target)]) + "\n").encode()
    baseline = measure(binary, "full", data, min(len(commands), prefix))
    cited = measure(binary, "cited", data, len(commands))
    if len(cited) != len(commands) or cited[:len(baseline)] != baseline:
        raise ValueError("different results in the two readings")
    return cited


def controls(binary, theory):
    payload = struct.pack("<10Q", 4, 1, 4, 1, 0, 1, 2, 3, 4, 0)
    for magic, header in ((b"MLMETA\0\4", b"MLPROOF\1"), (b"MiMATH\0\4", b"MiPROOF\1")):
        if snapshot(magic + payload, header) != (4, [(4, 1, 0, 1)], (2, 4, 0, 1)):
            raise ValueError("snapshot roles changed")
    for magic, header in ((b"MiMATH\0\4", b"MLPROOF\1"), (b"MLMETA\0\4", b"MiPROOF\1"),
                          (b"MiMATH\0\3", b"MiPROOF\1"), (b"MiMATH\0\4", b"MiPROOF\2")):
        try:
            snapshot(magic + payload, header)
        except ValueError:
            continue
        raise ValueError("bad header pair accepted")
    grants = [(0, 0, 0, 1), (0, 1, 0, 1)]
    empty = (0, 0, 0, 0)
    unwritten = [(6, (5, 6, 5, 6, 5)), (7, (5, 6, 5, 6, 6))]
    assert check(binary, theory, 1, grants, unwritten, empty, 3) == [claim(empty).encode()] * 3
    # Duplicate insertion, repeated read and an overwrite of a cited slot.
    steps = [(5, (0, 2)), (6, (0, 2, 1, 0, 0)), (1, (2,)), (2, (3, 2, 0, 1, 0))]
    goal = (3, 2, 0, 1)
    results = check(binary, theory, 1, grants, steps, goal, len(steps))
    if results != [claim(grants[0]).encode(), claim((0, 0, 0, 0)).encode(), b"()", claim(goal).encode()]:
        raise ValueError(results)
    data = theory + "\n".join(instructions(1, grants, steps)) + "\n" + claim(goal) + "\n"
    for old, new in (("(1 3 2 1)", "(1 2 3 1)"), ("(1 3 2 1)", "(1 4 2 1)"),
                     ('"AdmitDefineAs" ' + symbol(3), '"AdmitDefineAs" ' + symbol(2)),
                     ('"AdmitDefineAs" ' + symbol(3) + ' ' + symbol(2),
                      '"AdmitDefineAs" ' + symbol(3) + ' ' + symbol(3)),
                     (claim(goal), claim(grants[0]))):
        if data.count(old) != 1:
            raise ValueError(old)
        altered = data.replace(old, new).encode()
        for mode in ("full", "cited"):
            measure(binary, mode, altered, len(steps), expected=1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--client", type=Path, default=ROOT / "runtime/tcalc/tcalc_set_history")
    parser.add_argument("--snapshot", type=Path)
    parser.add_argument("--proof", type=Path)
    parser.add_argument("--prefix", type=int, default=500)
    parser.add_argument("--reader", type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source = args.module.resolve(strict=True)
    theory = compile_module(args.cetta.resolve(strict=True), source, work)
    controls(args.client, theory)
    if args.snapshot or args.proof:
        if not (args.snapshot and args.proof and args.prefix > 0):
            parser.error("provide both files and a positive prefix")
        sys.path.insert(0, str(args.reader or source.parents[3] / "MettaKernel/Curriculum/Micromath"))
        from repack_micromath import read_proof
        header, steps = read_proof(args.proof.read_bytes())
        frontier, grants, goal = snapshot(args.snapshot.read_bytes(), header)
        check(args.client, theory, frontier, grants, steps, goal, args.prefix)


if __name__ == "__main__":
    main()
