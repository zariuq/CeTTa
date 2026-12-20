#!/usr/bin/env python3
"""Replay stock proofs and disproofs, then check the readback in stock Micromath."""

import argparse
from pathlib import Path
import re
import struct
import subprocess
import sys

from check_micromath_history import ROOT, claim, compile_module, instructions, measure, snapshot


SYMBOL = re.compile(r'\("X"\)|\("Y"\)|\(\(Free "MmSymbol"\) "(\d+)"\)')
SUBSTITUTION = re.compile(r'\("Sub([12])" \(\) \((\d+) (\d+) (\d+) (\d+)\)\)')
TOOLS = (
    "build-axioms",
    "check-solution",
    "definitions/build-cantor-bernstein-challenge",
    "prover/prove-cantor-bernstein",
    "sat/build-challenge",
    "sat/disprove-model",
    "sat/prove-lrat",
)


def values(line):
    """Parse the actual four arguments of the emitted equality."""
    text = line.decode()
    fields = tuple(
        int(m.group(1)) if m.group(1) else int(m.group() == '("Y")') for m in SYMBOL.finditer(text)
    )
    if len(fields) != 4 or claim(fields) != text:
        raise ValueError(f"unexpected conclusion {text[:160]}")
    return fields


def readback(frontier, grants, commands, results):
    """Assign one fresh slot per publication, following each cited occurrence."""
    slots = [None] + list(range(len(grants)))
    next_slot = len(grants)
    for command, output in zip(commands, results, strict=True):
        label = command.split('"', 2)[1]
        if label == "OpaqueRule":
            if output != b"()":
                raise ValueError("opaque introduction published a theorem")
            frontier += 1
            yield 1, (frontier,)
            slots.append(None)
            continue
        out, f, x, y = values(output)
        if label == "DefineAsRule":
            frontier += 1
            if out != frontier:
                raise ValueError("definition did not introduce the next symbol")
            yield 2, (out, f, x, y, next_slot)
        elif label in ("Proj1Rule", "Proj2Rule"):
            yield (3 if label == "Proj1Rule" else 4), (x, y, next_slot)
        elif label == "ReflRule":
            yield 5, (out, next_slot)
        else:
            occurrence = SUBSTITUTION.fullmatch(command)
            if occurrence is None:
                raise ValueError(f"unrecognized step {command[:160]}")
            op, *parents = map(int, occurrence.groups())
            if any(not 0 < k < len(slots) or slots[k] is None for k in parents):
                raise ValueError("a citation needs an earlier theorem occurrence")
            yield op + 5, (*[slots[k] for k in parents], next_slot)
        slots.append(next_slot)
        next_slot += 1


def check_case(upstream, client, theory, observer, case, expected, work):
    from check_micromath_native import SET_FRAGMENTS, generate, stock_readout
    from repack_micromath import read_proof, write_proof

    directory = work / case
    directory.mkdir(exist_ok=True)
    axioms = directory / (case + "-axioms.umd" if case in SET_FRAGMENTS else "boolean.umd")
    subprocess.run([upstream / "build-axioms", *SET_FRAGMENTS.get(case, ["--boolean"]), axioms], check=True)
    dump, proof = directory / "challenge.umd", directory / "source.ump"
    generate(upstream, directory, case, dump, proof)
    pinned = tuple(stock_readout(upstream, observer, dump, proof, expected))
    data = dump.read_bytes()
    header, steps = read_proof(proof.read_bytes())
    frontier, grants, positive = snapshot(data, header)
    if expected == "challenge disproven":
        (falsehood,) = struct.unpack_from("<Q", data, 32 + 32 * len(grants))
        # A disproof supplies the two arguments exhibiting the counterexample.
        if pinned[:2] != (falsehood, positive[1]):
            raise ValueError("wrong challenge or countermodel role")
    elif pinned != positive:
        raise ValueError("the final stock assertion does not match the challenge")
    initial, *commands = instructions(frontier, grants, steps)
    request = (theory + "\n".join([initial, *commands, claim(pinned)]) + "\n").encode()
    full = measure(client, "full", request, min(32, len(commands)))
    checked = measure(client, "cited", request, len(commands))
    if not full or full != checked[: len(full)] or len(checked) != len(commands):
        raise ValueError("mismatch between whole-set and cited observations")

    # The source slot numbers have gone. Recover the commands and positions
    # only from the accepted rule instances and the claims they emitted.
    returned = directory / "returned.ump"
    stream = list(readback(frontier, grants, commands, checked))
    returned.write_bytes(write_proof(header, stream))
    if list(instructions(frontier, grants, stream)) != [initial, *commands]:
        raise ValueError("readback changed an occurrence, argument or ordered citation")
    if tuple(stock_readout(upstream, observer, dump, returned, expected)) != pinned:
        raise ValueError("readback changed the end sequent")

    broken = directory / "truncated.ump"
    broken.write_bytes(returned.read_bytes()[:-1])
    invalid = subprocess.run([upstream / "check-solution", dump, broken], capture_output=True)
    if invalid.returncode != 1 or invalid.stdout.strip() != b"invalid solution":
        raise ValueError("stock checker did not detect the missing end instruction")
    print(
        case,
        expected,
        len(checked),
        "firings, pinned",
        pinned,
        "source/readback bytes",
        proof.stat().st_size,
        returned.stat().st_size,
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--client", type=Path, default=ROOT / "runtime/tcalc/tcalc_set_history")
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    module = args.module.resolve(strict=True)
    project = module.parents[3]
    course = project / "MettaKernel/Curriculum/Micromath"
    upstream = (args.upstream or project.parent / "repos/Micromath").resolve()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    theory = compile_module(args.cetta.resolve(strict=True), module, work)
    # The observer links the checkout's sources. Refresh its tools from
    # the same sources so a format change cannot split the two readers.
    if (upstream / "Makefile").is_file() and (args.require_complete or
            all((upstream / tool).is_file() for tool in TOOLS)):
        subprocess.run(["make", "-C", upstream, *TOOLS], check=True)
    missing = [tool for tool in TOOLS if not (upstream / tool).is_file()]
    if not args.client.is_file():
        missing.append("the tcalc_set_history test client")
    if not (course / "check_micromath_native.py").is_file():
        missing.append("the Micromath curriculum")
    if missing:
        print("SKIP stock Micromath, missing " + ", ".join(missing))
        if args.require_complete:
            raise SystemExit(1)
        return
    sys.path.insert(0, str(course))
    from check_micromath_native import CASES, compile_adapter

    observer = compile_adapter(upstream, work / "observe")
    for case, verdict in CASES.items():
        check_case(upstream, args.client, theory, observer, case, verdict, work)


if __name__ == "__main__":
    main()
