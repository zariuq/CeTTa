#!/usr/bin/env python3
"""Compare individual and shared declaration replay at identical observations.

PYTHONPATH=python:tests/relay supplies CeTTa and the independent workload.
The same complete article digests are computed in both modes. Warm times
include packet construction, hashing, I/O and kernel checking; counters
measure the receiver including process startup on prepared input.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter_ns

from cetta import Engine, Symbol
from cetta.conversion import _wire, contract_payload, kernel_payload
from check_lean_contract import portfolio, setup, YES
from check_lean_kernel import tables, OK
from formation import measured


def readings(batch):
    if batch[0][0] == Symbol("EquationContract"):
        return contract_payload, YES
    return kernel_payload, OK


def encode(batch, share):
    lines = [json.dumps(_wire(item), ensure_ascii=True, separators=(",", ":")) for item in batch]
    keys = [sha256(line.encode("ascii")).digest() for line in lines]
    text = readings(batch)[0](batch, lines) if share else "\n".join(lines) + "\n"
    return text.encode("ascii"), keys


def warm(proc, batch, share, keys):
    start = perf_counter_ns()
    wire, hashes = encode(batch, share)
    proc.stdin.write(wire)
    proc.stdin.flush()
    verdicts = [proc.stdout.readline() for _ in batch]
    elapsed = perf_counter_ns() - start
    if hashes != keys or verdicts != [(readings(batch)[1] + "\n").encode("ascii")] * len(batch):
        raise AssertionError("incorrect warm review")
    return (elapsed / 1e6,)


def compare(args, program, batch, proc):
    _, keys = encode(batch, False)
    pairs = [("separate", False, []), ("shared", True, [])]
    for i in range(args.repeat):
        for _, share, samples in pairs[::1 if i % 2 == 0 else -1]:
            if proc:
                samples.append(warm(proc, batch, share, keys))
            else:
                wire, _ = encode(batch, share)
                expected = (readings(batch)[1] + "\n").encode("ascii") * len(batch)
                samples.append(measured(program, args.lean_project, [wire], expected))
    for label, share, samples in pairs:
        print(len(batch), label, len(encode(batch, share)[0]),
              *(round(median(c), 3) for c in zip(*samples)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--sizes", type=int, nargs="+", default=[1, 8, 81])
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--counters", action="store_true")
    parser.add_argument("--contracts", action="store_true",
                        help="compare distinct methods for one checked output family")
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.repeat < 1 or min(args.sizes) < 1 or max(args.sizes) > 81:
        parser.error("positive repeats and 1 to 81 tables required")
    if args.contracts:
        script = "scripts/relay_equation_contract.lean"
        with Engine(language="relay") as e:
            setup(e)
            corpus = portfolio(e, max(args.sizes))
    else:
        script = "scripts/relay_kernel.lean"
        corpus = list(tables())
    command = args.lean_command or ["lake", "env", "lean", "--run", script]
    if args.counters:
        print("tables mode bytes user_instructions peak_KiB")
        for size in args.sizes:
            compare(args, command, corpus[:size], None)
        return
    print("tables mode bytes median_ms")
    with subprocess.Popen(command, cwd=args.lean_project, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        warm(proc, corpus[:1], False, encode(corpus[:1], False)[1])
        for size in args.sizes:
            compare(args, command, corpus[:size], proc)
        proc.stdin.close()
        if proc.stdout.read() or proc.wait():
            raise RuntimeError("unexpected reviewer output or exit status")


if __name__ == "__main__":
    main()
