#!/usr/bin/env python3
"""Compare reviewing each theorem separately with asking for their conjunction.

The reviewer is started and warmed once. Times include I/O, parsing,
checking and replies, not the construction of the submitted bytes.
A batch gives one verdict. It cannot replace individual receipts.
"""
import argparse
import json
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter_ns

from cetta import Engine, Symbol
from cetta.conversion import _wire


def requests(n):
    source = Path(__file__).resolve().parents[2] / "examples/relay/family_review.metta"
    with Engine(language="relay") as e:
        e.load(source)
        sig, = e.eval("&whole").to_python()
        if sig[0] != Symbol("Declarations") or len(sig) != 6:
            raise ValueError("the example did not supply all five declarations")

        def client(i, device):
            k = i % 8
            arg = "(succ " * k + "zero" + ")" * k
            term, = e.eval(f"(quote (Has (Ref latest {arg}) (Series {device} (succ zero))))").to_python()
            return term

        def packet(items):
            wire = _wire((Symbol("Formation"), 128, sig, *items))
            return (json.dumps(wire, separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")

        clients = [client(i, "gauge") for i in range(n)]
        return ([packet([c]) for c in clients], [packet(clients)],
                [packet([*clients[:-1], client(n - 1, "clock")])])


def computations(n):
    source = Path(__file__).resolve().parents[2] / "examples/relay/induction_review.metta"
    with Engine(language="relay") as e:
        e.load(source)
        def one(name):
            value, = e.eval(name).to_python()
            return value
        block = one("&family")
        ops = one("&ops")
        impl = one("&implementation")
        _, term, _ = one("&client")
        op, family, params, motive, cases, _, _ = term

        def question(i, wrong=False):
            sensor = "zero" if not i % 2 else "(succ zero)"
            key = one(f"(quote {sensor})")
            value = (Symbol("begin"), Symbol("Nat"), key)
            count = Symbol("zero")
            for _ in range((i // 2) % 8):
                value = Symbol("counted"), Symbol("Nat"), key, value
                count = Symbol("succ"), count
            if wrong:
                count = Symbol("succ"), count
            indices = Symbol("Indices"), key
            subject = op, family, params, motive, cases, indices, value
            ty = one(f"(quote (Sigma id Nat (Sigma n Nat (Id Nat id {sensor}))))")
            expected = Symbol("Pair"), key, (Symbol("Pair"), count, (Symbol("Refl"), key))
            return Symbol("At"), subject, expected, ty

        def packet(items):
            wire = _wire((Symbol("Elimination"), 384, block, ops, (Symbol("Compute"), impl, *items)))
            return (json.dumps(wire, separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")

        clients = [question(i) for i in range(n)]
        return ([packet([c]) for c in clients], [packet(clients)],
                [packet([*clients[:-1], question(n - 1, True)])])


def submit(proc, lines, want):
    t = perf_counter_ns()
    for line in lines:
        proc.stdin.write(line)
        proc.stdin.flush()
        result = proc.stdout.readline()
        if result != want:
            raise RuntimeError(f"expected {want!r}, received {result!r}")
    return perf_counter_ns() - t


def measured(command, cwd, lines, want):
    run = subprocess.run(["perf", "stat", "-x,", "-e", "instructions:u", "--",
                          "/usr/bin/time", "-f", "peak=%M", *command],
                         cwd=cwd, input=b"".join(lines), capture_output=True, check=True)
    if run.stdout != want * len(lines):
        raise RuntimeError(f"incorrect review: {run.stdout[-160:]!r}")
    log = run.stderr.splitlines()
    peak = next(int(line[5:]) for line in log if line.startswith(b"peak="))
    steps = next(int(line.split(b",")[0]) for line in log if b",instructions:u," in line)
    return steps, peak


def cold(command, opts, tasks, success):
    # Both sides use one process, one input stream and the same
    # successful obligations. Include launching the receiver.
    print("clients grouping input_bytes user_instructions peak_KiB")
    for n, (singles, together, _) in tasks:
        comparisons = [("individual", singles, []), ("joint", together, [])]
        for i in range(opts.repeat):
            for _, lines, observations in comparisons[::1 if i % 2 == 0 else -1]:
                observations.append(measured(command, opts.lean_project, lines, success))
        for name, lines, observations in comparisons:
            print(n, name, sum(map(len, lines)), *(median(c) for c in zip(*observations)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--repeat", type=int, default=5)
    parser.add_argument("--sizes", type=int, nargs="+", default=[1, 8, 32])
    parser.add_argument("--computations", action="store_true", help="check the symbolic induction equations as well")
    parser.add_argument("--counters", action="store_true", help="full process counts via perf and GNU time")
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if min(*args.sizes, args.repeat) < 1:
        parser.error("positive repeats and sizes required")
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_formation.lean"]
    produce, success = (computations, b"Computes\n") if args.computations else (requests, b"Checked\n")
    tasks = [(n, produce(n)) for n in args.sizes]
    if args.counters:
        return cold(command, args, tasks, success)
    print("clients grouping input_bytes median_us")
    with subprocess.Popen(command, cwd=args.lean_project, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        for n, (singles, together, stale) in tasks:
            submit(proc, stale, b"Unresolved\n")
            submit(proc, singles, success)
            submit(proc, together, success)
            comparisons = [("individual", singles, []), ("joint", together, [])]
            for i in range(args.repeat):
                for _, lines, times in comparisons[::1 if i % 2 == 0 else -1]:
                    times.append(submit(proc, lines, success))
            for name, lines, times in comparisons:
                print(n, name, sum(map(len, lines)), round(median(times) / 1000), flush=True)
        proc.stdin.close()
        if proc.stdout.read() or proc.wait():
            raise RuntimeError("unexpected reviewer output or exit status")


if __name__ == "__main__":
    main()
