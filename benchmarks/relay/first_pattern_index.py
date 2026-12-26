#!/usr/bin/env python3
"""Measure first-pattern match indexing across path, join, module, and control workloads.

Compares executables on identical inputs, verifying exact observed outputs on
every sample and reporting median user instructions, IQR, and peak RSS KiB.
Includes honest no-benefit and invalidation-churn controls alongside wins.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median, quantiles
import tempfile

from normalize import measure


def path_walk(n_edges, hops):
    lines = [f"(edge {i} {i + 1})" for i in range(n_edges)]
    lines += [
        "(= (walk $u $k) (if (== $k 0) $u "
        "(let $v (match &self (edge $u $v) $v) (walk $v (- $k 1)))))",
        f"!(walk 0 {hops})",
    ]
    return "\n".join(lines), f"[{hops}]\n"


def append_walk(n_edges, hops):
    lines = [f"(edge {i} {i + 1})" for i in range(n_edges)]
    lines += [
        "(= (visit-walk $u $k) (if (== $k 0) $u "
        "(let $_ (add-atom &self (seen $u)) "
        "(let $v (match &self (edge $u $v) $v) (visit-walk $v (- $k 1))))))",
        f"!(visit-walk 0 {hops})",
    ]
    return "\n".join(lines), f"[{hops}]\n"


def two_hop_repeated(n_edges, queries):
    lines = [f"(edge {i} {i + 1})" for i in range(n_edges)]
    lines += [
        "(= (two-hop $u) (match &self (, (edge $u $v) (edge $v $w)) $w))",
        "(= (sum-hops $k $acc) (if (== $k 0) $acc "
        "(sum-hops (- $k 1) (+ $acc (two-hop $k)))))",
        f"!(sum-hops {queries} 0)",
    ]
    expected = sum(k + 2 for k in range(1, queries + 1))
    return "\n".join(lines), f"[{expected}]\n"


def sibling_ctx_walk(n_edges, hops):
    lines = [f"(edge {i} {i + 1})" for i in range(n_edges)]
    lines += [
        "(= (apply-ctx $c $x) (ctx $c $x))",
        "(other (ctx (Contextual 0 1)) hidden)",
        "(= (walk $u $k) (if (== $k 0) $u "
        "(let $v (match &self (edge $u $v) $v) (walk $v (- $k 1)))))",
        f"!(walk 0 {hops})",
    ]
    return "\n".join(lines), f"[{hops}]\n"


def module_path_walk(folder, n_edges, hops):
    mod = folder / "graph_mod.metta"
    mod.write_text("".join(f"(edge {i} {i + 1})\n" for i in range(n_edges)))
    prog = folder / "walk_mod.metta"
    prog.write_text("\n".join([
        '!(import! &self "graph_mod.metta")',
        "(= (walk $u $k) (if (== $k 0) $u "
        "(let $v (match &self (edge $u $v) $v) (walk $v (- $k 1)))))",
        f"!(walk 0 {hops})",
    ]) + "\n")
    return prog, f"[()]\n[{hops}]\n"


def oneshot_selective(n_edges):
    lines = [f"(edge {i} {i + 1})" for i in range(n_edges)]
    lines.append("!(match &self (edge 42 $v) $v)")
    return "\n".join(lines), "[43]\n"


def wildcard_scan(n_edges, queries):
    lines = [f"(edge {i} {i + 1})" for i in range(n_edges)]
    lines += [
        "(= (scan-all $k $acc) (if (== $k 0) $acc "
        "(scan-all (- $k 1) (+ $acc (count (reify (match &self (edge $u $v) $v)))))))",
        f"!(scan-all {queries} 0)",
    ]
    return "\n".join(lines), f"[{n_edges * queries}]\n"


def remove_churn(n_edges, rounds):
    lines = [f"(edge {i} {i + 1})" for i in range(n_edges)]
    lines += [
        "(scratch 0)",
        "(= (churn $k $acc) (if (== $k 0) $acc "
        "(let $_ (remove-atom &self (scratch 0)) "
        "(let $_ (add-atom &self (scratch 0)) "
        "(let $v (match &self (edge $k $v) $v) (churn (- $k 1) (+ $acc $v)))))))",
        f"!(churn {rounds} 0)",
    ]
    expected = sum(k + 1 for k in range(1, rounds + 1))
    return "\n".join(lines), f"[{expected}]\n"


def iqr(values):
    if len(values) < 4:
        return max(values) - min(values)
    q = quantiles(values, n=4)
    return q[2] - q[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    if opts.repeat <= 0:
        parser.error("use positive --repeat")
    binaries = [p.resolve(strict=True) for p in opts.binaries]
    for binary in binaries:
        print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("workload binary median_instructions iqr_instructions peak_KiB")
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        cases = [
            ("path_walk_500x200", *path_walk(500, 200)),
            ("path_walk_2000x400", *path_walk(2000, 400)),
            ("append_walk_1000x200", *append_walk(1000, 200)),
            ("two_hop_1000x100", *two_hop_repeated(1000, 100)),
            ("sibling_ctx_1000x200", *sibling_ctx_walk(1000, 200)),
            ("module_walk_1000x200", *module_path_walk(folder, 1000, 200)),
            ("ctrl_oneshot_2000", *oneshot_selective(2000)),
            ("ctrl_wildcard_500x20", *wildcard_scan(500, 20)),
            ("ctrl_remove_churn_500x40", *remove_churn(500, 40)),
        ]
        for name, source, expected in cases:
            samples = {b: [] for b in binaries}
            for rep in range(opts.repeat):
                order = binaries if rep % 2 == 0 else list(reversed(binaries))
                for binary in order:
                    samples[binary].append(measure(binary, source, expected))
            for binary, results in samples.items():
                ins = [r[0] for r in results]
                peaks = [r[1] for r in results]
                print(name, binary.name, int(median(ins)), int(iqr(ins)), int(median(peaks)), flush=True)


if __name__ == "__main__":
    main()
