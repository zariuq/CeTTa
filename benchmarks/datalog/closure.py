#!/usr/bin/env python3
"""Independent closure benchmarks for the Alien Datalog inputs.

Source of the problem definitions, seeds, and published answer digests:
https://github.com/alienlang/alien/tree/5b1269ae06e839da9b4d816f4f29e9a495506fb0/bench/datalog
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

# The same positive rules generate ordinary MeTTa and Transform programs.
# The independent reference uses bit vectors and the structure of each problem.
RULES = {
    "tc": [("tc XY", "edge XY"), ("tc XZ", "tc XY", "edge YZ")],
    "andersen": [
        ("assign XY", "base_assign XY"), ("pts XH", "alloc XH"),
        ("pts XH", "assign XY", "pts YH"),
        ("assign XZ", "load XY", "pts YZ"),
        ("assign ZY", "store XY", "pts XZ"),
    ],
    "sg": [
        ("sg XY", "flat XY"), ("sg XY", "up XA", "sg AB", "down BY"),
        ("reach X", "root X"), ("reach Y", "reach X", "up XY"),
    ],
}
DIGESTS = {
    "tc": "c5a435cd9b277d8be7e8c7cce4bd0492f0a7ff1149424fc9362188ff87feefe9",
    "andersen": "aad16532448821ad44cd09a1cd7f53d829726f9f0c4c4189a68dfcc36e3fbdce",
    "sg": "cfe33356e7163d3c370648f82715f047e3e290ddcace491507502284a630aa4c",
}
SCALES = {"small": (32, 24, 6, 4), "medium": (160, 120, 24, 8),
          "published": (630, 490, 80, 12)}


def draws(state):
    while True:
        state = (1103515245 * state + 12345) % (1 << 31)
        yield state


def fixture(name, scale):
    n, size, width, layers = SCALES[scale]
    if name == "tc":
        stream = draws(42)
        for _ in range(1350 * n // 630):
            u = next(stream) % (n - 1)
            v = u + 1 + next(stream) % 22
            if v < n:
                yield "edge", u, v
    elif name == "andersen":
        stream = draws(12345)
        for x in range(size):
            obj, forward, alias, load, store = (next(stream) for _ in range(5))
            if obj % 3 != 2:
                yield "alloc", x, obj % size
            if x + 1 < size and forward % 10 < 7:
                yield "base_assign", x + 1, min(x, forward % size)
            if alias % 5 < 2:
                yield "base_assign", x, alias % size
            if load % 4 == 0:
                yield "load", x, load % size
            if store % 4 == 0:
                yield "store", x, store % size
    else:
        stream = draws(777)
        top = width * (layers - 1)
        for x in range(width * layers):
            yield "node", x
        for x in range(top):
            for _ in range(2):
                parent = (x // width + 1) * width + next(stream) % width
                yield "up", x, parent
                yield "down", parent, x
        for x in range(top, top + width):
            yield "flat", x, x
        yield "root", 0
        yield "root", 1


def bits(mask):
    while mask:
        item = mask & -mask
        yield item.bit_length() - 1
        mask ^= item


def pairs(name, rows):
    return {(name, x, y) for x, row in enumerate(rows) for y in bits(row)}


def oracle(name, inputs):
    tables = defaultdict(set)
    for rel, *row in inputs:
        tables[rel].add(tuple(row))
    n = 1 + max(x for _, *row in inputs for x in row)

    def matrix(rel):
        m = [0] * n
        for a, b in tables[rel]:
            m[a] |= 1 << b
        return m

    if name == "tc":
        reach = matrix("edge")
        for a, b in sorted(tables["edge"], reverse=True):
            reach[a] |= reach[b]
        return pairs("tc", reach)
    if name == "andersen":
        points, assign = matrix("alloc"), matrix("base_assign")
        while True:
            before = points[:], assign[:]
            for x, y in tables["load"]:
                assign[x] |= points[y]
            for x, y in tables["store"]:
                for z in bits(points[x]):
                    assign[z] |= 1 << y
            for x, sources in enumerate(assign):
                for y in bits(sources):
                    points[x] |= points[y]
            if before == (points, assign):
                return pairs("pts", points) | pairs("assign", assign)
    sg, children = matrix("flat"), matrix("down")
    live = {x for x, in tables["root"]}
    for x, y in sorted(tables["up"]):
        if x in live:
            live.add(y)
    for x, parent in sorted(tables["up"], reverse=True):
        for other in bits(sg[parent]):
            sg[x] |= children[other]
    missing = {x for x, in tables["node"]} - live
    all_pairs = pairs("sg", sg)
    return (all_pairs | {("unreachable", x) for x in missing} |
            {("sg_unreach", x, y) for _, x, y in all_pairs
             if x != y and x in missing and y in missing})


def paths(edges):
    """Count nonempty paths by pair in a DAG, using arbitrary precision."""
    following = defaultdict(lambda: defaultdict(int))
    for _, x, y in sorted(set(edges), reverse=True):
        if x >= y:
            raise ValueError("fixture order is not topological")
        following[x][y] += 1
        for z, count in following[y].items():
            following[x][z] += count
    return {(x, y): count for x, row in following.items() for y, count in row.items()}


def check_withdrawal(inputs):
    before = paths(inputs)
    removed = ("edge", 115, 128)
    changed = [e for e in inputs if e != removed]
    after = paths(changed)
    if (before.keys() != after.keys() or len(before) != 125510 or
            sum(before.values()) != 94992300700489662990 or
            sum(after.values()) != 74433923450571875710 or
            sum(before[k] != after[k] for k in before) != 33600 or
            before[115, 128] != 2 or after[115, 128] != 1 or
            not {("edge", 115, 124), ("edge", 124, 125), ("edge", 125, 128)} <= set(changed)):
        raise ValueError("path support changed unexpectedly")
    return changed


def canonical(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in sorted(rows))


def atom(term):
    rel, variables = term.split()
    return f"({rel} " + " ".join("$" + v for v in variables) + ")"


def metta(name, inputs, route, fuel):
    lines = ["!(bind! &facts (new-space set))"]
    lines.extend("!(add-atom &facts (" + " ".join(map(str, fact)) + "))" for fact in inputs)
    rules, bodies = [], []
    for i, (head, *premises) in enumerate(RULES[name]):
        read = " ".join(map(atom, premises))
        pat = read if len(premises) == 1 else f"(, {read})"
        rules.append(f"(rule r{i} (read {read}) (make {atom(head)}))")
        bodies.append(f"($s{i} (collapse (match &facts {pat} (add-atom &facts {atom(head)}))))")
    if route == "transform":
        lines.append(f"!(saturate &facts ({' '.join(rules)}) {fuel})")
    else:
        lines.extend(["(= (fixed-point-size) (count-atoms &facts))",
                      "(= (step $budget) (if (== $budget 0) fuel-exhausted "
                      f"(let* (($old (fixed-point-size)) {' '.join(bodies)}) "
                      "(if (== $old (fixed-point-size)) complete (step (- $budget 1))))))",
                      f"!(step {fuel})"])
    # Negation is evaluated only against completed, positive strata.
    if name == "sg":
        lines.extend([
            "!(collapse (match &facts (node $x) (case (match &facts (reach $x) True) "
            "((Empty (add-atom &facts (unreachable $x))) ($v (empty))))))",
            "!(collapse (match &facts (, (sg $x $y) (unreachable $x) (unreachable $y)) "
            "(if (== $x $y) (empty) (add-atom &facts (sg_unreach $x $y)))))"])
    outputs = {"tc": ["tc XY"], "andersen": ["assign XY", "pts XY"],
               "sg": ["sg XY", "sg_unreach XY", "unreachable X"]}
    for term in outputs[name]:
        lines.append(f"!(collapse (match &facts {atom(term)} (answer {atom(term)})))")
    return "\n".join(lines) + "\n"


def export(directory, name, inputs, source, output):
    """Emit the same input sequence for all runners, including duplicates."""
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "closure.metta").write_text(source)
    (directory / "expected.txt").write_text(output)
    (directory / (name + ".dat")).write_text(
        "".join(" ".join(map(str, row)) + "\n" for row in inputs))
    tables = defaultdict(list)
    for rel, *row in inputs:
        tables[rel].append(row)
    for rel, rows in tables.items():
        (directory / (rel + ".facts")).write_text(
            "".join("\t".join(map(str, row)) + "\n" for row in rows))

    def literal(term):
        rel, fields = term.split()
        return f"{rel}({','.join(fields)})"

    arities = {term.split()[0]: len(term.split()[1])
               for rule in RULES[name] for term in rule}
    outputs = {r[0].split()[0] for r in RULES[name]}
    if name == "sg":
        arities.update(node=1, unreachable=1, sg_unreach=2)
        outputs = {"sg", "unreachable", "sg_unreach"}
    lines = []
    for rel, arity in sorted(arities.items()):
        columns = ", ".join(f"c{i}:number" for i in range(arity))
        lines.append(f".decl {rel}({columns})")
        if rel in tables:
            lines.append(f".input {rel}")
        if rel in outputs:
            lines.append(f".output {rel}")
    for head, *reads in RULES[name]:
        lines.append(literal(head) + " :- " + ", ".join(map(literal, reads)) + ".")
    if name == "sg":
        lines.extend(["unreachable(X) :- node(X), !reach(X).",
                      "sg_unreach(X,Y) :- sg(X,Y), unreachable(X), unreachable(Y), X != Y."])
    (directory / "closure.dl").write_text("\n".join(lines) + "\n")
    return outputs


def external(args, name, inputs, source, output):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        exports = export(folder, name, inputs, source, output)
        if args.souffle:
            subprocess.run([args.souffle.resolve(), "-j", "1", "-F", folder, "-D", folder,
                            folder / "closure.dl"], timeout=args.timeout, check=True)
            actual = [(rel, *map(int, row.split())) for rel in exports
                      for row in (folder / (rel + ".csv")).read_text().splitlines()]
            if canonical(actual) != output:
                raise ValueError("Soufflé output mismatch")
        if args.alien:
            result = folder / "alien.txt"
            subprocess.run([args.alien.resolve(), name, folder, "1", result],
                           timeout=args.timeout, check=True)
            if result.read_text() != output:
                raise ValueError("Alien output mismatch")


def evaluate(binary, dialect, source, expected, limit):
    start = time.monotonic()
    run = subprocess.run([binary, "--lang", dialect, "--profile", "extended", "/dev/stdin"],
                         input=source, text=True, capture_output=True, timeout=limit)
    elapsed = time.monotonic() - start
    if run.returncode or "(Error " in run.stdout or not re.search(
            r"^\[?complete\]?$", run.stdout, re.M):
        raise ValueError((run.returncode, run.stdout[-240:], run.stderr[-240:]))
    rows = [(rel, *map(int, args.split())) for rel, args in
            re.findall(r"\(answer \(([a-z_]+) ([0-9 ]+)\)\)", run.stdout)]
    if len(rows) != len(expected) or set(rows) != expected:
        raise ValueError((len(rows), len(expected), list(set(rows) ^ expected)[:5]))
    return elapsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scale", choices=SCALES, default="small")
    parser.add_argument("--workload", choices=RULES, action="append")
    parser.add_argument("--cetta", type=Path)
    parser.add_argument("--lang", choices=["petta", "he"], default="petta")
    parser.add_argument("--route", choices=["equations", "transform"], default="transform")
    parser.add_argument("--timeout", type=float)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--souffle", type=Path)
    parser.add_argument("--alien", type=Path, help="built datalog_alien executable")
    args = parser.parse_args()
    for name in args.workload or RULES:
        inputs = list(fixture(name, args.scale))
        cases = [(name, inputs)]
        if name == "tc" and args.scale == "published":
            cases.append(("withdrawal", check_withdrawal(inputs)))
        for label, rows in cases:
            expected = oracle(name, rows)
            output = canonical(expected)
            digest = hashlib.sha256(output.encode()).hexdigest()
            if args.scale == "published" and digest != DIGESTS[name]:
                raise ValueError((label, digest))
            summary = dict(workload=label, scale=args.scale, rows=len(expected), sha256=digest)
            source = metta(name, rows, args.route, len(expected) + len(rows) + 1)
            if args.emit:
                export(args.emit / label, name, rows, source, output)
            if args.alien or args.souffle:
                external(args, name, rows, source, output)
            if args.cetta:
                seconds = evaluate(args.cetta.resolve(), args.lang, source, expected, args.timeout)
                summary.update(dialect=args.lang, route=args.route, seconds=seconds)
            print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()
