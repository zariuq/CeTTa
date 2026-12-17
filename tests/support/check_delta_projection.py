#!/usr/bin/env python3
"""Exercise set-only projection through round cuts, repetition and fallback."""

import os
from pathlib import Path
import re
import subprocess
import sys


RULES = """((rule initial (read (a $x)) (make (c $x) (d $x)))
            (rule both (read (c $x) (d $y))
               (make (p $x $y $x) (q $x tag) (done)))
            (rule result (read (p $x $y $x) (b $y)) (make (answer $x $y))))"""


def check(binary, lang, reference, nested):
    # Both c and d are new at the same cut. A nested second value forces the
    # scalar projection to withdraw after it could already have proposed rows.
    right = "(nested 2)" if nested else "2"
    source = f"""!(bind! &facts (new-space set))
!(add-atom &facts (a 1))
!(add-atom &facts (a {right}))
!(add-atom &facts (b {right}))
!(saturate &facts {RULES} 2)
!(collapse (match &facts (p $x $y $z) (row $x $y $z)))
!(count-atoms &facts)
!(saturate &facts {RULES} 0)
!(count-atoms &facts)
!(saturate &facts {RULES} 2)
!(collapse (match &facts (answer $x $y) (row $x $y)))
!(count-atoms &facts)
"""
    result = subprocess.run([binary, "--lang", lang, "--profile", "extended", "-e", source],
                            capture_output=True, check=True, text=True, timeout=30,
                            env=dict(os.environ, CETTA_EXEC_SATURATION_REFERENCE=reference))
    lines = result.stdout.strip().splitlines()[-8:]
    if lang == "he":
        lines = [line.removeprefix("[").removesuffix("]") for line in lines]
    expected = ["fuel-exhausted", "14", "fuel-exhausted", "14", "complete", "16"]
    field = r"(1|2|\(nested 2\))"
    values = ("1", right)
    if ([line for i, line in enumerate(lines) if i not in (1, 6)] != expected or
            sorted(re.findall(r"\(row " + " ".join([field] * 3) + r"\)", lines[1])) !=
            sorted((x, y, x) for x in values for y in values) or
            sorted(re.findall(r"\(row " + field + " " + field + r"\)", lines[6])) !=
            sorted((x, right) for x in values)):
        raise AssertionError((lang, reference, nested, result.stdout, result.stderr))


def check_insertion_at_cut(binary, lang, reference):
    # Both starts eventually agree. At one round after publication, only
    # the resumed computation has the previously derived path into 125.
    source = """!(bind! &left (new-space set))
!(bind! &right (new-space set))
(= (rounds $s $fuel)
  (saturate $s ((rule hop (read (link $a $b)) (make (reach $a $b)))
                (rule extend (read (reach $a $b) (link $b $c)) (make (reach $a $c)))) $fuel))
(= (observe $s) (collapse (match $s (reach $a $b) (pair $a $b))))
!(add-atom &left (link 115 124))
!(add-atom &left (link 124 125))
!(rounds &left 2)
!(observe &left)
!(add-atom &left (link 125 128))
!(rounds &left 1)
!(observe &left)
!(rounds &left 1)
!(add-atom &left (unrelated 17))
!(observe &left)
!(rounds &left 1)
!(add-atom &right (link 115 124))
!(add-atom &right (link 124 125))
!(add-atom &right (link 125 128))
!(rounds &right 1)
!(observe &right)
!(rounds &right 3)
!(observe &right)
"""
    p = subprocess.run([binary, "--lang", lang, "--profile", "extended", "-e", source],
                       text=True, capture_output=True, check=True, timeout=30,
                       env=dict(os.environ, CETTA_EXEC_SATURATION_REFERENCE=reference))
    trace = []
    for line in p.stdout.splitlines():
        if line.startswith("[") and line.endswith("]"):
            line = line[1:-1]
        if line in ("true", "()"):
            continue
        if line.startswith("((pair "):
            rows = re.findall(r"\(pair (\d+) (\d+)\)", line)
            if line != "(" + " ".join(f"(pair {x} {y})" for x, y in rows) + ")":
                raise AssertionError((lang, reference, line))
            trace.append(sorted((int(x), int(y)) for x, y in rows))
        else:
            trace.append(line)
    seed = [(115, 124), (124, 125), (125, 128)]
    prefix = sorted(seed[:2] + [(115, 125)])
    full = sorted(seed + [(115, 125), (115, 128), (124, 128)])
    if trace != ["fuel-exhausted", prefix, "fuel-exhausted", full, "complete",
                 full, "complete", "fuel-exhausted", seed, "complete", full]:
        raise AssertionError((lang, reference, trace))


def check_batches():
    """Enumerate paths directly on every marked five-vertex DAG."""
    from itertools import combinations, product
    from edge_delta import all_contributions

    vertices = range(5)
    candidates = list(combinations(vertices, 2))
    for labels in product(range(3), repeat=len(candidates)):
        edges = {e for e, flag in zip(candidates, labels) if flag}
        lost = {e for e, flag in zip(candidates, labels) if flag == 2}
        expected = dict.fromkeys(lost, 0)
        outgoing = {x: [] for x in vertices}
        for x, y in edges:
            outgoing[x].append(y)
        stack = [(x, None) for x in vertices]
        while stack:
            x, first = stack.pop()
            for y in outgoing[x]:
                owner = (x, y) if first is None and (x, y) in lost else first
                if owner is not None:
                    expected[owner] += 1
                stack.append((y, owner))
        actual = all_contributions(edges, batch=lost)
        if actual != expected:
            raise AssertionError((edges, lost, actual, expected))
    for edges, batch in [({(0, 0)}, set()), ({(0, 1)}, {(1, 2)})]:
        try:
            all_contributions(edges, batch=batch)
        except ValueError:
            continue
        raise AssertionError(("unqualified batch", edges, batch))
    print(f"PASS: {3 ** len(candidates)} DAGs with retained and withdrawn edges")


def check_repairs():
    """Compare every pair of directed graphs on three vertices, including loops."""
    from edge_delta import repair_paths

    vertices = range(3)
    arcs = [(x, y) for x in vertices for y in vertices]
    graphs = []
    for mask in range(1 << len(arcs)):
        graph = {e for i, e in enumerate(arcs) if mask & (1 << i)}
        # Warshall closure without reflexive initialization.
        reach = graph.copy()
        for z in vertices:
            reach.update({(x, y) for x, y in arcs if (x, z) in reach and (z, y) in reach})
        graphs.append((graph, reach))
    for old, before in graphs:
        for now, after in graphs:
            proof = repair_paths(old, now)
            if (proof is not None) != (before <= after):
                raise AssertionError((old, now, proof))
            if proof is not None:
                if set(proof) != old - now:
                    raise AssertionError("incomplete coverage of retractions")
                for (u, v), path in proof.items():
                    if (len(path) < 2 or path[0] != u or path[-1] != v or
                            not set(zip(path, path[1:])) <= now):
                        raise AssertionError((old, now, path))
    print(f"PASS: {len(graphs) ** 2} directed graph edits and replacement witnesses")


if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "benchmarks/datalog"))
    check_repairs()
    check_batches()
    for language in ("he", "petta"):
        for ordinary in ("0", "1"):
            check_insertion_at_cut(Path(sys.argv[1]).resolve(), language, ordinary)
            for structured in (False, True):
                check(Path(sys.argv[1]).resolve(), language, ordinary, structured)
    print("PASS: delta projection, duplicate columns, multiple conclusions and split budgets")
