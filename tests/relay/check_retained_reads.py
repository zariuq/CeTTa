#!/usr/bin/env python3
"""Compare retained two-leg reads with an independent multigraph observer."""
import argparse
from collections import Counter
from pathlib import Path
import random
import tempfile

from conformance import Relay


def network(seed, size):
    rng = random.Random(seed)
    nodes = range(9)
    rows = [(rng.choice(nodes), rng.choice(nodes)) for _ in range(size)]
    if seed % 2:
        rows[:2] = [(0, 3)]*2
    if seed % 5 == 0:
        rows = [(a or 1, b) for a, b in rows]
    return rows


def count(rows, start):
    # Each edge occurrence can serve either leg, including a self-loop.
    out = Counter(a for a, _ in rows)
    return sum(out[b] for a, b in rows if a == start)


def exercise(r, seed, size, edit, module):
    # A third of the roads may be those of a module.
    rows = network(seed, size)
    linked = rows[::3] if module else []
    own = [road for i, road in enumerate(rows) if not linked or i % 3]
    here, later = 0, (seed % 8) + 1
    visited = {here, *(b for a, b in rows if a == here)}
    added = [(edit, here), (edit, later)]
    first = count(rows, here)
    expected = count(rows + added, later)
    if linked:
        module.write_text("".join(f"(road {a} {b})\n" for a, b in linked))
    program = [f'!(import! &self "{module}")'] if linked else []
    program += [f"(road {a} {b})" for a, b in own]
    program += [
        "(= (paths $k) (count (reify (match &self (, (road $k $i) (road $i $j)) $j))))",
        f"!(bind! &s (search (amb (paths {here}) (paths {later}))))",
        "!(work:schedule &s dfs)", "!(take &s 1)",
        *(f"!(add-atom &self (road {a} {b}))" for a, b in added),
        "!(work:revalidate &s)", "!(take &s 1)"]
    wanted = ["()"]*(1 + bool(linked)) + ["dfs", f"(Page ({first}) more)", "()", "()"]
    if edit in visited:
        wanted.extend(["invalidated", "invalidated"])
    else:
        wanted.extend(["revalidated", f"(Page ({expected}) complete)"])
    r.check("\n".join(program), *wanted)
    return edit in visited


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--seeds", type=int, default=12)
    opts = parser.parse_args()
    if opts.seeds < 1:
        parser.error("supply a positive number of seeds")
    r = Relay(opts.binary)
    with tempfile.TemporaryDirectory() as folder:
        results = Counter(exercise(r, seed, size, edit, module)
                          for module in (None, Path(folder) / "roads.metta")
                          for size in (8, 15, 24, 64) for seed in range(opts.seeds) for edit in range(10))
    print(f"PASS: {results[False]} revalidated, {results[True]} refused; {r.count} observations")


if __name__ == "__main__":
    main()
