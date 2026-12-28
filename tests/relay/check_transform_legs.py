"""Indexed Transform agrees with first-witness traversal in physical order."""
import argparse
from pathlib import Path
import random

from check_together import run


def selection(seed):
    rng = random.Random(seed)
    rows = [(rng.randrange(6), rng.randrange(9)) for _ in range(56)]
    stops = set(rng.sample(range(9), 3))
    rows += [rows[0], rows[0]]
    lines = [*(f"(Edge {k} {v})" for k, v in rows),
             *(f"(Stop {v})" for v in sorted(stops)), "!(bind! &dst (new-space))"]
    expected = []
    for q in range(8):
        k = rng.randrange(6)
        mode = "take" if q % 3 == 2 else "read"
        lines.append(f"!(reflect (transform &self (, ({mode} (Edge {k} $v)) "
                     "(read (Edge $v $w)) (absent (Stop $w))) (Hit $v $w) &dst))")
        chosen = next(((i, v, w) for i, (a, v) in enumerate(rows) if a == k
                       for j, (b, w) in enumerate(rows) if v == b and w not in stops and
                       (mode == "read" or i != j)), None)
        if chosen is not None:
            i, v, w = chosen
            expected.append(f"[(Hit {v} {w})]")
            if mode == "take":
                rows.pop(i)
    return "\n".join(lines), expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--against", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    for seed in range(48):
        program, expected = selection(seed)
        for engine in ([binary, args.against.resolve(strict=True)] if args.against else [binary]):
            got = run(engine, program)
            if got != expected:
                raise AssertionError((engine.name, seed, expected, got))
    base = "\n".join(f"(Edge {i} {i+1})" for i in range(36))
    control = base + """
!(bind! &dst (new-space))
!(reflect (transform &self (read (Edge 29 $x)) (Found $x) &dst))
!(add-atom &self (Edge $k newest))
!(reflect (transform &self (read (Edge 29 $x)) (Found $x) &dst))
!(reflect (transform &self (read (Edge 88 $x)) (Found $x) &dst))
!(remove-atom &self (Edge $k newest))
!(add-atom &self (ctx (Contextual 0 (Edge 70 77))))
!(reflect (transform &self (read (Edge 70 $x)) (Found $x) &dst))
!(add-atom &self (capture ($v) (Color $v)))
!(reflect (transform &self (read (Color red)) Chosen &dst))
!(reflect (transform &self (read (Color blue)) Impossible &dst))
!(match &self (Color $v) $v)
"""
    expected = ["[(Found 30)]", "[(Found 30)]", "[(Found newest)]",
                "[(Found 77)]", "[Chosen]", "[red]"]
    if run(binary, control) != expected:
        raise AssertionError(run(binary, control))
    # A variable occurrence ahead of exact facts must stay ahead even
    # when the index also has a rigid path to the same selection.
    early = "(Edge $v via-wild)\n" + base + """
!(bind! &dst (new-space))
!(reflect (transform &self (read (Edge 4 $w)) (Found $w) &dst))
!(reflect (transform &self (take (Edge 4 $w)) (Found $w) &dst))
!(reflect (transform &self (read (Edge 4 $w)) (Found $w) &dst))"""
    observed = run(binary, early)
    if observed != ["[(Found via-wild)]", "[(Found via-wild)]", "[(Found 5)]"]:
        raise AssertionError(observed)
    print("PASS: 384 selections, edits, contextual heads and committed captures")


if __name__ == "__main__":
    main()
