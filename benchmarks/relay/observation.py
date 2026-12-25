"""One depth question before and after the last row of a shared graph changes."""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


PRELUDE = """!(import-as! &self evidence ev)
!(import! &self set)
(= (depth:tree $rows $root $d)
    (if (== $d 0) Tip
      (Branch (ev:union ()
        (map-atom (index-atom $rows $root) $i (depth:tree $rows $i (- $d 1)))))))
(= (depth:direct (Picture $x $xs) (Picture $y $ys) $d)
    (== (depth:tree $xs $x $d) (depth:tree $ys $y $d)))
(= (depth:shared $x $y $d)
    (== (set:distinguish (Depth $d) (set:interpret $x aczel) (set:interpret $y aczel))
        (AgreeThrough $d)))
"""


def graph(n, fanout, changed):
    # Each successor is a distinct node, not a duplicate port.
    # Every node at the next level is shared by the previous level.
    rows = []
    for level in range(n):
        start = 1 + level * fanout
        row = "(" + " ".join(map(str, range(start, start + fanout))) + ")"
        rows.extend([row] * (1 if level == 0 else fanout))
    for _ in range(fanout):
        rows.append(f"({len(rows)})" if changed else "()")
    return f"(Picture 0 ({' '.join(rows)}))"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--depths", type=int, nargs="+", default=[2, 8, 12, 13])
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("depth fanout route instructions peak_KiB")
    for n in args.depths:
        for fanout in [1, 2]:
            left = graph(n, fanout, False)
            right = graph(n, fanout, True)
            # Making the leaf point to itself first differs at n+1.
            for route in ["direct", "shared"]:
                src = PRELUDE + f"!(depth:{route} {left} {right} {n})\n!(depth:{route} {left} {right} {n+1})"
                data = [measure(binary, src, "[()]\n[()]\n[True]\n[False]\n") for _ in range(args.repeat)]
                print(n, fanout, route, *(median(xs) for xs in zip(*data)), flush=True)


if __name__ == "__main__":
    main()
