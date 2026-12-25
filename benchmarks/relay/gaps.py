"""When does a memory with gaps pay? Random walks with more and more names.

A memory is exported as a program: a table for the calls on its names, then the
laws for every situation. A step inside the table is one look at it. A step at
a gap is answered by the laws. How many steps start or end outside the names is
counted on the walk itself.

  arrangements  four things in a row, three swaps of neighbours. The laws
                rewrite words of swaps, so a step without the table is long.
  consent       grants that can be withdrawn. One law answers a step, so a
                table has nothing to save, and none is complete.
"""
import argparse
from pathlib import Path
import random
import subprocess

from normalize import measure

SWAPS = {"a": (1, 0, 2, 3), "b": (0, 2, 1, 3), "c": (0, 1, 3, 2)}
WORLDS = {
    "arrangements": ("(= (a (a $x)) $x) (= (b (b $x)) $x) (= (c (c $x)) $x) (= (a (c $x)) (c (a $x))) "
                     "(= (a (b (a $x))) (b (a (b $x)))) (= (b (c (b $x))) (c (b (c $x))))",
                     (0, 1, 2, 3), {e: lambda s, p=p: tuple(s[i] for i in p) for e, p in SWAPS.items()}),
    "consent": ("(= (w (g $x)) $x) (= (w (o)) (o))",
                0, {"g": lambda s: s + 1, "w": lambda s: max(0, s - 1)})}


def walk(start, moves, steps):
    """Random events, the situations they lead through, and a word for each."""
    rng = random.Random(41)
    events, at = [rng.choice(sorted(moves)) for _ in range(steps)], [start]
    for e in events:
        at.append(moves[e](at[-1]))
    word, todo = {start: "(o)"}, [start]
    while todo and set(at) - set(word):
        s = todo.pop(0)
        for e, move in moves.items():
            if move(s) not in word:
                word[move(s)] = f"({e} {word[s]})"
                todo.append(move(s))
    return events, at, word


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--steps", type=int, default=4000)
    parser.add_argument("--arrangements", type=int, nargs="*", default=[1, 4, 9, 15, 20, 23, 24])
    parser.add_argument("--consent", type=int, nargs="*", default=[1, 5, 17])
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print("world names gaps outside_percent instructions_per_step build_instructions build_peak_KiB")
    for world, (rules, start, moves) in WORLDS.items():
        events, at, word = walk(start, moves, args.steps)
        last, other = word[at[-1]], next(word[s] for s in word if s != at[-1])
        for size in getattr(args, world):
            named = set(list(word)[:size])  # the nearest ones
            gaps = [(e, s) for s in named for e, move in moves.items() if move(s) not in named]
            build = (f"!(import! &self memory)\n!(bind! &m (memory:keep (quote ({rules})) "
                     f"(quote ({' '.join(word[s] for s in word if s in named)})) s 1000))\n"
                     "!(size-atom (memory:gaps &m))\n!(memory:program &m)\n")
            shown = subprocess.run([binary, "--lang", "relay", "--expr", build],
                                   text=True, capture_output=True, check=True).stdout
            made, peak = measure(binary, build, shown)
            *_, known, program = shown.splitlines()
            assert known == f"[{len(gaps)}]", (known, gaps)
            source = (f"!(foldl-atom (quote {program[1:-1]}) () $done $e (add-atom &self $e))\n"
                      "(= (go $events) (foldl-atom $events (o) $s $e ($e $s)))\n"
                      f"!(let $s (go (quote ({{}}))) (End (== $s {last}) (== $s {other})))")
            still, all_steps = (
                measure(binary, source.format(" ".join(events[:n])),
                        f"[()]\n[(End {word[at[n]] == last} {word[at[n]] == other})]\n")[0]
                for n in (0, len(events)))
            out = sum(not {a, b} <= named for a, b in zip(at, at[1:]))
            print(world, size, len(gaps), round(100 * out / len(events), 1),
                  round((all_steps - still) / len(events)), made, peak, flush=True)


if __name__ == "__main__":
    main()
