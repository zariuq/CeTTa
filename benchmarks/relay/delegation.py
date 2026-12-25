#!/usr/bin/env python3
"""Cost of reviewing a recurring request under a stable declaration revision.

The owner repeatedly circulates one token. Compare fresh issuance, a
cooperative caller rechecking a proof before using a plain grant, and
retaining a checked grant. Every iteration must take and replace the
token, not replay an old proposal. The observations coincide here; after
a declaration edit or with another caller the authority contracts differ.
"""
import argparse
from pathlib import Path
import statistics

from normalize import measure


def workload(mode, length, rounds):
    gs = "(nil (Pi s Nat Vote))"
    for _ in range(length):
        gs = f"(cons (Pi s Nat Vote) (Ref accept) {gs})"
    source = f"""!(import! &self lists (cons nil))
!(import! &self policy)
!(import! &self policy (approve Clearance pass Vote))
(: accept (Definition (Pi s Nat Vote) (fn s pass)))
!(bind! &circuit (world:new (quote ((Turn zero)))))
!(bind! &rule (quote (Rule (take (Turn zero)) (Turn zero))))
!(bind! &gates (quote {gs}))
(= (issue) (policy:grant &circuit Nat zero &gates &rule))
(= (cycle:advance $g) (commit $g (propose $g)))
"""
    want = ["()"] * 6
    if mode == "recheck":
        source += """!(bind! &raw (world:grant &circuit &rule))
(= (cycle:checked $gs)
   (case (type:check (Ref approve Nat zero $gs (Refl pass)) (Ref Clearance Nat zero $gs))
     (((Checked $T) (cycle:advance &raw)) ($other $other))))
"""
        want.append("()")
        action = "!(cycle:checked &gates)"
    elif mode == "retain":
        source += "!(bind! &g (issue))\n"
        want.append("()")
        action = "!(cycle:advance &g)"
    else:
        action = "!(cycle:advance (issue))"
    source += (action + "\n") * rounds + "!(world:facts &circuit)\n"
    want.extend(["(Committed ((Turn zero)))"] * rounds + ["((Turn zero))"])
    return source, "".join(f"[{line}]\n" for line in want)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    binary = opts.binary.resolve(strict=True)
    print("gates rounds mode instructions peak_KiB")
    for length, rounds in ((1, 1), (1, 64), (6, 64), (12, 64)):
        samples = {"reissue": [], "recheck": [], "retain": []}
        for i in range(opts.repeat):
            for mode in list(samples)[::1 if i % 2 == 0 else -1]:
                samples[mode].append(measure(binary, *workload(mode, length, rounds)))
        for mode, results in samples.items():
            print(length, rounds, mode, *(statistics.median(c) for c in zip(*results)))


if __name__ == "__main__":
    main()
