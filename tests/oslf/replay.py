"""Replay the individual Transform steps exposed by the executable.

This checks the raw arrows at the chosen representatives. The modal
conclusion and the projection to an equation class are separate matters.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

from corpus import questions


def program(image, answer, listing):
    if listing["direction"] == "backward":
        result = image["inverse_transform"]
    else:
        result = image["transform"] + answer.get("definitions", "")
    return result + listing.get("provider", "") + "\n" + listing.get("parameters", "")


def check(runner, source, claim, expected):
    script = f"{source}(check-proof {claim})\n"
    p = subprocess.run([runner, "/dev/stdin"], input=script, text=True, timeout=30, capture_output=True)
    assert p.returncode == 0 and p.stdout.startswith(f"(proof {expected} "), (claim, p.stdout, p.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("runner", type=Path)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    binary, runner = args.oslf.resolve(), args.runner.resolve()
    totals = Counter()
    seen = set()
    for (name, flags), rows in questions(args.directory).items():
        src = args.directory / name
        image = json.loads(subprocess.check_output([binary, "--ntt", src], timeout=30))
        data = "".join(f"{formula} | {term} | {depth}\n" for _, _, formula, term, depth, _ in rows)
        out = subprocess.check_output([binary, "--batch", src, "threads=4", *flags],
                                      text=True, input=data, timeout=120)
        assert len(out.splitlines()) == len(rows)
        for answer in map(json.loads, out.splitlines()):
            forward = {l["term"]: l for l in answer["observations"] if l["direction"] == "forward"}
            for w in answer.get("predecessor_witnesses", []):
                targets = forward[w["predecessor"]]["targets"]
                assert targets[w["forward_edge"]] == w["target"]
            for listing in answer["observations"]:
                assert len(listing["edges"]) == len(listing["targets"])
                source = program(image, answer, listing)
                for edge in listing["edges"]:
                    totals["reported"] += 1
                    assert edge.startswith("(edge (prove ") and edge.endswith(")")
                    if (source, edge) in seen:
                        continue
                    seen.add((source, edge))
                    claim = edge[6:-1]
                    changed = claim.replace('(rewrite "', '(rewrite "mutated:', 1)
                    assert changed != claim
                    check(runner, source, claim, "checked")
                    check(runner, source, changed, "invalid-witness")
                    totals[listing["direction"]] += 1
    assert totals["forward"] and totals["backward"]
    print(f'{totals["reported"]} reported edges, replayed {totals["forward"]} forward and '
          f'{totals["backward"]} inverse claims with their inputs, rejected {len(seen)} mutations')


if __name__ == "__main__":
    main()
