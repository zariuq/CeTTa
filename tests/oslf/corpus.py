"""Compare native semantic answers to the two published OSLF matrices.

Only the question, subject, round count and any CCS definitions reach the
checker. Premise fuel, hint settings and evidence tags describe the Lean
search. Its open questions do not prescribe a Boolean answer.
"""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import subprocess

from independent import independent


def questions(directory):
    groups = defaultdict(list)
    for name in ("matrix", "acceptance"):
        file = directory / (name + ".txt")
        for i, line in enumerate(file.read_text().splitlines(), 1):
            if not line.strip() or line.lstrip().startswith("#"):
                continue
            lang, q, term, rounds, want, *settings = (f.strip() for f in line.split("|"))
            args = []
            for option in " ".join(settings).split():
                key, value = option.split("=")
                if key == "definitions":
                    args.append(f"definitions={directory / value}")
                elif key not in {"fuel", "hints"} or not value.isnumeric():
                    raise ValueError(option)
            want = {"P": "established", "R": "refuted", "open": "suspended"}.get(want.split()[0], want)
            assert want in {"established", "refuted", "suspended"}
            groups[lang, tuple(args)].append((name, i, q, term, int(rounds), want))
    return groups


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--host", action="store_true")
    parser.add_argument("--workers", type=int, default=4, help="compare the serial run with this many workers")
    parser.add_argument("--show-open", action="store_true", help="show native suspensions with matrix line numbers")
    parser.add_argument("--require-settled", action="store_true", help="fail if any published row stays open")
    args = parser.parse_args()
    command = [args.binary.resolve()] + (["--oslf"] if args.host else [])
    groups = questions(args.directory)
    counts, totals, failures = Counter(), Counter(), []
    for (lang, options), rows in groups.items():
        data = "".join(f"{q} | {term} | {n}\n" for _, _, q, term, n, _ in rows)
        proc = subprocess.run([*command, "--batch", args.directory / lang, *options],
                              text=True, input=data, capture_output=True, timeout=120)
        output = [json.loads(line) for line in proc.stdout.splitlines()]
        if proc.returncode or len(output) != len(rows):
            failures.append((lang, "refusal or missing rows", proc.stderr, len(output), len(rows)))
            continue
        if args.workers > 1:
            parallel = subprocess.run([*command, "--batch", args.directory / lang, *options, f"threads={args.workers}"],
                                      text=True, input=data, capture_output=True, timeout=120)
            if (parallel.returncode, parallel.stdout, parallel.stderr) != (0, proc.stdout, proc.stderr):
                failures.append((lang, "parallel answer or witness differs from serial", parallel.stderr[:240]))
        for row, result in zip(rows, output):
            file, i, query, term, budget, expected = row
            totals[file] += 1
            actual = result["answer"]
            if args.show_open and actual == "suspended":
                print(file, i, lang, query, term, budget, sep=" | ")
            if args.require_settled and actual == "suspended":
                failures.append((file, i, "unresolved", query, term, budget))
            if result["rounds"] != budget:
                failures.append((file, i, "wrong budget"))
            if expected == actual:
                counts[expected] += 1
            elif expected == "suspended" and actual in {"refuted", "established"}:
                alternative = "established" if independent(lang, query, term) else "refuted"
                if alternative != actual:
                    failures.append((file, i, query, term, alternative, actual))
                counts["additional " + actual] += 1
            else:
                failures.append((file, i, lang, query, term, budget, expected, actual))
    print(dict(totals), dict(counts), "failures", len(failures), flush=True)
    for result in failures[:15]:
        print(*result)
    assert not failures and totals["matrix"] >= 42 and totals["acceptance"] >= 1052
    if args.workers > 1:
        print(f"{sum(totals.values())} serial and {args.workers}-worker answers agree byte for byte")


if __name__ == "__main__":
    main()
