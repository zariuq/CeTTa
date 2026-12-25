"""Meter equivalent whole Relay log classifications on Linux (perf)."""
import argparse
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests" / "relay"))
from check_night_watch import LETTERS, SENT, LOST, MODELS
from check_trace_pairs import languages
from check_views import observation
from check_ambient import term


LOGS = ((0, 3, 3, 3), (0, 2, 2, 1), (0, 1, 1, 1), (0, 4, 3, 3),
        (0, 2, 2, 2), (0, 4, 2, 1), (0, 0, 3, 1), (0, 1, 4, 0))


def workload(d, count):
    views = [observation((i, LETTERS), d) for i in range(len(LETTERS))]
    a, b = [next(words for n, words in enumerate(languages(m, views)) if n == 3)
            for m in (SENT, LOST)]
    inputs = [LOGS[i % len(LOGS)] for i in range(count)]
    answers = []
    for row in inputs:
        w = tuple(views[i] for i in row)
        answers.append((("StillOpen" if w in b else "Delivered") if w in a else
                        ("Missing" if w in b else "OutsideModels")))
    common = f"""!(import! &self set)
!(import! &self watch)
!(bind! &scene {term(MODELS)})
!(bind! &depth {d})
!(bind! &logs {term(inputs)})
"""
    methods = {
        "direct": """!(bind! &read (fn xs
          (let (Reports $stream) (watch:sample &scene &depth 4 xs)
             (watch:read &scene &depth $stream))))""",
        "reports": """!(bind! &read
          (let* (((Models $rs $left $right) &scene)
                 ($views (map-atom (set:indices $rs) $i
                              (set:observe (Material compact $i $rs) &depth))))
             (fn xs (watch:recognize $views $left $right xs))))""",
        "codes": "!(bind! &read (watch:reader &scene &depth))"
    }
    query = "\n!(map-atom &logs $xs (App &read $xs))"
    return {k: common + pre + query for k, pre in methods.items()}, f"[{term(answers)}]"


def measure(binary, source, expected):
    cmd = ["perf", "stat", "-x", ";", "-e", "instructions:u", "/usr/bin/time",
           "-f", "rss=%M", str(binary), "--quiet", "--lang", "relay", "-e", source]
    result = subprocess.run(cmd, check=True, text=True, capture_output=True,
                            env=dict(os.environ, LC_ALL="C", CETTA_PREPARED_PURE_DEBUG="0"))
    if result.stdout.strip() != expected:
        raise AssertionError((expected, result.stdout[:400], result.stderr[:400]))
    lines = result.stderr.splitlines()
    rss, = [int(x[4:]) for x in lines if x.startswith("rss=")]
    cost, = [int(x.split(";")[0]) for x in lines if ";instructions:u;" in x]
    return cost, rss


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument("--sizes", nargs="+", type=int, default=[1, 32, 128])
    parser.add_argument("--depths", nargs="+", type=int, default=[2, 3])
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    if min(args.rounds, *args.sizes) < 1 or min(args.depths) < 0:
        parser.error("use positive rounds and sizes, nonnegative depths")
    print("depth\tlogs\tmethod\tinstructions\tpeak_KiB", flush=True)
    for d in args.depths:
        for count in args.sizes:
            cases, expected = workload(d, count)
            order = list(cases)
            samples = {k: [] for k in order}
            for _ in range(args.rounds):
                for key in order:
                    samples[key].append(measure(binary, cases[key], expected))
                order = order[1:] + order[:1]
            for key, values in samples.items():
                instructions, rss = map(median, zip(*values))
                print(f"{d}\t{count}\t{key}\t{instructions:.0f}\t{rss:.0f}", flush=True)


if __name__ == "__main__":
    main()
