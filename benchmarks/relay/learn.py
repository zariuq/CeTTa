#!/usr/bin/env python3
"""Blind 16 -> 20 extrapolation on the frozen O2 groups.

Only the observed sixteen numbers travel to the language process. The
scorer sees the remaining four and does not send corrections to Relay.
One fixed policy: the first unique exact affine fit of order 0 to 4.
A short row is accounted for, never padded with oracle outputs.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess


SPLIT = "c06a1af0da17dbf68369fb6f854109464d190e69a0f5cfebb3f970ebdb0f560c"
CLIENT = """!(import! &self relay_learn)
(= (forecast $prefix)
   (let $rule (learn:discover $prefix 4)
      (case $rule
        (((Recurrence $init $cs)
          (let* (($doc (learn:generate $rule))
                 ($module (module:install $doc))
                 ($forecast (learn:forecast $rule $prefix 4))
                 ($result (map-atom (range-atom 0 20) $n
                     (module:query $module (quote (sequence $n))))))
            (Trial (size-atom $init) $forecast $result)))
         ($other $other)))))
"""


def digest(items):
    return sha256(json.dumps(items, separators=(",", ":")).encode()).hexdigest()


def dataset(folder, manifest, split):
    frozen = manifest.read_bytes()
    if sha256(frozen).hexdigest() != SPLIT:
        raise ValueError("wrong v1 split digest")
    plan = json.loads(frozen)
    del frozen
    seen = {}
    rows = []
    used = 0
    for part in ("train", "val"):
        with (folder / (part + ".jsonl")).open() as f:
            for line in f:
                raw = json.loads(line)
                if raw["validation_status"] != "ok" or raw["anum"] == 40:
                    continue
                tag = plan["records"][used]
                seq = raw["seq_prefix"]
                if (tag["record_id"] != used or tag["anum"] != raw["anum"] or
                        tag["program_sha256"] != digest(raw["program_tokens"]) or
                        tag["prefix16_sha256"] != digest(seq[:16]) or
                        any(type(x) is not int for x in seq)):
                    raise ValueError(f"O2 row drift: {used}")
                used += 1
                for field in ("e_class_id", "prefix16_sha256", "component_id"):
                    if seen.setdefault(tag[field], tag["split"]) != tag["split"]:
                        raise ValueError(f"split leakage via {field}")
                if tag["split"] == split:
                    rows.append((tag["e_class_id"], tuple(seq[:20])))
    if used != 106982 or len(rows) != plan["counts"]["splits"][split]:
        raise ValueError(f"unexpected corpus size: {used}")
    return sorted(rows, key=lambda row: (row[0], row[1]))


def expected(xs):
    # Independent reference, reduced row echelon form in exact arithmetic.
    for k in range(5):
        m = [[Fraction(1), *map(Fraction, xs[i:i+k+1])] for i in range(len(xs)-k)]
        for col in range(k+1):
            pivot = next((i for i in range(col, len(m)) if m[i][col]), None)
            if pivot is None:
                break
            m[col], m[pivot] = m[pivot], m[col]
            unit = m[col] = [v / m[col][col] for v in m[col]]
            for i, row in enumerate(m):
                if i != col and row[col]:
                    m[i] = [v-row[col]*u for v, u in zip(row, unit)]
        else:
            if any(row[-1] for row in m[k+1:]):
                continue
            data = list(xs)
            for n in range(16, 20):
                data.append(m[0][-1]+sum(m[j+1][-1]*data[n-k+j] for j in range(k)))
            return k, tuple(data)
    return None


def trial(binary, prefixes):
    code = CLIENT + "".join("!(forecast (quote (" + " ".join(map(str, xs)) + ")))\n"
                           for xs in prefixes)
    run = subprocess.run([str(binary), "--lang", "relay", "-e", code],
                         timeout=90, capture_output=True, text=True)
    lines = run.stdout.splitlines()
    if run.returncode or run.stderr or len(lines) != 1+len(prefixes) or lines[0] != "[()]":
        raise RuntimeError(f"interrupted trial: {run.returncode}, {run.stderr[:300]}, {len(lines)}")
    for xs, line in zip(prefixes, lines[1:]):
        forecast = expected(xs)
        if forecast is None:
            if line != "[Unresolved]":
                raise ValueError(f"unexpected fit on {digest(xs)}: {line[:100]}")
            yield None
        else:
            k, seq = forecast
            suffix = " ".join(map(str, seq[16:]))
            calls = " ".join(f"(Answers ({n}))" for n in seq)
            if line != f"[(Trial {k} ({suffix}) ({calls}))]":
                raise ValueError(f"source/forecast mismatch for {digest(xs)}: {line[:160]}")
            yield forecast


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--o2", type=Path, required=True)
    parser.add_argument("--split-file", type=Path, required=True)
    parser.add_argument("--split", choices=("val", "test"), default="val")
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    if args.split == "test" and args.smoke:
        parser.error("smoke on validation only")
    binary = args.binary.resolve(strict=True)
    print("evaluator", sha256(binary.read_bytes()).hexdigest(), "split", args.split, SPLIT,
          "scorer", sha256(Path(__file__).read_bytes()).hexdigest(), flush=True)
    data = dataset(args.o2, args.split_file, args.split)
    if args.smoke:
        data = data[:32]
    eligible = [(key, seq) for key, seq in data if len(seq) == 20]
    todo = list(dict.fromkeys(xs[:16] for _, xs in eligible))
    print("rows", len(data), "short", len(data)-len(eligible), "unique prefixes", len(todo), flush=True)
    results = {}
    for start in range(0, len(todo), 12):
        batch = todo[start:start+12]
        results.update(zip(batch, trial(binary, batch), strict=True))
        if start % 600 == 0:
            print("evaluated", len(results), flush=True)
    counts, classes = Counter(), {}
    for key, seq in eligible:
        prediction = results[seq[:16]]
        status = "open" if prediction is None else ("solved" if prediction[1] == seq else "miss")
        counts[status] += 1
        if prediction:
            counts[f"{status}/{prediction[0]}"] += 1
        classes.setdefault(key, set()).add(status)
    print("rows", dict(sorted(counts.items())))
    print("classes", Counter("+".join(sorted(s)) for s in classes.values()))


if __name__ == "__main__":
    main()
