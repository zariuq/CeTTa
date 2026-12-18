#!/usr/bin/env python3
"""Compare candidate traffic for equivalent bound fields and nested subterms."""

import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess


def fixture(width, visits, nested, open_rows, kind):
    def row(i, x, y, value):
        fields = f"(f {x} {value}) (g {y} {value})" if nested else f"{x} {y} {value}"
        return f"(place {i} {fields})"

    # Each coordinate alone admits a whole stripe. Their intersection
    # contains one cell with two independently authored occurrences.
    rows = [row(i * width + j, f"s{i}", f"t{j}", "k")
            for i in range(width) for j in range(width)]
    index = 3 * width + 7
    rows.append(rows[index])
    hits = [(index, "k"), (index, "k")]
    if open_rows:
        n = len(rows)
        rows += [row(n, "$a", "t7", "u"), row(n + 1, "s3", "$b", "v"),
                 row(n + 2, "$same", "$same", "w")]
        # The last row would need one variable to be both s3 and t7.
        hits.extend([(n, "u"), (n + 1, "v")])
    query = row("$id", "s3", "t7", "$x")
    if kind == "bag":
        receiver, declarations = "&self", rows
    else:
        receiver = "&grid"
        declarations = [f"!(bind! &grid (new-space {kind}))"]
        declarations.extend(f"!(add-atom &grid {r})" for r in rows)
    call = f"!(collapse (match {receiver} {query} (found $id $x)))"
    source = "\n".join(declarations + [call] * visits) + "\n"
    if kind == "stack":
        hits.reverse()
    return source, [f"(found {i} {x})" for i, x in hits], len(rows)


def run(args, dialect, nested, open_rows, kind, reference):
    source, expected, size = fixture(args.width, args.visits, nested, open_rows, kind)
    profile = ["he", "--profile", "he-dtt"] if dialect == "he-dtt" else [dialect]
    if kind != "bag":
        profile += ["--profile", "extended"]
    env = dict(os.environ, CETTA_NATIVE_QUERY_REFERENCE=str(int(reference)))

    def invoke(binary, stats):
        cmd = [binary.resolve(strict=True), "--lang", *profile]
        if stats:
            cmd.append("--emit-runtime-stats")
        return subprocess.run(cmd + ["/dev/stdin"], text=True, input=source,
                              capture_output=True, check=True, env=env)

    result = invoke(args.binary, args.stats)
    counters = dict(re.findall(r"^runtime-counter (\S+) (\d+)$", result.stderr, re.M))
    errors = re.sub(r"^runtime-counter .*\n", "", result.stderr, flags=re.M)
    if errors:
        raise AssertionError(errors[:200])
    if args.baseline:
        previous = invoke(args.baseline, False)
        if previous.stdout != result.stdout or previous.stderr != errors:
            raise AssertionError((dialect, kind, "output changed on the same route", reference))
    lines = result.stdout.splitlines()
    if kind != "bag":
        prefix = ["true"] * size if dialect == "petta" else ["[()]"] * (size + 1)
        if lines[:len(prefix)] != prefix:
            raise AssertionError((dialect, kind, "setup", lines[:3]))
        lines = lines[len(prefix):]
    if len(lines) != args.visits:
        raise AssertionError((dialect, kind, "wrong answer count", len(lines)))
    reordered = 0
    for line in lines:
        hits = re.findall(r"\(found \d+ \w+\)", line)
        spelling = "(" + " ".join(hits) + ")"
        if dialect != "petta":
            spelling = f"[{spelling}]"
        if line != spelling or Counter(hits) != Counter(expected):
            raise AssertionError((dialect, kind, expected, line))
        if hits != expected:
            if kind != "bag":
                raise AssertionError((dialect, kind, "order", expected, line))
            reordered += 1
    measured = []
    if args.stats:
        for name in ("match-position-index-lookup", "match-position-index-candidate",
                     "native-query-loop-occurrence", "space-occurrence-cursor-occurrence"):
            measured.append(int(counters[name]))
    print(dialect, kind, "reference" if reference else "default",
          "nested" if nested else "flat", "open" if open_rows else "closed",
          size, args.visits, len(expected) * args.visits, reordered, *measured)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--baseline", type=Path, help="compare exact output per execution route")
    parser.add_argument("--width", type=int, default=32)
    parser.add_argument("--visits", type=int, default=64)
    parser.add_argument("--stats", action="store_true")
    args = parser.parse_args()
    if args.width < 8 or args.visits < 1:
        parser.error("width must be at least eight and visits must be positive")
    print("dialect space route shape rows occurrences visits answers reordered" +
          (" index-lookups candidates loop-reads cursor-reads" if args.stats else ""))
    for kind in ("bag", "queue", "stack"):
        dialects = ("he", "he-dtt", "petta") if kind == "bag" else ("he", "petta")
        for nested in (False, True):
            for open_rows in (False, True):
                for dialect in dialects:
                    for reference in (False, True):
                        run(args, dialect, nested, open_rows, kind, reference)


if __name__ == "__main__":
    main()
