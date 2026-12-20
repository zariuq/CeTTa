#!/usr/bin/env python3
"""Check nested and bound query keys against independent occurrence counts."""

import argparse
from collections import Counter
import os
from pathlib import Path
import random
import re
import subprocess


def run(binary, profile, source, *, ordinary=False, previous=False):
    flags = {
        "CETTA_NATIVE_QUERY_REFERENCE": str(int(ordinary)),
        "CETTA_RIGID_PATH_REFERENCE": str(int(previous)),
        "CETTA_NESTED_LEAD_REFERENCE": str(int(previous)),
        "CETTA_OPEN_QUERY_KEYS_REFERENCE": str(int(previous)),
    }
    result = subprocess.run([binary, "--lang", *profile.split(), "/dev/stdin"], text=True,
                            input=source, capture_output=True, check=True,
                            env={**os.environ, **flags})
    if result.stderr:
        raise AssertionError(result.stderr[:200])
    return result.stdout.splitlines()


def programs(seed, profile):
    rng = random.Random(seed)
    facts = [(i, (i * 3) % 11, f"tag{i}") for i in range(377)]
    facts.extend([(17, 7, "duplicate")] * 2)
    facts.extend([("$a", 7, "firstOpen"), (17, "$b", "nestedOpen"),
                  ("$a", "$b", "bothOpen"), ("$a", "$a", "aliased")])
    rng.shuffle(facts)
    cases = [(17, 7)] * 34 + [(17, 17), (4, 7), (20000, 3)]
    source = [f"(grid {a} (nest value {b}) {tag})" for a, b, tag in facts]
    expected = []
    for x, y in cases:
        source.append(f"!(collapse (match &self (grid {x} (nest $v {y}) $label) $label))")
        expected.append(Counter(k for a, b, k in facts if a in (x, "$a")
                                and b in (y, "$b", "$a") and
                                (a != b or a != "$a" or x == y)))
    yield "grid", "\n".join(source), expected

    # Repeated variables must still be unified.
    rows = [f"(candidate t{i} (outer (inner $x) end))" if i % 2 else
            f"(candidate t{i} (outer $x end))" for i in range(24)]
    rows += [f"(candidate u{i} (outer (wrong $x) end))" for i in range(50)]
    rows.extend(["(candidate alias (outer $x $x))", "(candidate open $any)",
                 "(candidate duplicate (outer (inner $x) end))"] * 2)
    rows += [f"(filler {i})" for i in range(200)]
    query = "!(collapse (match &self (candidate $id (outer (inner a) end)) $id))"
    hits = Counter([f"t{i}" for i in range(24)] + ["open", "duplicate"] * 2)
    yield "rigid", "\n".join(rows + [query] * 11), [hits] * 11

    # A row with its own repeated variable must meet equal colors. A
    # free first field meets every active row, including duplicates.
    rows = list(range(256)) + [9, None]
    active = list(range(seed % 4, 256, 2)) + [9, 9, None]
    facts = [f"(row {i} (m $x $x))" for i in range(256)]
    facts.extend(["(row 9 (m red red))", "(row $x (m red red))",
                  "(row 18 (m blue blue))", "(row 25 (m red blue))"])
    facts.extend(f"(active {i if i is not None else '$any'})" for i in active)
    rng.shuffle(facts)
    source = facts + ["""(= (measure $kb)
  (let $xs (collapse (match $kb (, (row $d (m red red)) (active $d)) answer))
       (size-atom $xs)))"""]
    expected = []
    for edit, value in [(None, None), ("add-atom", 9), ("remove-atom", 9),
                        ("add-atom", 1087)]:
        if edit:
            source.append(f"!({edit} &self (active {value}))")
            if edit == "add-atom":
                active.append(value)
            elif profile == "petta":
                # SWI-PeTTa retracts all unifiable rows, including open ones.
                active = [y for y in active if y is not None and y != value]
            else:
                # HE removes one equal occurrence.
                active.remove(value)
            expected.append(None)
        n = sum(x is None or y is None or x == y for x in rows for y in active)
        source.extend(["!(measure &self)"] * 4)
        expected.extend([n] * 4)
    yield "joined", "\n".join(source), expected

    # A previous leg supplies a compound below two constructors. Each
    # stored variable belongs to its own occurrence, even across uses.
    pairs = [(i, i % 7) for i in range(72)] + [(3, 3)] * 2
    labels = [f"item{i}" for i in range(72)]
    facts = [f"(left (pair k{x} k{y}))" for x, y in pairs]
    facts.extend(f"(right (neg (p (pair k{i} $v))) {label})"
                 for i, label in enumerate(labels))
    facts.extend(["(right (neg (p (pair $x $x))) same)",
                  "(right (neg $any) open)", "(right (neg (p $p)) any)"] * 2)
    rng.shuffle(facts)
    join = "(, (left $key) (right (neg (p $key)) $label))"
    hits = Counter(labels[x] for x, _ in pairs)
    hits.update({"same": 2 * sum(x == y for x, y in pairs),
                 "open": 2 * len(pairs), "any": 2 * len(pairs)})
    query = f"!(collapse (match &self {join} $label))"
    count = f"!(let $xs (collapse (match &self {join} found)) (size-atom $xs))"
    yield "compound", "\n".join(facts + [query, count] * 2), [hits, sum(hits.values())] * 2

    # Two positions share a deep subterm. The binding changes between
    # firings, and a stored repeated variable must still agree in both.
    if not seed:
        def deep(value):
            return "(wrap " * 72 + value + ")" * 72

        facts = ["(input red)", "(input blue)", "(input red)",
                 f"(twice {deep('red')} {deep('red')} hit)",
                 f"(twice {deep('red')} {deep('blue')} miss)",
                 f"(twice {deep('$v')} {deep('$v')} open)"]
        x = deep("$x")
        join = f"(, (input $x) (twice {x} {x} $tag))"
        yield "shared", "\n".join(facts + [
            f"!(collapse (match &self {join} $tag))",
            f"!(let $xs (collapse (match &self {join} found)) (size-atom $xs))",
        ]), [Counter(hit=2, open=3), 5]

    # A rigid leaf inside a non-ground pattern also narrows candidates.
    # An open binding from the first leg must still be allowed to specialize.
    facts = ["(key $k)", "(key k3)", "(key k3)"]
    facts.extend(f"(value (nested k{i} k{i}) label{i})" for i in range(80))
    facts.extend(["(value (nested k3 k4) mismatch)", "(value (nested $x $x) every)"])
    join = "(, (key $k) (value (nested $k $k) $name))"
    expected = Counter(f"label{i}" for i in range(80))
    expected.update({"label3": 2, "every": 3})
    yield "nested", "\n".join(facts + [
        f"!(collapse (match &self {join} $name))",
        f"!(let $xs (collapse (match &self {join} found)) (size-atom $xs))",
    ]), [expected, sum(expected.values())]


def check(rows, name, profile, expected):
    if len(rows) != len(expected):
        raise AssertionError((name, profile, "length", len(rows), len(expected)))
    for i, (row, want) in enumerate(zip(rows, expected)):
        if isinstance(want, Counter):
            if not re.fullmatch(r"\[?\(\w+(?: \w+)*\)\]?", row):
                raise AssertionError((name, profile, "format", row))
            got = Counter(re.findall(r"\w+", row))
        else:
            got = row
            if want is None:
                want = "true" if profile == "petta" else "[()]"
            else:
                want = str(want) if profile == "petta" else f"[{want}]"
        if got != want:
            raise AssertionError((name, profile, i, got, want))


def check_broad_key(binary):
    # All rows pass the nested key. A collection holds each once, and once
    # answers one of them.
    rows = [f"(reading {i % 13} (value k{i} 3) id{i})" for i in range(650)]
    pattern = "(match &self (reading 7 (value $x 3) $id) $id)"
    source = "\n".join(rows + [f"!(once {pattern})", f"!(collapse {pattern})"] * 6)
    expected = Counter(f"id{i}" for i in range(7, 650, 13))
    for previous in (False, True):
        actual = run(binary, "petta", source, previous=previous)
        if len(actual) != 12:
            raise AssertionError(("broad key", previous, actual[:2]))
        for first, all_rows in zip(actual[::2], actual[1::2]):
            if first not in expected or Counter(re.findall(r"id\d+", all_rows)) != expected:
                raise AssertionError(("broad key", previous, first, all_rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    check_broad_key(args.binary)
    for seed in range(4):
        for profile in ("he", "he --profile he-dtt", "petta"):
            for name, source, expected in programs(seed, profile):
                for flags in ({}, {"previous": True}, {"previous": True, "ordinary": True}):
                    check(run(args.binary, profile, source, **flags), name, profile, expected)
    print("PASS: index keys preserve row identity, aliases, repeated answers and edits")


if __name__ == "__main__":
    main()
