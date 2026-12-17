#!/usr/bin/env python3
"""Check nested and bound query keys against independent occurrence counts."""

import argparse
from collections import Counter
import os
from pathlib import Path
import random
import re
import subprocess


def run(binary, profile, source, stats, *, ordinary=False, previous=False):
    flags = {
        "CETTA_NATIVE_QUERY_REFERENCE": str(int(ordinary)),
        "CETTA_RIGID_PATH_REFERENCE": str(int(previous)),
        "CETTA_NESTED_LEAD_REFERENCE": str(int(previous)),
        "CETTA_OPEN_QUERY_KEYS_REFERENCE": str(int(previous)),
    }
    cmd = [binary, "--lang", *profile.split()]
    if stats:
        cmd.append("--emit-runtime-stats")
    result = subprocess.run(cmd + ["/dev/stdin"], text=True, input=source, capture_output=True,
                            check=True, env={**os.environ, **flags})
    readings = dict(re.findall(r"^runtime-counter (\S+) (\d+)$", result.stderr, re.M))
    errors = re.sub(r"^runtime-counter .*\n", "", result.stderr, flags=re.M)
    if errors:
        raise AssertionError(errors[:200])
    return result.stdout.splitlines(), {k: int(v) for k, v in readings.items()}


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

    # Alternating locations of the open field distinguish source order
    # from trie enumeration. Repeated variables must still be unified.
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


def check(rows, name, profile, expected):
    if len(rows) != len(expected):
        raise AssertionError((name, profile, "length", len(rows), len(expected)))
    for i, (row, want) in enumerate(zip(rows, expected)):
        if name in ("grid", "rigid"):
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


def check_traffic(name, profile, new, old):
    lead = "match-nested-lead-chosen"
    bound = "native-open-bound-probe"
    if old[lead] or old[bound]:
        raise AssertionError("disabled selectors still active")
    if name in ("grid", "rigid"):
        count = "match-position-index-candidate"
        if profile == "petta" and os.getenv("CETTA_SPACE_DENSE") == "eager":
            # The relation already serves these probes without a path index.
            for c in (new, old):
                if c[count] or (name == "grid" and not c["space-kept-gather-fact"]):
                    raise AssertionError((name, profile, "expected a relation read"))
            cursor = "space-occurrence-cursor-occurrence"
            if new[cursor] != old[cursor]:
                raise AssertionError((name, profile, "changed relation traffic"))
            return
        if name == "grid" and (not new[lead] or not new["match-nested-lead-build"]):
            raise AssertionError((profile, "missing leading scalar lookup"))
    elif profile == "petta":
        count = "space-occurrence-cursor-occurrence"
        if not new[bound] or new["native-query-admission"] != 16 or old["native-query-admission"] != 16:
            raise AssertionError((profile, "missing native join or bound lookup"))
    else:
        return
    if new[count] >= old[count]:
        raise AssertionError((name, profile, count, old[count], new[count]))


def check_fallback_order(binary, stats):
    # All rows pass the nested key. The original access path declines
    # such a broad posting and delegates enumeration to another index.
    # A new leading index must never change which answer once observes.
    rows = [f"(reading {i % 13} (value k{i} 3) id{i})" for i in range(650)]
    pattern = "(match &self (reading 7 (value $x 3) $id) $id)"
    source = "\n".join(rows + [f"!(once {pattern})", f"!(collapse {pattern})"] * 6)
    expected = Counter(f"id{i}" for i in range(7, 650, 13))
    actual, counters = run(binary, "petta", source, stats)
    previous, _ = run(binary, "petta", source, stats, previous=True)
    if len(actual) != 12 or actual != previous:
        raise AssertionError(("fallback order", actual[:2], previous[:2]))
    for first, all_rows in zip(actual[::2], actual[1::2]):
        labels = re.findall(r"id\d+", all_rows)
        if Counter(labels) != expected or first != actual[0] or all_rows != actual[1]:
            raise AssertionError(("unstable occurrence", first, all_rows))
    if actual[0] not in expected:
        raise AssertionError(("unexpected first answer", actual[0]))
    if stats and os.getenv("CETTA_SPACE_DENSE") != "eager":
        if not counters["match-position-index-broad-decline"] or counters["match-nested-lead-chosen"]:
            raise AssertionError("broad reads must keep their original fallback")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--stats", action="store_true")
    args = parser.parse_args()
    check_fallback_order(args.binary, args.stats)
    for seed in range(4):
        for profile in ("he", "he --profile he-dtt", "petta"):
            for name, source, expected in programs(seed, profile):
                actual, new = run(args.binary, profile, source, args.stats)
                previous, old = run(args.binary, profile, source, args.stats, previous=True)
                ordinary, _ = run(args.binary, profile, source, False, previous=True, ordinary=True)
                for output in (actual, previous, ordinary):
                    check(output, name, profile, expected)
                if actual != previous:
                    raise AssertionError((name, seed, profile, "order changed"))
                if args.baseline:
                    prior, _ = run(args.baseline, profile, source, False)
                    if actual != prior:
                        raise AssertionError((name, seed, profile, "baseline differed"))
                if args.stats:
                    check_traffic(name, profile, new, old)
    print("PASS: index keys preserve row identity, aliases, repeated answers and edits")


if __name__ == "__main__":
    main()
