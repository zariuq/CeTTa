#!/usr/bin/env python3
"""Compare the shared row machinery with each language's own observations."""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
PROFILES = (("--lang", "he"), ("--lang", "he", "--profile", "he-dtt"),
            ("--lang", "petta"))

# Two equal rows are distinct occurrences. Only the first True arm can
# succeed. An open row in an unrelated relation must not disable this plan.
ROWS = """!(bind! &rows (new-space))
!(add-atom &rows (r 3))
!(add-atom &rows (r 3))
!(add-atom &rows (r 2))
!(add-atom &rows (unrelated $x))
(= (visit) (match &rows (r $v)
   (case (> $v 2) ((True (+ $v 1)) (True 100) (False 0)))))
!(visit)
!(add-atom &rows (r 6))
!(visit)
"""
LOCAL = ROWS.split("\n", 1)[1].replace("&rows", "&self")

# The stored definition is deliberately incompatible with the caller's.
# The same occurrence is read again after a previously absent definition
# enters the program. The second conjunct supplies the executable field.
CONTEXT = """!(bind! &rows (new-space))
!(add-atom &rows (key 7))
!(add-atom &rows (item 7 (decode 3)))
!(add-atom &rows (= (decode 3) wrong-world))
(= (visit) (match &rows (, (key $k) (item $k $x)) (let $y $x $y)))
!(visit)
(= (decode $n) (+ $n 5))
!(visit)
"""

MIXED = """!(bind! &rows (new-space))
!(add-atom &rows (item 1))
!(add-atom &rows (item bad))
!(add-atom &rows (item 2))
(= (visit) (match &rows (item $x) (+ $x 1)))
!(visit)
"""

EFFECT = """!(bind! &rows (new-space))
!(add-atom &rows (r (go)))
!(add-atom &rows (r (go)))
(= (go) (add-atom &self (effect one)))
(= (visit) (match &rows (r $v) (let $y $v $y)))
!(visit)
!(match &self (effect $v) $v)
"""

EMPTY = """(= (visit) (case (empty) (($x (wrap $x)))))
(= (sense) (case (empty) (($x no-result))))
!(collapse (visit))
!(collapse (sense))
(= (identity-arm) (case (empty) (($x $x))))
!(collapse (identity-arm))
"""

# Distinct source variables with one shared subterm each. The new open row
# changes only the receiver, leaving the equation revision untouched.
OPEN = """!(bind! &rows (new-space))
!(add-atom &rows (item 2))
(= (visit) (match &rows (item $x) (let $y $x (pair $y $y))))
!(visit)
!(add-atom &rows (item $outside))
!(add-atom &rows (item $outside))
!(visit)
"""

# An unheaded row can answer any named query. Removing it restores
# eligibility without requiring any new equation or declaration.
WILDCARD = """!(bind! &rows (new-space))
!(add-atom &rows (item 2))
(= (visit) (match &rows (item $x) (+ $x 10)))
!(visit)
!(add-atom &rows ($rel 7))
!(visit)
!(remove-atom &rows ($rel 7))
!(visit)
"""

UNIT = "[()]\n"
INSERT = "true\n"
CASES = (
    ("named", ROWS, UNIT * 5 + "[4, 4, 0]\n[()]\n[4, 4, 0, 7]\n",
     INSERT * 4 + "4\n4\n0\ntrue\n4\n4\n0\n7\n"),
    ("local", LOCAL, UNIT * 4 + "[4, 4, 0]\n[()]\n[4, 4, 0, 7]\n",
     INSERT * 4 + "4\n4\n0\ntrue\n4\n4\n0\n7\n"),
    ("contexts", CONTEXT, UNIT * 4 + "[(decode 3)]\n[8]\n",
     INSERT * 3 + "(decode 3)\n(decode 3)\n"),
    ("effect", EFFECT, UNIT * 3 + "[(), ()]\n[one, one]\n",
     INSERT * 2 + "(go)\n(go)\n"),
    ("empty", EMPTY, "[()]\n[(no-result)]\n[()]\n", "()\n()\n()\n"),
    ("wildcard", WILDCARD, UNIT * 2 + "[12]\n[()]\n[12, 17]\n[()]\n[12]\n",
     "true\n12\ntrue\n12\n17\ntrue\n12\n"),
    ("mixed", MIXED, UNIT * 4 + "[2, (+ bad 1), 3]\n", None),
    ("open", OPEN, UNIT * 2 + "[(pair 2 2)]\n" + UNIT * 2 +
     "[(pair 2 2), (pair $outside#0 $outside#0), (pair $outside#1 $outside#1)]\n",
     "true\n(pair 2 2)\ntrue\ntrue\n(pair 2 2)\n(pair $V0 $V0)\n(pair $V0 $V0)\n"),
)


# In eager layouts the first ground fact stays in the relation; later
# open rows are occurrences. The index-order reader visits occurrences
# before kept facts. Require the exact sequence in *each* layout.
KEPT = {
    "wildcard": "true\n12\ntrue\n17\n12\ntrue\n12\n",
    "open": "true\n(pair 2 2)\ntrue\ntrue\n(pair $V0 $V0)\n(pair $V0 $V0)\n(pair 2 2)\n",
}


def check(binary, path, profile, name, expected, mode, stats):
    env = dict(os.environ, CETTA_HE_SHARED_EXECUTION="1",
               CETTA_OPEN_EQUATIONS_REFERENCE="0", CETTA_PETTA_MACHINE_STATS="1")
    if mode == "reference":
        env.update(CETTA_HE_SHARED_EXECUTION="0", CETTA_OPEN_EQUATIONS_REFERENCE="1")
    if mode == "stored":
        env.update(CETTA_OEM_STORED_REFERENCE="1", CETTA_PETTA_COLLECT_STRESS="1",
                   CETTA_OEM_COLLECT_STRESS="1")
    if mode == "machine":
        env.update(CETTA_OPEN_EQUATIONS_REFERENCE="1")
    args = [binary, *profile]
    if stats:
        args.append("--emit-runtime-stats")
    result = subprocess.run([*args, path], cwd=ROOT, env=env, text=True,
                            capture_output=True, timeout=30)
    label = name, profile, mode
    if name == "mixed" and profile[1] == "petta":
        if (result.returncode != 2 or result.stdout or
                "(type_error evaluable (/ bad 0))" not in result.stderr):
            raise AssertionError((label, result))
        return
    observed = result.stdout
    if profile[1] == "petta" and os.environ.get("CETTA_SPACE_DENSE") == "eager":
        expected = KEPT.get(name, expected)
    if name == "open":
        ids = {}
        observed = re.sub(r"\$outside#\d+",
                          lambda m: f"$outside#{ids.setdefault(m[0], len(ids))}", observed)
    if result.returncode or observed != expected:
        raise AssertionError((label, expected, observed, result.returncode, result.stderr[:500]))
    if mode == "direct" and name in ("local", "named", "wildcard"):
        if "PETTA_MACHINE_STATS" not in result.stderr:
            raise AssertionError((label, "shared machine was bypassed"))
        if stats:
            counts = dict(re.findall(r"^runtime-counter (\S+) (\d+)$", result.stderr, re.M))
            expected_calls = "3" if name == "wildcard" and profile[1] == "petta" else "2"
            if counts.get("open-equation-activation") != expected_calls:
                raise AssertionError((label, "unexpected compiled call count"))
            if name != "wildcard" and counts.get("open-equation-ground-case-match") != "7":
                raise AssertionError((label, "expected seven selections"))


def check_join_views(binary, path):
    # The bag is common until a contextual application opens as an extra
    # row. Withdrawing a duplicate then removes either one copy or both.
    requests = [("a", 3), ("b", 1), ("c", 3)]
    replies = [(3, "x"), (1, "skip"), (3, "y"), (1, "keep"), (3, "x")]
    records = [f"(request {a} {k})" for a, k in requests]
    records += [f"(reply {k} {v})" for k, v in replies]
    records += [f"(reply {i} unused)" for i in range(10, 54)]
    query = "!(match &self (, (request $a $k) (reply $k $x)) (Pair $a $x))"
    path.write_text("\n".join([*records, query, "(ctx (Contextual 0 (reply 1 via-ctx)))",
                               query, "!(remove-atom &self (reply 3 x))", query, ""]))

    def pairs(rows):
        return sorted(f"(Pair {a} {v})" for a, k in requests for j, v in rows if k == j)

    before = pairs(replies)
    for profile in (*PROFILES, ("--lang", "relay"), ("--lang", "tmetta", "--profile", "native"),
                    ("--lang", "tmetta", "--profile", "eager")):
        result = subprocess.run([binary, *profile, path], cwd=ROOT, text=True,
                                capture_output=True, timeout=30, check=True)
        lines = result.stdout.splitlines()
        live = replies + ([(1, "via-ctx")] if profile[1] in ("tmetta", "relay") else [])
        if profile[1] == "petta":
            n = len(before)
            if lines[2*n:2*n+1] != ["true"]:
                raise AssertionError((profile, lines))
            actual = [lines[:n], lines[n:2*n], lines[2*n+1:]]
            remaining = [row for row in live if row != (3, "x")]
        else:
            if len(lines) != 4 or lines[2] != "[()]":
                raise AssertionError((profile, lines))
            actual = [lines[i].removeprefix("[").removesuffix("]").split(", ") for i in (0, 1, 3)]
            remaining = live[1:]
        if list(map(sorted, actual)) != [before, pairs(live), pairs(remaining)]:
            raise AssertionError((profile, actual))


def main():
    binary = Path(sys.argv[1]).resolve()
    stats = "--stats" in sys.argv[2:]
    total = 0
    with tempfile.TemporaryDirectory(prefix="shared-query-", dir=ROOT / "runtime") as directory:
        check_join_views(binary, Path(directory) / "joint.metta")
        total += 6
        for name, source, he, petta in CASES:
            path = Path(directory) / (name + ".metta")
            path.write_text(source)
            for profile in PROFILES:
                expected = petta if profile[1] == "petta" else he
                for mode in ("direct", "machine", "stored", "reference"):
                    check(binary, path, profile, name, expected, mode, stats)
                    total += 1
    print(f"PASS: {total} contextual query observations")


if __name__ == "__main__":
    main()
