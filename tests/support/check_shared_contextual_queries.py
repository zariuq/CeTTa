#!/usr/bin/env python3
"""Compare the shared row machinery with each language's own observations."""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from compare_answers import compare_he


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
# changes only the receiver, leaving the equation revision untouched. Asked
# for together, the two open answers take different values: each has a
# variable of its own.
OPEN = """!(bind! &rows (new-space))
!(add-atom &rows (item 2))
(= (visit) (match &rows (item $x) (let $y $x (pair $y $y))))
!(visit)
!(add-atom &rows (item $outside))
!(add-atom &rows (item $outside))
!(visit)
!(let $all (collapse (visit))
   (let $all (superpose (((pair 2 2) (pair 5 5) (pair 6 6))
                         ((pair 5 5) (pair 2 2) (pair 6 6))
                         ((pair 5 5) (pair 6 6) (pair 2 2)))) apart))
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

# Classification of individual answers must not imply uniqueness. The
# guard remains Boolean across the edit, but the row now succeeds twice.
PREDICATE = """!(bind! &rows (new-space))
!(add-atom &rows (item 1))
!(add-atom &rows (item 3))
(= (threshold $x) (let* ((($h $t) (decons-atom (2 7))) ($limit $h)) (> $x $limit)))
(= (ok $v) (threshold $v))
(= (visit) (match &rows (item $x) (case (== (ok $x) True) ((True (+ $x 1))))))
!(visit)
!(add-atom &self (= (threshold 3) True))
!(visit)
!(remove-atom &self (= (threshold 3) True))
!(visit)
"""

UNIT = "[()]\n"
INSERT = "true\n"
CASES = (
    ("predicate", PREDICATE, UNIT * 3 + "[4]\n[()]\n[4, 4]\n[()]\n[4]\n",
     INSERT * 2 + "4\ntrue\n4\n4\ntrue\n4\n"),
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
     "[(pair 2 2), (pair $outside#0 $outside#0), (pair $outside#0 $outside#0)]\n[apart]\n",
     "true\n(pair 2 2)\ntrue\ntrue\n(pair 2 2)\n(pair $V0 $V0)\n(pair $V0 $V0)\napart\n"),
)


def answers(text):
    """Each query's answers in no order.  Variables are numbered per answer: a
    printed name says which places of one answer are one variable, no more."""
    def named(answer):
        ids = {}
        return re.sub(r"\$outside#\d+",
                      lambda m: f"$outside#{ids.setdefault(m[0], len(ids))}", answer)

    queries = [[]]
    for line in text.splitlines():
        if line.startswith("["):
            queries += [line[1:-1].split(", "), []]
        elif line == "true":
            queries += [[line], []]
        else:
            queries[-1].append(line)
    return [sorted(map(named, query)) for query in queries if query]


def check(binary, path, profile, name, expected, mode, *, ordered=False):
    env = dict(os.environ, CETTA_HE_SHARED_EXECUTION="1",
               CETTA_OPEN_EQUATIONS_REFERENCE="0")
    if mode in ("canonical", "recursive"):
        env["CETTA_HE_CANONICAL_EXECUTION"] = "1" if mode == "canonical" else "0"
        env["CETTA_PREPARED_PURE_REFERENCE"] = "1"
    if mode in ("reference", "canonical", "recursive"):
        env.update(CETTA_HE_SHARED_EXECUTION="0", CETTA_OPEN_EQUATIONS_REFERENCE="1")
    if mode == "stored":
        env.update(CETTA_OEM_STORED_REFERENCE="1", CETTA_PETTA_COLLECT_STRESS="1",
                   CETTA_OEM_COLLECT_STRESS="1")
    if mode == "machine":
        env.update(CETTA_OPEN_EQUATIONS_REFERENCE="1")
    result = subprocess.run([binary, *profile, path], cwd=ROOT, env=env, text=True,
                            capture_output=True, timeout=30)
    label = name, profile, mode
    if name == "mixed" and profile[1] == "petta":
        if (result.returncode != 2 or result.stdout or
                "(type_error evaluable (/ bad 0))" not in result.stderr):
            raise AssertionError((label, result))
        return
    if ordered:
        same = result.stdout == expected
    elif profile[1] == "he":
        same, _ = compare_he(path, expected, result.stdout)
    else:
        same = answers(result.stdout) == answers(expected)
    if result.returncode or not same:
        raise AssertionError((label, expected, result.stdout, result.returncode,
                              result.stderr[:500]))


def check_warm_order(binary, path):
    # A bag preserves multiplicity. Queue, stack and priority also prescribe order.
    values = [(17 * i + 2) % 31 for i in range(28)] + [7, 7, 9]
    total = 0
    for kind in ("", "queue", "stack", "priority"):
        profile = ("--lang", "he", "--profile", "extended")
        profiles = (profile,) if kind else (*PROFILES[:2], ("--lang", "he", "--profile", "he-compat"))
        space = f"(new-space {kind})" if kind else "(new-space)"
        ordered = values[::-1] if kind == "stack" else sorted(values) if kind == "priority" else values
        wanted = "[(" + " ".join(str(v + 1) for v in ordered if v > 2) + ")]\n"
        for row, pattern in (("(row {})", "(row $x)"),
                             ("(row (cell {}))", "(row (cell $x))"),
                             ("(row 1 {})", "(, (key $k) (row $k $x))")):
            rows = [f"!(bind! &rows {space})", "!(add-atom &rows (key 1))"]
            rows += [f"!(add-atom &rows {row.format(v)})" for v in values]
            source = rows + ["(= (eligible $x) (function (return (> $x 2))))",
                             f"(= (visit) (match &rows {pattern} (case (eligible $x) ((True (+ $x 1))))))"]
            path.write_text("\n".join(source + ["!(collapse (visit))"] * 8) + "\n")
            for args in profiles:
                for mode in ("direct", "machine", "stored", "reference"):
                    check(binary, path, args, (kind, pattern), UNIT * len(rows) + wanted * 8,
                          mode, ordered=bool(kind))
                    total += 1
    return total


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


def check_he_space_matchers(binary, path):
    # A Space contributes one substitution per matching occurrence. The
    # continuation runs after selection, even if it emits no answers.
    source = """(edge a b)
(edge a c)
(edge b d)
(edge c e)
!(unify &self (edge a $v) (Found $v) Miss)
!(unify (edge a $v) &self (Found $v) Miss)
!(unify (Pair &self &self) (Pair (edge a $via) (edge $via $to)) (Path $via $to) Miss)
!(match &self (, (edge a $via) (edge $via $to)) (Path $via $to))
!(let (edge a $v) &self (Found $v))
!(let &self (edge a $v) (Found $v))
!(let (Pair (edge a $x) (edge $x $y)) (Pair &self &self) (Path $x $y))
!(let* (((edge a $x) &self) ((edge $x $y) &self)) (Path $x $y))
!(collapse (unify &self (edge a $v) (empty) Miss))
!(unify &self (edge z $v) (Found $v) Miss)
!(unify &self (edge b $v) (Found $v) Miss)
!(unify (Pair &self b) (Pair (edge a $v) $v) (Found $v) Miss)
!(unify (Pair &self x) (Pair (edge a $v) $v) (Found $v) Miss)
!(unify &self $v (get-metatype $v) Miss)
!(bind! &rows (new-space))
!(add-atom &rows (same $a $a))
!(add-atom &rows (same $b $b))
!(unify &rows (same x y) invalid Miss)
!(unify (Pair &rows &rows) (Pair (same x $l) (same y $r)) (Both $l $r) Miss)
!(unify (Pair &rows &rows) (Pair (same x $l) (same y $l)) invalid Miss)
!(bind! &l (new-space))
!(bind! &r (new-space))
!(add-atom &l a)
!(add-atom &l a)
!(add-atom &l b)
!(add-atom &r a)
!(add-atom &r a)
!(unify &l &r yes no)
!(unify &l &l yes no)
!(unify &l (, $x) (All $x) Miss)
!(unify &self (, (edge a $x) (edge $x $y)) (Path $x $y) Miss)
(= (probe $s) (unify $s a found absent))
!(probe &l)
!(remove-atom &l a)
!(probe &l)
!(remove-atom &l a)
!(probe &l)
!(add-atom &l a)
!(probe &l)
"""
    found = "[(Found b), (Found c)]\n"
    paths = "[(Path b d), (Path c e)]\n"
    want = ((found * 2 + paths * 2) * 2 +
            "[()]\n[Miss]\n[(Found d)]\n[(Found b)]\n[Miss]\n[Grounded]\n" +
            "[()]\n" * 3 + "[Miss]\n[(Both x y), (Both x y), (Both x y), (Both x y)]\n[Miss]\n" +
            "[()]\n" * 7 + "[yes, yes, yes, yes]\n[yes, yes, yes, yes, yes]\n" +
            "[(All a), (All a), (All b)]\n" + paths +
            "[found, found]\n[()]\n[found]\n[()]\n[absent]\n[()]\n[found]\n")

    # The first wave of matches must be stable across continuation effects.
    effects = """!(bind! &rows (new-space))
!(bind! &log (new-space))
!(add-atom &rows (entry a))
!(add-atom &rows (entry b))
!(add-atom &rows (entry a))
!(collapse (unify &rows (entry $x) (empty) Miss))
!(collapse (let (missing $x) &rows invalid))
!(collapse (let (entry $x) &rows (add-atom &log (seen $x))))
!(collapse (match &log (seen $x) $x))
!(collapse (unify &rows (entry $x) (add-atom &log (other $x)) Miss))
!(collapse (match &log (other $x) $x))
!(collapse (let (entry $x) &rows (add-atom &rows (entry z))))
!(collapse (match &rows (entry $x) $x))
!(collapse (unify &rows (entry z) True False))
!(unify (Pair $x $x) (Pair x y) True False)
"""
    observed = ("[()]\n" * 7 + "[(() () ())]\n[(a a b)]\n" * 2 +
                "[(() () ())]\n[(a a b z z z)]\n[(True True True)]\n[False]\n")
    # A Space inside a stored row is itself a matcher. The two copies
    # of a contribute four pairs, and the single b contributes one.
    nested = """!(bind! &l (new-space))
!(bind! &r (new-space))
!(add-atom &l a)
!(add-atom &l a)
!(add-atom &l b)
!(add-atom &r (item &l two))
!(add-atom &r (item a one))
!(unify &r (item a $label) (got $label) Miss)
!(unify &r (item &l $label) (via $label) Miss)
!(unify &r (item b two) yes no)
!(unify &r (item $x two) (get-metatype $x) no)
!(unify &l &r yes no)
!(unify &r &l yes no)
"""
    nested_answers = ("[()]\n" * 7 +
                      "[(got one), (got two), (got two)]\n" +
                      "[(via two), (via two), (via two), (via two), (via two), (via one), (via one)]\n" +
                      "[yes]\n[Grounded]\n[no]\n[no]\n")
    # Rebinding compares the two values. An equal Space agrees once,
    # different Spaces contribute one witness per compatible occurrence.
    rebound = """!(bind! &s (new-space))
!(add-atom &s (edge a b))
!(add-atom &s (edge a c))
!(unify (Pair &s (edge a $v)) (Pair $x $x) (Found $v) Miss)
!(unify (Pair (edge a $v) &s) (Pair $x $x) (Found $v) Miss)
!(unify (Pair $x $x) (Pair &s (edge a $v)) (Found $v) Miss)
!(unify (Pair &s (edge z $v)) (Pair $x $x) (Found $v) Miss)
!(let (Pair $x $x) (Pair &s (edge a $v)) (Found $v))
!(unify (Pair &s &s) (Pair $x $x) Yes Miss)
!(unify (Pair &s (edge a b)) (Pair $x $x) Yes Miss)
"""
    rebound_answers = "[()]\n" * 3 + found * 3 + "[Miss]\n" + found + "[Yes]\n" * 2
    aliases = """!(bind! &s (new-space))
!(bind! &t (new-space))
!(add-atom &s (edge a b))
!(add-atom &s (edge a c))
!(add-atom &t (edge a b))
!(add-atom &t (edge a c))
!(unify (Pair &s &s) (Pair $x $x) Yes Miss)
!(unify (Pair &s &t) (Pair $x $x) Yes Miss)
!(unify (Pair &s (edge a $v)) (Pair $x $x) (Found $v (get-metatype $x)) Miss)
!(unify (Pair (edge a $v) &s) (Pair $x $x) (Found $v (get-metatype $x)) Miss)
!(unify (Pair (box &s) (box (edge a $v))) (Pair $x $x) (Found $v) Miss)
!(unify (Pair &s (box (edge a $v))) (Pair $x (box $x)) (Found $v) Miss)
!(unify (Pair &s (box $x)) (Pair $x (box (edge a $v))) (Found $v) Miss)
!(unify (Triple &s $x (edge a $v)) (Triple $x $y $y) (Found $v) Miss)
!(unify (Triple &s (edge a $v) (edge a $w)) (Triple $x $x $x) (Found $v $w) Miss)
!(unify (Triple &s (edge a $v) (edge a $v)) (Triple $x $x $x) (Found $v) Miss)
!(unify (Pair &s a) (Pair $x $x) Bad Miss)
!(unify (Pair &s (edge a $v)) (Pair $x $x) (get-metatype $x) Miss)
!(unify (Pair (edge a $v) &s) (Pair $x $x) (get-metatype $x) Miss)
!(unify (Triple &s (edge a $y) $z) (Triple $x $x $y) (Found $y $z) Miss)
"""
    alias_answers = ("[()]\n" * 6 + "[Yes]\n[Yes, Yes]\n" +
                     "[(Found b Grounded), (Found c Grounded)]\n" +
                     "[(Found b Expression), (Found c Expression)]\n" + found * 4 +
                     "[(Found b b), (Found b c), (Found c b), (Found c c)]\n" +
                     found + "[Miss]\n[Grounded, Grounded]\n[Expression, Expression]\n" +
                     "[(Found b b), (Found c c)]\n")
    # First match the repeated variable in the child. Two occurrences
    # of a give two witnesses for (pair a a), and none for (pair a b).
    child = """!(bind! &s (new-space))
!(bind! &t (new-space))
!(add-atom &s a)
!(add-atom &s a)
!(add-atom &s b)
!(add-atom &t (item a))
!(add-atom &t (item b))
!(add-atom &t (item z))
!(unify (Pair &s &t) (Pair $x (item $x)) ok Miss)
!(unify (Pair &t &s) (Pair (item $x) $x) (got $x) Miss)
!(unify (Pair &s &t) (Pair $x (item $x)) (get-metatype $x) Miss)
!(collapse (unify (Pair &s &t) (Pair $x (item $x)) (empty) Miss))
!(let (Pair $x (item $x)) (Pair &s &t) got)
!(unify (Pair &s &t) (Pair $x (item $y)) (got $y) Miss)
!(add-atom &t (pair a a))
!(add-atom &t (pair a b))
!(add-atom &t (pair b b))
!(unify (Pair &s &t) (Pair $x (pair $x $x)) yes no)
!(unify (Pair &s (pair a a)) (Pair $x (pair $x $x)) yes no)
!(unify (Pair &s (pair a b)) (Pair $x (pair $x $x)) yes no)
!(unify (Pair &s (pair b b)) (Pair $x (pair $x $x)) yes no)
!(unify (Pair &s (pair a a)) (Pair $x $x) yes no)
"""
    child_answers = ("[()]\n" * 8 + "[ok, ok, ok]\n[(got a), (got a), (got b)]\n" +
                     "[Grounded, Grounded, Grounded]\n[()]\n[got, got, got]\n" +
                     "[(got a), (got b), (got z)]\n" + "[()]\n" * 3 +
                     "[yes, yes, yes]\n[yes, yes]\n[no]\n[yes]\n[no]\n")
    total = 0
    for program, expected in ((source, want), (effects, observed), (nested, nested_answers),
                              (rebound, rebound_answers), (aliases, alias_answers),
                              (child, child_answers)):
        path.write_text(program)
        for profile in (("--lang", "he"), ("--lang", "he", "--profile", "he-compat")):
            for mode in ("direct", "canonical", "recursive"):
                check(binary, path, profile, "HE Space matcher", expected, mode)
                total += 1
    return total


def main():
    binary = Path(sys.argv[1]).resolve()
    total = 0
    with tempfile.TemporaryDirectory(prefix="shared-query-", dir=ROOT / "runtime") as directory:
        total += check_he_space_matchers(binary, Path(directory) / "space-match.metta")
        total += check_warm_order(binary, Path(directory) / "warm.metta")
        check_join_views(binary, Path(directory) / "joint.metta")
        total += 6
        for name, source, he, petta in CASES:
            path = Path(directory) / (name + ".metta")
            path.write_text(source)
            for profile in PROFILES:
                expected = petta if profile[1] == "petta" else he
                for mode in ("direct", "machine", "stored", "reference"):
                    check(binary, path, profile, name, expected, mode)
                    total += 1
    print(f"PASS: {total} contextual query observations")


if __name__ == "__main__":
    main()
