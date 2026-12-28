"""Indexed Transform agrees with first-witness traversal in physical order."""
import argparse
from pathlib import Path
import random

from check_together import check, run


def public_calls(binary):
    rows = "(n 1) (n 2) (n 2) (q 2) (= (g $x) (+ 10 $x))\n"
    for imports in ("", "!(import! &self lib_transform)\n"):
        check(binary, imports + rows + """
            (= (read-n) (transform &self (n $x) (g $x)))
            (= (observed) (match &self (seen $x) $x))
            !(answers:values (collapse (read-n)))
            !(== (collapse (match &self (n $x) (g $x)))
                 (collapse (transform &self (read (n $x)) (g $x))))
            !(count (reify (transform &self (, (n $x) (q $x)) (g $x))))
            !(count (reify (transform &self (n $x) (, (g $x) $x))))
            !(count (reify (transform &self (n $x) (if (== $x 2) (amb $x $x) (empty)))))
            !(transform &self () (g 9))
            !(transform &self (n $x) (add-atom &self (seen $x)))
            !(answers:values (reify (observed)))
            !(count (reify (match &self (g 1) yes)))
        """, "(11 12 12)", "True", "2", "6", "4", "19", "(1 2 2)", "0")
    check(binary, rows + """
        !(transform &self (, (n $x) (absent (q $x))) (g $x))
        !(transform &self (unique (q $x)) (g $x))
        !(transform &self (unique (n $x)) unexpected)
        (= (extensions) (transform &self (all (n $x)) (g $x)))
        (= (computed) (transform &self (, (n $x) (let $y (+ $x 7))) (g $y)))
        !(answers:values (reify (extensions)))
        !(answers:values (reify (computed)))
        !(transform &self (n $x) $x g)
        !(transform &self (n $x) $x (fn x (+ 20 x)))
    """, "11", "12", "(11 12 12)", "(18 19 19)", "11, 12, 12", "21, 22, 22")
    check(binary, rows + """
        !(bind! &dst (new-space))
        !(transform &self (take (n $x)) (, (item $x) (tag $x)) &dst)
        (= (made $tag) (match &dst ($tag $x) $x))
        !(answers:values (reify (made item)))
        !(answers:values (reify (made tag)))
        !(count (reify (match &self (n $x) $x)))
    """, "2, 2, 2", "(1 2 2)", "(1 2 2)", "0")
    # Invalidate just the second copy's guard after the first commit.
    check(binary, rows + """
        !(transform &self (, (take (n $x)) (absent (stop $x)))
           (let $_ (add-atom &self (stop $x)) (g $x)))
        !(match &self (n $x) $x)
        (= (stops) (match &self (stop $x) $x))
        !(answers:values (reify (stops)))
    """, "11, 12", "2", "(1 2)")
    check(binary, rows + """
        !(import! &self relay (once))
        !(once (transform &self (take (n $x)) (g $x)))
        !(count (reify (match &self (n $x) $x)))
    """, "11", "2")
    check(binary, """
        (value (+ 2 3)) (n (fn y y)) (n (fn i i))
        !(transform &self (value $x) $x)
        !(transform &self (take (value $x)) $x)
        !(transform &self (n (fn t (ctx $F t))) (ctx $F 19))
        !(transform &self (take (n $f)) (App $f 20))
        !(count (reify (match &self (n $x) $x)))
    """, "(+ 2 3)", "(+ 2 3)", "19, 19", "20, 20", "0")


def selection(seed):
    rng = random.Random(seed)
    rows = [(rng.randrange(6), rng.randrange(9)) for _ in range(56)]
    stops = set(rng.sample(range(9), 3))
    rows += [rows[0], rows[0]]
    lines = [*(f"(Edge {k} {v})" for k, v in rows),
             *(f"(Stop {v})" for v in sorted(stops)), "!(bind! &dst (new-space))"]
    expected = []
    for q in range(8):
        k = rng.randrange(6)
        mode = "take" if q % 3 == 2 else "read"
        lines.append(f"!(reflect (transform:commit-one &self (, ({mode} (Edge {k} $v)) "
                     "(read (Edge $v $w)) (absent (Stop $w))) (Hit $v $w) &dst))")
        chosen = next(((i, v, w) for i, (a, v) in enumerate(rows) if a == k
                       for j, (b, w) in enumerate(rows) if v == b and w not in stops and
                       (mode == "read" or i != j)), None)
        if chosen is not None:
            i, v, w = chosen
            expected.append(f"[(Hit {v} {w})]")
            if mode == "take":
                rows.pop(i)
    return "\n".join(lines), expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--against", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    public_calls(binary)
    for seed in range(48):
        program, expected = selection(seed)
        for engine in ([binary, args.against.resolve(strict=True)] if args.against else [binary]):
            got = run(engine, program)
            if got != expected:
                raise AssertionError((engine.name, seed, expected, got))
    base = "\n".join(f"(Edge {i} {i+1})" for i in range(36))
    control = base + """
!(bind! &dst (new-space))
!(reflect (transform:commit-one &self (read (Edge 29 $x)) (Found $x) &dst))
!(add-atom &self (Edge $k newest))
!(reflect (transform:commit-one &self (read (Edge 29 $x)) (Found $x) &dst))
!(reflect (transform:commit-one &self (read (Edge 88 $x)) (Found $x) &dst))
!(remove-atom &self (Edge $k newest))
!(add-atom &self (ctx (Contextual 0 (Edge 70 77))))
!(reflect (transform:commit-one &self (read (Edge 70 $x)) (Found $x) &dst))
!(add-atom &self (capture ($v) (Color $v)))
!(reflect (transform:commit-one &self (read (Color red)) Chosen &dst))
!(reflect (transform:commit-one &self (read (Color blue)) Impossible &dst))
!(match &self (Color $v) $v)
"""
    expected = ["[(Found 30)]", "[(Found 30)]", "[(Found newest)]",
                "[(Found 77)]", "[Chosen]", "[red]"]
    if run(binary, control) != expected:
        raise AssertionError(run(binary, control))
    # A variable occurrence ahead of exact facts must stay ahead even
    # when the index also has a rigid path to the same selection.
    early = "(Edge $v via-wild)\n" + base + """
!(bind! &dst (new-space))
!(reflect (transform:commit-one &self (read (Edge 4 $w)) (Found $w) &dst))
!(reflect (transform:commit-one &self (take (Edge 4 $w)) (Found $w) &dst))
!(reflect (transform:commit-one &self (read (Edge 4 $w)) (Found $w) &dst))"""
    observed = run(binary, early)
    if observed != ["[(Found via-wild)]", "[(Found via-wild)]", "[(Found 5)]"]:
        raise AssertionError(observed)
    print("PASS: 384 selections, edits, contextual heads and committed captures")


if __name__ == "__main__":
    main()
