#!/usr/bin/env python3
"""Check scoped ground congruence against finite equivalence closure by enumeration."""
from itertools import combinations
from pathlib import Path
import random
import subprocess
import sys
import tempfile


def show(t):
    return "(" + " ".join(map(show, t)) + ")" if isinstance(t, tuple) else t


def subterms(t):
    yield t
    if isinstance(t, tuple):
        for arg in t:
            yield from subterms(arg)


def partition(terms, equations):
    # Include the observed context, even when it never occurred in a row.
    universe = dict.fromkeys(u for t in terms for u in subterms(t))
    atoms = list(universe)
    classes = {x: i for i, x in enumerate(atoms)}

    def join(x, y):
        left, right = classes[x], classes[y]
        if left == right:
            return False
        for t in atoms:
            if classes[t] == right:
                classes[t] = left
        return True

    for a, b in equations:
        join(a, b)
    compounds = [t for t in atoms if isinstance(t, tuple)]
    changed = True
    while changed:
        changed = False
        for a, b in combinations(compounds, 2):
            if len(a) == len(b) and all(classes[x] == classes[y] for x, y in zip(a, b)):
                changed |= join(a, b)
    return classes


def trial(seed):
    rng = random.Random(seed)
    terms = ["a", "b", "c", "d", "f", "g", ()]
    for _ in range(13):
        terms.append((rng.choice(["f", "g"]), rng.choice(terms)))
        terms.append(("pair", rng.choice(terms), rng.choice(terms)))
    terms.extend([("f", "b"), ("g", "a"), ("f", ("f", "a")), ("pair", "a", "b")])
    eq = [("a", "b"), ("f", "g"), (("f", "a"), "c")]
    eq.extend(rng.sample(terms, 2) for _ in range(5))
    facts = [(rng.choice(["=e", "=e>", "=e<"]), a, b) for a, b in eq]
    lines = ["!(bind! &s (new-space))"] + [f"!(add-atom &s {show(t)})" for t in facts]
    expected = []
    for step in range(3):
        part = partition(terms, [(a, b) for _, a, b in facts])
        pairs = [(("g", "a"), "c"), (("f", "b"), "c")]
        pairs.extend(rng.sample(terms, 2) for _ in range(23))
        for a, b in pairs:
            lines.append(f"!(Answer (eq:same &s {show(a)} {show(b)}))")
            expected.append((part[a] == part[b], step, a, b))
        if step < 2:
            lines.append(f"!(remove-atom &s {show(facts.pop(0))})")
    return lines, expected


def fixed():
    def tower(x):
        return "(g " * 120 + x + ")" * 120

    lines = [
        "!(bind! &s (new-space))",
        "!(add-atom &s (=e a b))",
        "!(add-atom &s (=e (h (g (f b))) c))",
        "!(Answer (eq:same &s (h (g (f a))) c))",
        "!(Answer (== (eq:norm &s (h (g (f b)))) c))",
        f"!(add-atom &s (=e {tower('b')} special))",
        f"!(Answer (eq:same &s {tower('a')} special))",
        f"!(add-atom &s (row {tower('b')}))",
        f"!(Answer (== (collapse (eq:match &s (row {tower('$x')}) $x)) (b)))",
        "!(add-atom &s (=e> () mark))",
        "!(Answer (eq:same &s () mark))",
        "!(add-atom &s (=e> loop (f loop)))",
        "!(Answer (eq:same &s loop (f (f loop))))",
        "!(remove-atom &s (=e a b))",
        f"!(Answer (eq:same &s {tower('a')} special))",
        f"!(Answer (eq:same &s {tower('b')} special))",
    ]
    return lines, [(v, "deep", i, "") for i, v in enumerate([True]*6 + [False, True])]


def main(binary):
    total = 0
    with tempfile.TemporaryDirectory(prefix="alias-compound-") as work:
        source = Path(work) / "terms.metta"
        for seed in range(-1, 21):
            lines, expected = fixed() if seed == -1 else trial(seed)
            source.write_text("\n".join(lines) + "\n")
            for mode in ("he", "petta"):
                proc = subprocess.run([binary, "--lang", mode, "--profile", "extended", source],
                                      check=True, capture_output=True, text=True)
                values = [s.strip("[]").lower() for s in proc.stdout.splitlines()]
                answers = [s for s in values if s.startswith("(answer ")]
                if proc.stderr or len(answers) != len(expected) or any("error" in s for s in values):
                    raise AssertionError((mode, seed, proc.stderr[:120], values[:12]))
                for actual, (ok, step, a, b) in zip(answers, expected):
                    if actual != f"(answer {str(ok).lower()})":
                        raise AssertionError((mode, seed, step, a, b, actual, ok))
                total += len(answers)
    print(f"PASS: {total} ground congruence, edit, deep matching and normalization checks")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
