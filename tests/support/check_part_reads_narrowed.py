#!/usr/bin/env python3
"""Reads of parts narrowed by the containment index, against reads of every
stored atom: transform's reads and takes of (part:match P [A]) answer the
same, byte for byte, with the index (CETTA_TRANSFORM_PARTS_NARROW=1, at any
size) and without it (=0), the same selections in the same order with the
same multiplicities, and the edits leave the same spaces.

The programs are generated from a fixed seed, in HE and in PeTTa's two
profiles: spaces of plain atoms, nested terms, numbers (HE's 1 meets 1.0),
strings, stored variables (never met, the match being one way), atoms
holding a space (kept whole by the index), duplicates, and a stack, a
queue, a set and a priority space besides the plain space (the priority
space read whole, its order being its index's); patterns taken from
stored parts and generalized by variables, ground ones, head-only ones,
with and without an address, alone and in conjunctions; takes that edit
parts, adds and removals between them.  Each run with the index must have
narrowed reads.

    check_part_reads_narrowed.py PROGRAMS OPERATIONS CETTA...

CETTA... is the command that runs the interpreter (the build's binary, or
its wrapper and binary).
"""
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

HEADS = ["box", "pair", "cell", "wrap", "k", "seed"]
SYMBOLS = ["seed", "red", "blue", "hole", "box", "k"]


class Gen:
    def __init__(self, rng, dialect):
        self.rng = rng
        self.dialect = dialect
        self.fresh = 0

    def var(self):
        self.fresh += 1
        return f"$v{self.fresh}"

    def leaf(self, stored):
        r = self.rng.random()
        if r < 0.62:
            return self.rng.choice(SYMBOLS)
        if r < 0.74:
            return self.rng.choice(["1", "2"])
        if r < 0.80:
            return "1.0"
        if r < 0.86:
            return '"s"'
        return self.var() if stored else self.rng.choice(SYMBOLS)

    def term(self, depth, stored):
        if depth == 0 or self.rng.random() < 0.35:
            return self.leaf(stored)
        n = self.rng.choice([0, 1, 1, 2, 2, 3])
        head = self.rng.choice(HEADS)
        return "(" + " ".join([head] + [self.term(depth - 1, stored)
                                        for _ in range(n)]) + ")"

    def atom(self):
        n = self.rng.choice([1, 2, 2, 3])
        head = self.rng.choice(HEADS)
        return "(" + " ".join([head] + [self.term(2, True) for _ in range(n)]) + ")"


def parse(text):
    """A term as nested lists of strings."""
    tokens = text.replace("(", " ( ").replace(")", " ) ").split()
    pos = 0

    def go():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok != "(":
            return tok
        items = []
        while tokens[pos] != ")":
            items.append(go())
        pos += 1
        return items
    return go()


def show(t):
    return t if isinstance(t, str) else "(" + " ".join(show(x) for x in t) + ")"


def subterms(t):
    yield t
    if isinstance(t, list):
        for x in t[1:]:
            yield from subterms(x)


def has_var(t):
    return t.startswith("$") if isinstance(t, str) else any(has_var(x) for x in t)


def generalize(g, t):
    """T with some of its ports' subterms replaced by fresh variables."""
    if isinstance(t, str) or g.rng.random() < 0.25:
        return g.var() if g.rng.random() < 0.3 else t
    return [t[0]] + [g.var() if g.rng.random() < 0.35 else generalize(g, x)
                     for x in t[1:]]


def rename_stored_vars(g, t):
    if isinstance(t, str):
        return g.var() if t.startswith("$") else t
    return [rename_stored_vars(g, x) for x in t]


def pattern(g, atoms):
    r = g.rng.random()
    if atoms and r < 0.8:
        src = parse(g.rng.choice(atoms))
        part = g.rng.choice(list(subterms(src)))
        part = rename_stored_vars(g, part)
        if g.rng.random() < 0.5:
            part = generalize(g, part)
        return show(part)
    if r < 0.9:
        head = g.rng.choice(HEADS)
        return "(" + " ".join([head] + [g.var() for _ in range(g.rng.choice([0, 1, 2]))]) + ")"
    return g.term(2, False)


def quoted(g, x):
    return f"(quote {x})" if g.dialect == "he" else x


def program(seed, dialect, profile, operations):
    rng = random.Random(seed)
    g = Gen(rng, dialect)
    lines = []
    if dialect == "petta":
        lines.append("!(import! &self (library lib_transform))")
    lines.append("!(import! &self part)")
    lines.append("(= (show $s) (collapse (get-atoms $s)))")
    spaces = ["&s"]
    lines.append("!(bind! &s (new-space))")
    if profile == "extended":
        for name, kind in [("&k", "stack"), ("&q", "queue"), ("&t", "set"),
                           ("&r", "priority")]:
            lines.append(f"!(bind! {name} (new-space {kind}))")
            spaces.append(name)
    atoms = {s: [] for s in spaces}
    for s in spaces:
        for _ in range(rng.randint(70, 110) if s == "&s" else rng.randint(5, 20)):
            a = g.atom()
            atoms[s].append(a)
            lines.append(f"!(add-atom {s} {a})")
            if rng.random() < 0.08:
                lines.append(f"!(add-atom {s} {a})")
                atoms[s].append(a)
    # An atom holding a space, which the index keeps whole.
    lines.append("!(let $o (new-space) (add-atom &s (holds $o seed)))")
    for _ in range(operations):
        s = rng.choice(spaces) if rng.random() < 0.3 else "&s"
        r = rng.random()
        if r < 0.40:
            p = pattern(g, atoms[s])
            vs = sorted({t for t in p.replace("(", " ").replace(")", " ").split()
                         if t.startswith("$")})
            template = rng.choice(["found", f"(got {' '.join(vs)})" if vs else "found"])
            lines.append(f"!(collapse (transform {s} (read (part:match {p})) {template}))")
        elif r < 0.55:
            p = pattern(g, atoms[s])
            lines.append(f"!(collapse (transform {s} (read (part:match {p} $at)) "
                         f"{quoted(g, '$at')}))")
        elif r < 0.65:
            p1, p2 = pattern(g, atoms[s]), pattern(g, atoms[s])
            lines.append(f"!(collapse (transform {s} (, (read (part:match {p1})) "
                         f"(read (part:match {p2}))) found))")
        elif r < 0.80:
            p = pattern(g, atoms[s])
            made = g.term(1, False)
            lines.append(f"!(collapse (transform {s} (take (part:match {p})) {made}))")
        elif r < 0.88:
            a = g.atom()
            atoms[s].append(a)
            lines.append(f"!(add-atom {s} {a})")
        elif r < 0.94 and atoms[s]:
            a = rng.choice(atoms[s])
            lines.append(f"!(remove-atom {s} {a})")
        else:
            lines.append(f"!(show {s})")
    for s in spaces:
        lines.append(f"!(show {s})")
    return "\n".join(lines) + "\n"


def run(cetta, path, dialect, profile, narrow):
    env = dict(os.environ)
    env["CETTA_TRANSFORM_PARTS_NARROW"] = narrow
    env["CETTA_TRANSFORM_TRACE"] = "1"
    args = cetta + ["--lang", dialect]
    if profile == "extended":
        args += ["--profile", "extended"]
    p = subprocess.run(args + [str(path)], env=env, capture_output=True, timeout=300)
    narrowed = sum(1 for line in p.stderr.decode(errors="replace").splitlines()
                   if line.startswith("[transform] parts narrowed"))
    return p.returncode, p.stdout, narrowed


def main():
    programs, operations = int(sys.argv[1]), int(sys.argv[2])
    cetta = sys.argv[3:]
    routes = [("he", "extended"), ("petta", "stable"), ("petta", "extended")]
    failures = 0
    total_narrowed = 0
    with tempfile.TemporaryDirectory(dir="runtime") as tmp:
        for dialect, profile in routes:
            for i in range(programs):
                text = program(1000 * routes.index((dialect, profile)) + i,
                               dialect, profile, operations)
                path = Path(tmp) / f"narrow-{dialect}-{profile}-{i}.metta"
                path.write_text(text)
                rc0, out0, n0 = run(cetta, path, dialect, profile, "0")
                rc1, out1, n1 = run(cetta, path, dialect, profile, "1")
                total_narrowed += n1
                if n0 != 0 or n1 == 0 or rc0 != rc1 or out0 != out1:
                    failures += 1
                    keep = Path("runtime") / path.name
                    keep.write_text(text)
                    print(f"FAIL: {dialect} {profile} program {i} ({keep}): "
                          f"exit {rc0}/{rc1}, narrowed {n0}/{n1}, "
                          f"outputs {'equal' if out0 == out1 else 'differ'}")
    if failures:
        sys.exit(1)
    print(f"PASS: {programs * len(routes)} generated programs of {operations} "
          f"operations answer alike with reads of parts narrowed by the "
          f"containment index ({total_narrowed} reads narrowed) and with every "
          f"stored atom read, in HE and PeTTa's two profiles")


if __name__ == "__main__":
    main()
