"""Named substitution oracle for the closed entry points of Sealed."""
import argparse
from itertools import count
from pathlib import Path
import random

from check_together import run


EXAMPLE = Path(__file__).resolve().parents[2] / "examples/relay/sealed_code.metta"
A = "Sym", "Start"
B = "Sym", "(Left (Right Start))"


def write(t):
    if isinstance(t, str):
        return t
    tag, *args = t
    if tag == "Abs":
        name, body = args
        return f"(Abs (fn {name} {write(body)}))"
    return f"({tag} {' '.join(map(write, args))})"


def closed(t, names=()):
    if isinstance(t, str):
        return t in names
    tag, *args = t
    if tag == "Sym":
        return True
    if tag == "Seal":
        return closed(args[0])
    if tag == "Abs":
        return closed(args[1], (*names, args[0]))
    return all(closed(a, names) for a in args)


def replace(t, x, value):
    # The generator uses globally fresh binder names. No collision
    # between a name under the redex and a free name in its argument.
    if isinstance(t, str):
        return value if t == x else t
    tag, *args = t
    if tag in ("Sym", "Seal"):
        return t
    if tag == "Abs":
        return (tag, args[0], replace(args[1], x, value))
    return (tag, *(replace(a, x, value) for a in args))


def steps(t):
    if isinstance(t, str) or t[0] in ("Sym", "Seal"):
        return
    tag, *args = t
    if tag == "Abs":
        for body in steps(args[1]):
            yield tag, args[0], body
        return
    head = args[0]
    if tag == "Call" and head[0] == "Abs":
        yield replace(head[2], head[1], args[1])
    if tag == "Drop" and head[0] in ("Lift", "Seal"):
        yield head[1]
    if tag == "Lift" and closed(head) and not any(steps(head)):
        yield "Seal", head
    for i, a in enumerate(args):
        for result in steps(a):
            yield (tag, *args[:i], result, *args[i + 1:])


def cases():
    rng = random.Random(408)
    supply = count()

    def grow(depth, names):
        if not depth or rng.randrange(6) == 0:
            return rng.choice((A, B, *names))
        tag = rng.choice(("Abs", "Lift", "Drop", "Call", "Seal"))
        if tag == "Abs":
            fresh = f"v{next(supply)}"
            return tag, fresh, grow(depth - 1, (*names, fresh))
        if tag == "Call":
            return tag, grow(depth - 1, names), grow(depth - 1, names)
        return tag, grow(depth - 1, () if tag == "Seal" else names)

    for i in range(40):
        t = grow(4, ())
        yield t
        yield "Lift", t
        yield "Drop", ("Seal", t)
        yield "Call", ("Abs", "arg", grow(3, ("arg",))), t
    # In the body of the outer lambda a free name in a beta operand
    # must refer to the outside, not to the result's fresh binder.
    yield "Abs", "x", ("Call", ("Abs", "y", ("Abs", "z", "y")), "x")
    yield "Abs", "x", ("Lift", ("Abs", "y", "x"))
    yield "Lift", ("Abs", "x", ("Lift", "x"))
    yield "Abs", "x", ("Seal", ("Abs", "y", "x"))
    yield "Call", ("Abs", "x", ("Seal", "x")), A
    yield "Drop", ("Seal", ("Call", ("Abs", "x", ("Seal", "x")), B))


ASK = """!(import! &self theory)
(= (lookup-step $proposals $target)
   (foldl-atom $proposals Unknown $prev ($id $term)
      (if (== $term $target) $id $prev)))
(= (probe $t $proposals)
   (case (theory:infer Sealed (quote (step $t)) 300000)
     (((Inferred Sealed (step $source $target)) (lookup-step $proposals $target))
      ($other $other))))
"""


YES, NO = "[(Checked Sealed)]", "[(NotDerived Sealed)]"


def compare(binary, terms):
    for offset in range(0, len(terms), 8):
        batch = terms[offset:offset+8]
        queries = []
        expected = []
        for t in batch:
            literal = write(t)
            good = closed(t)
            targets = list(dict.fromkeys(steps(t))) if good else []
            choices = " ".join(f"(r{i} {write(u)})" for i, u in enumerate(targets))
            queries += [f"!(theory:check Sealed (quote (closed {literal})) 300000)",
                        f"!(theory:check Sealed (quote (ready {literal})) 300000)",
                        f"!(probe (quote {literal}) (quote ({choices})))"]
            expected += [YES if good else NO, YES if good and not targets else NO,
                         {f"r{i}" for i in range(len(targets))} if targets else NO]
        rows = run(binary, ASK + "\n".join(queries))
        for q, got, want in zip(queries, rows, expected, strict=True):
            actual = set(got[1:-1].split(", ")) if isinstance(want, set) else got
            if actual != want:
                raise AssertionError((q, got, want))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    sample = run(binary, EXAMPLE.read_text() + """
!(bind! &goal (quote (step (Drop (Lift (Sym Start))) (Sym Start))))
!(bind! &receipt (theory:article (theory:derive Sealed &goal 60000)))
!(theory:replay Sealed &goal &receipt 60000)
!(theory:replay Sealed (quote (step (Drop (Lift (Sym Start))) (Drop (Seal (Sym Start))))) &receipt 60000)
!(theory:check Sealed (quote (step (Drop (Lift (Sym Start))) (Drop (Seal (Sym Start))))) 60000)
!(theory:check Sealed (quote (step (Abs (fn x (Call (Abs (fn y (Abs (fn x y)))) x)))
                             (Abs (fn a (Abs (fn b a)))))) 60000)
!(theory:check Sealed (quote (step (Abs (fn x (Call (Abs (fn y (Abs (fn x y)))) x)))
                             (Abs (fn a (Abs (fn b b)))))) 60000)
!(theory:check Sealed (quote (step (Lift (Abs (fn x x))) (Seal (Abs (fn y y))))) 0)
""")
    if (sample[:6] != [NO, YES, YES, NO,
            "[(Route (Lift (Sym Start)) (Seal (Sym Start)) (Sym Start))]",
            "[(Observe (NotDerived Sealed) (Call (Abs (Lam (idx 0))) (Sym Start)))]"] or
            sorted(sample[6][1:-1].split(", ")) != ["(Drop (Seal (Sym Start)))", "(Sym Start)"] or
            sample[7:] != [YES, "[(Rejected article)]", YES, YES, NO, "[(Pending budget)]"]):
        raise AssertionError(sample)
    terms = list(cases())
    compare(binary, terms)
    print(f"PASS: {len(terms)} sealed terms, scope, normality and successor sets")


if __name__ == "__main__":
    main()
