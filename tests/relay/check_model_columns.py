"""Cross-check finite-model columns against independent scalar semantics."""
import argparse
from itertools import product
from pathlib import Path
import random

from check_together import run


OPS = {"c": 0, "next": 1, "minus": 2, "step": 3}
LIB = """!(import! &self algebra)
(= (successor $x) (% (+ 1 $x) 3))
(= (difference $x $y) (% (- (+ 3 $x) $y) 3))
(= (advance $x $y $z) (% (+ (* 2 $x) (* $y $z)) 3))
!(bind! &carrier (Carrier "C" &self (quote (("c" 1) ("next" successor)
                                            ("minus" difference) ("step" advance)))))
(= (outcome $result)
    (case $result (((CheckedFiniteModel $t $f $stats) $stats) ($other $other))))
"""
DECLS = " ".join(f'(Op "{name}" ({" ".join(["X"] * arity)}) X)' for name, arity in OPS.items())


def text(t):
    if isinstance(t, int):
        return f'(Var "v{t}")'
    op, *args = t
    return f'(App "{op}" ({" ".join(map(text, args))}))'


def value(t, xs):
    if isinstance(t, int):
        return xs[t]
    op, *args = t
    vs = [value(a, xs) for a in args]
    if op == "c":
        return 1
    if op == "next":
        return (1 + vs[0]) % 3
    if op == "minus":
        return (vs[0] - vs[1]) % 3
    if op == "step":
        return (2 * vs[0] + vs[1] * vs[2]) % 3
    raise ValueError(op)


def question(k, domain, l, r):
    ctx = " ".join(f'("v{i}" X)' for i in range(k))
    law = f'(Eq "law" ({ctx}) {text(l)} {text(r)})'
    theory = f'(Theory "test" (X) ({DECLS}) ({law}))'
    d = " ".join(map(str, domain))
    return f'!(outcome (algebra:check-finite-model (quote {theory}) &carrier (quote ({d}))))'


def expect(k, domain, l, r):
    for xs in product(domain, repeat=k):
        a, b = value(l, xs), value(r, xs)
        if a != b:
            env = " ".join(f'("v{i}" {x})' for i, x in enumerate(xs))
            return f'[(ModelRefuted "test" "C" "law" ({env}) {a} {b})]'
    n = len(domain)
    checks = n**k + sum(n**arity for arity in OPS.values())
    return f"[(ModelStats 1 {checks})]"

def cases():
    rng = random.Random(681)
    canonical = (0, 1, 2)
    duplicate = (1, 0, 2, 1)
    yield 1, duplicate, 0, ("next", ("next", ("next", 0)))
    yield 2, duplicate, 0, 1
    yield 4, canonical, 2, 1
    yield 0, canonical, ("c",), ("next", ("c",))

    def term(k, depth):
        if not depth or rng.randrange(3) == 0:
            return rng.randrange(k) if k else ("c",)
        op = rng.choice(list(OPS))
        return (op, *(term(k, depth - 1) for _ in range(OPS[op])))

    for i in range(72):
        k = rng.randrange(5)
        domain = list(duplicate if i % 4 == 0 else canonical)
        rng.shuffle(domain)
        l = term(k, 3)
        r = term(k, 3) if i % 3 else ("minus", l, ("minus", l, l))
        yield k, domain, l, r


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    binary = parser.parse_args().binary.resolve(strict=True)
    inputs = list(cases())
    for i in range(0, len(inputs), 6):
        group = inputs[i:i + 6]
        lines = run(binary, LIB + "\n".join(question(*t) for t in group))
        for test, got in zip(group, lines, strict=True):
            want = expect(*test)
            if got != want:
                raise AssertionError((test, want, got))

    source = LIB + question(30, (0, 1, 2), 7, ("next", ("next", ("next", 7)))) + """
!(bind! &id (quote (Theory "test" (X) ()
                    ((Eq "unit" (("x" X) ("y" X)) (Var "x") (Var "y"))))))
!(outcome (algebra:check-finite-model &id &carrier ()))
!(outcome (algebra:check-finite-model &id &carrier (quote (one one))))
!(algebra:check-finite-model &id &carrier (quote ($open)))
!(algebra:check-finite-model &id &carrier (collapse (amb a b)))
!(algebra:check-finite-model &id &carrier bogus)
"""
    result = run(binary, source)
    if result != [f"[(ModelStats 1 {3**30 + 40})]", "[(ModelStats 1 0)]", "[(ModelStats 1 4)]",
                  "[(ModelError ExpectedClosedData)]", "[(ModelError ExpectedClosedData)]",
                  "[(ModelError InvalidDomain)]"]:
        raise AssertionError(result)
    print(f"PASS: {len(inputs)} column comparisons, unused variables and 5 domain controls")


if __name__ == "__main__":
    main()
