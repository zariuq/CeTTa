"""Cross the implicit/explicit path boundary in both directions."""
import argparse
from itertools import product
from pathlib import Path

from check_together import run


EXAMPLE = Path(__file__).resolve().parents[2] / "examples/relay/explicit_paths.metta"
PRELUDE = """!(import! &self judgment)
!(import-as! &self mathematics math)
!(import! &self theory)
!(bind! &m (math:freeze))

(= (probe (Has $f $ty))
   (let* (($raw (theory:check ExplicitPaths (quote (checks $f $ty)) 500000))
          ($expanded (judgment:explicit &m (quote (Has $f $ty)) 500000)))
     (case $expanded
       (((Has $g $type)
         (let $compare (type:equal $ty $f $g)
           (Pair (car-atom $raw) (car-atom $compare))))
        ($bad (Pair (car-atom $raw) (car-atom $bad)))))))
"""


def check(binary, code, want):
    rows = run(binary, code)
    if rows != want:
        raise AssertionError((code[-450:], want, rows))


def arrows(i, j):
    a, b = f"(Sort {i})", f"(Sort {j})"
    small = f"(Id {a} Nat Nat)"
    large = f"(Id {b} Nat Nat)"
    target = f"(Pi p {small} {large})"
    yield f"(fn p {small} p)", target
    yield (f"(fn x {a} (fn y {a} (fn p (Id {a} x y) p)))",
           f"(Pi x {a} (Pi y {a} (Pi p (Id {a} x y) (Id {b} x y))))")
    for x, y, d, e in [("p", "zero", large, "Nat"), ("zero", "p", "Nat", large),
                       ("p", "p", large, large)]:
        yield f"(fn p {small} (Pair {x} {y}))", f"(Pi p {small} (Sigma z {d} {e}))"
    s = f"(Sigma p {small} (Id {small} p p))"
    t = f"(Sigma p {large} (Id {large} p p))"
    yield f"(fn z {s} z)", f"(Pi z {s} {t})"


def levels(binary):
    count = 0
    for i, j in product(range(4), repeat=2):
        terms = list(arrows(i, j))
        code = PRELUDE + "\n".join(f"!(probe (quote (Has {t} {a})))" for t, a in terms)
        verdict = ("Checked Equal" if i == j else
                   "NotDerived Rejected" if i < j else "NotDerived SourceRefused")
        check(binary, code, [f"[(Pair {verdict})]"] * len(terms))
        count += len(terms)
    return count


def controls(binary):
    routes, short = run(binary, PRELUDE + """
!(bind! &req (quote (Has (Ann (Id (Sort 1) Nat Nat) (Refl Nat)) (Id (Sort 1) Nat Nat))))
!(let (Expansion $k $q (Has (Ann $ty $t) $T) $p $v)
    (judgment:expand &m &req 500000) (Via (car-atom $t)))
!(judgment:explicit &m &req 500000)
""")
    if (sorted(routes[1:-1].split(", ")) != ["(Via J)", "(Via Refl)"] or
            short != "[(Has (Refl Nat) (Id (Sort 1) Nat Nat))]"):
        raise AssertionError((routes, short))
    check(binary, EXAMPLE.read_text() + """
!(judgment:explicit &m &request 0)
!(judgment:explicit &m &request 1)
""", ["[(Pair (Checked Dependent) (NotDerived ExplicitPaths))]",
      "[(Path (Checked ExplicitPaths) (Rejected article) "
      "(Equal (Pi (Sort 0) (Pi (Sort 0) (Pi (Id (Sort 0) (idx 1) (idx 0)) "
      "(Id (Sort 2) (idx 2) (idx 1)))))) not-convertible (Normal (Id (Sort 2) Nat Nat) (Refl Nat)))]",
      "[(Normal (Sigma (Id (Sort 2) Nat Nat) (Id (Id (Sort 2) Nat Nat) (Refl Nat) (Refl Nat))) "
      "(Pair (Refl Nat) (Refl (Refl Nat))))]", "[(Pending budget)]", "[(Pending level)]"])

    def p(level):
        return f"(Id (Sort {level}) Nat Nat)"

    # The same two-step action can be requested inside the operand or
    # inside the operator. A direct action has only one J.
    def lift(i, tail):
        return f"(J (Sort {i}) Nat (Lam (Lam (Id (Sort {i+1}) Nat (idx 1)))) (Refl Nat) Nat {tail})"
    cases = [(f"(Ann {p(1)} p)", 1), (f"(App (fn q {p(1)} q) p)", 1),
             (f"(App (fn q {p(2)} q) (Ann {p(1)} p))", 2),
             (f"(App (fn x Nat (Ann {p(1)} p)) zero)", 1),
             (f"(App (fn a {p(1)} (Ann {p(2)} a)) p)", 2)]
    questions = []
    want = []
    for body, level in cases:
        ty = f"(Pi p {p(0)} {p(level)})"
        questions.append(f"!(judgment:explicit &m (quote (Has (fn p {p(0)} {body}) {ty})) 500000)")
        step = lift(0, "(idx 0)")
        if level == 2:
            step = lift(1, step)
        want.append(f"[(Has (Lam {p(0)} {step}) (Pi {p(0)} {p(level)}))]")
    check(binary, PRELUDE + "\n".join(questions), want)

    # A bad operand cannot disappear by reducing a constant function.
    # A proof transported out of a sigma must end at the right image.
    small = p(0)
    wrong = "(Id (Sort 2) Nat Bool)"
    bundle = f"(Sigma p {small} (Id {small} p p))"
    changed = f"(Sigma p {p(2)} (Id {p(2)} p (Refl Nat)))"
    checks = [
        f"(fn p {small} p) (Pi p {small} {wrong})",
        f"(fn p {small} (Ann {wrong} p)) (Pi p {small} {wrong})",
        f"(fn p {small} (App (fn q {wrong} zero) p)) (Pi p {small} Nat)",
        f"(fn z {bundle} z) (Pi z {bundle} {changed})",
        "(fn x (Sort 0) x) (Pi x (Sort 1) (Sort 1))",
        "(fn x (Sort 0) (quote x)) (Pi x (Sort 0) (Code (Sort 0)))",
    ]
    code = PRELUDE + "\n".join(
        f"!(car-atom (judgment:explicit &m (quote (Has {q})) 500000))\n"
        f"!(car-atom (theory:infer ExplicitPaths (quote (elaborate {q})) 500000))"
        for q in checks)
    check(binary, code, ["[SourceRefused]", "[NotDerived]"] * len(checks))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    controls(binary)
    print(f"PASS: {levels(binary)} path inclusions, direct and under binders")


if __name__ == "__main__":
    main()
