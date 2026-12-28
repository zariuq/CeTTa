"""Cross the implicit/explicit path boundary in both directions."""
import argparse
from itertools import product
from pathlib import Path

from check_together import run
from transport_support import S, check as require, parse_row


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


def dependent_uses(i, j):
    """The destination family, binder or endpoint itself needs transport."""
    small = f"(Id (Sort {i}) Nat Nat)"
    wide = f"(Id (Sort {j}) Nat Nat)"
    family = f"(Pi q {wide} (Sort 0))"
    fun = f"(Pi q {wide} (App P q))"
    body = f"(fn p {small} (fn P {family} "
    target = f"(Pi p {small} (Pi P {family} "
    yield "call", body + f"(fn f {fun} (App f p))))", target + f"(Pi f {fun} (App P p))))", 1
    yield "domain", body + "(fn z (App P p) z)))", target + "(Pi z (App P p) (App P p))))", 1
    yield "endpoint", f"(fn p {small} (Refl p))", f"(Pi p {small} (Id {wide} p p))", 3
    yield "dependent", (body + "(fn z (App P p) (Pair z (Refl z)))))"), (
        target + "(Pi z (App P p) (Sigma w (App P p) (Id (App P p) w z)))))"), 1
    yield "pair", f"(fn p {small} (Pair p (Refl p)))", (
        f"(Pi p {small} (Sigma w {wide} (Id {wide} w p)))"), 4


def pair_routes(binary):
    # Moving the result of the call involves Fst (App ...), which
    # requires computation below the projection. The other routes
    # start with the constructed pair or a particular field.
    for i, j in ((0, 1), (0, 2), (1, 2)):
        _, term, ty, _ = next(c for c in dependent_uses(i, j) if c[0] == "pair")
        row, = run(binary, PRELUDE + f"""
!(let (Translation $id $ask (Has $t $a) $proof)
   (judgment:translate &m (quote (Has {term} {ty})) 500000) $t)
""")
        terms = [parse_row(f"[{term}]") for term in row[1:-1].split(", ")]
        kinds = []
        for lam, _, pair in terms:
            tag, left, right = pair
            require((lam, tag, left[0]) == (S("Lam"), S("Pair"), S("J")), pair)
            source = left[-1]
            if source == (S("idx"), 0):
                kinds.append(("direct", right[0].text))
            else:
                require(source[0] == S("Fst"), source)
                kinds.append((source[1][0].text, right[0].text))
        require(sorted(kinds) == [("App", "J"), ("Pair", "J"),
                                  ("direct", "J"), ("direct", "Refl")], kinds)


def translations(binary):
    pair_routes(binary)
    # The type and the term must be recovered from the same derivation.
    # Preserve routes, including several ways of transporting a pair.
    script = PRELUDE + """
(= (roundtrip $source)
   (let* (($route (judgment:translate &m $source 500000))
          ((Translation $k (Has $t $a) (Has $u $b) $proof) $route)
          ($same (judgment:check-translation &m $source (Has $u $b) $proof 500000))
          ($wrong-type (judgment:check-translation &m $source (Has $u $a) $proof 500000))
          ($wrong-value (judgment:check-translation &m $source (Has $t $b) $proof 500000)))
      (CheckedRoute (== $route $same) $wrong-type $wrong-value)))
(= (selected $source)
   (let* (($route (judgment:translate-one &m $source 500000))
          ((Translation $k $q (Has $u $b) $proof) $route)
          ($same (judgment:check-translation &m $source (Has $u $b) $proof 500000)))
     (Selected (== $route $same) (== $q $source))))
"""
    n = 0
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        # Replay each pair of levels in an independent receiver.
        batch, want = script, []
        for _, t, a, count in dependent_uses(i, j):
            batch += f"!(selected (quote (Has {t} {a})))\n!(roundtrip (quote (Has {t} {a})))\n"
            want.append("[(Selected True True)]")
            want.append("[" + ", ".join(["(CheckedRoute True (Rejected article) (Rejected article))"] * count) + "]")
            n += count
        check(binary, batch, want)
    example = EXAMPLE.with_name("translated_family.metta").read_text()
    check(binary, '!(import! &self theory)\n' + example + """
!(judgment:translate &m &question 0)
!(judgment:translate &m bad 5000)
!(judgment:check-translation &m &question bad junk 5000)
!(judgment:check-translation &m &question (quote (Has $open Nat)) junk 5000)
!(judgment:check-translation &m &question &question junk 5000)
!(judgment:translate-one &m &question 0)
!(judgment:translate-one &m &question 1)
!(theory:select ExplicitPaths (quote (translate zero (Sort 0))) 50000)
!(theory:select ExplicitPaths (quote (translate $open Nat)) 50000)
""", ["[(Replay True (Rejected article) (Rejected article))]",
      "[(Normal (Id (Id (Sort 1) Nat Nat) (Refl Nat) (Refl Nat)) (Refl (Refl Nat)))]",
      "[(Pending budget)]", "[(Outside source)]", "[(Outside target)]", "[(Outside open)]",
      "[(Outside article)]", "[(Pending budget)]", "[(Pending level)]",
      "[(Pending selection)]", "[(Outside open)]"])
    return n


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
    print(f"PASS: {levels(binary)} path inclusions, direct and under binders; "
          f"{translations(binary)} dependent routes with mismatched controls")


if __name__ == "__main__":
    main()
