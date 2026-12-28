"""Neutral eliminations: open methods, endpoints, applications and binders."""
import argparse
from pathlib import Path

from check_principles import exact
from check_typed_agreement import ACCEPT, PROVED, REFUSE, PRELUDE, cases
from transport_support import ROOT, S, check, parse_row, run


PROGRAM = ROOT / "examples/relay/blocked_comparisons.metta"


def beta(x, domain="Nat"):
    return f"(App (fn temp {domain} temp) {x})"


def fold(z="zero", step="(succ h)", motive="Nat", n="n"):
    return (f"(IndG Nat (Params) (fn i {motive}) (Cases (Case zero {z}) "
            f"(Case succ (fn i (fn h {step})))) (Indices) {n})")


def natural(left, right, ty="Nat"):
    return f"(agrees (Pi n Nat {ty}) (fn n Nat {left}) (fn n Nat {right}))"


def path(motive="(fn y (fn p Nat))", base="zero", endpoint="n", proof="q"):
    return f"(J Nat zero {motive} {base} {endpoint} {proof})"


def based(left, right, ty="Nat"):
    def wrap(body):
        return f"(fn n Nat (fn q (Id Nat zero n) {body}))"
    return f"(agrees (Pi n Nat (Pi q (Id Nat zero n) {ty})) {wrap(left)} {wrap(right)})"


def both(make, left, right, verdict, ty="Nat"):
    for a, b in ((left, right), (right, left)):
        yield make(a, b, ty), verdict


def matrix():
    # Normalizing one subterm in any combination leaves the same
    # rule. In contrast, the unused method can change at input zero.
    for mask in range(1, 16):
        z = beta("zero") if mask & 1 else "zero"
        body = beta("(succ h)") if mask & 2 else "(succ h)"
        family = "(App (fn k Nat Nat) i)" if mask & 4 else "Nat"
        n = beta("n") if mask & 8 else "n"
        yield natural(fold(), fold(z, body, family, n)), ACCEPT
    for other in (fold(z="(succ zero)"), fold(step="(succ i)"),
                  fold(step="h"), fold(n="(succ n)")):
        yield from both(natural, fold(), other, REFUSE)
    yield natural(fold(n="zero"), fold(step="i", n="zero")), ACCEPT
    yield natural(fold(n="zero"), fold(step="True", n="zero")), REFUSE
    fn = "(Pi k Nat Nat)"
    for make, left, right in (
        (natural, fold("(fn x Nat x)", "h", fn),
         fold(f"(fn x Nat {beta('x')})", "h", fn)),
        (based, path(f"(fn y (fn p {fn}))", "(fn x Nat x)"),
         path(f"(fn y (fn p {fn}))", f"(fn x Nat {beta('x')})")),
    ):
        yield from both(make, left, right, ACCEPT, fn)
        yield from both(make, f"(App {left} zero)", f"(App {right} zero)", ACCEPT)
        yield make(f"(App {left} zero)", f"(App {right} (succ zero))"), REFUSE

    pair = "(Sigma k Nat (Id Nat k k))"
    a = fold("(Pair zero (Refl zero))", "h", pair)
    b = fold(f"(Pair {beta('zero')} (Refl zero))", "h", pair)
    yield from both(natural, a, b, ACCEPT, pair)
    yield from both(natural, f"(Fst {a})", f"(Fst {b})", ACCEPT)
    yield from both(natural, f"(Snd {a})", f"(Snd {b})", ACCEPT,
                    f"(Id Nat (Fst {a}) (Fst {a}))")

    # A fold returns the type expected by a second question.
    a = fold("Nat", "h", "(Sort 0)")
    for body, verdict in (("(App (fn k Nat Nat) zero)", ACCEPT), ("Bool", REFUSE)):
        b = fold(body, "h", "(Sort 0)")
        yield from both(natural, a, b, verdict, "(Sort 0)")
        yield (f"(checks (fn n Nat (fn v {a} v)) (Pi n Nat (Pi v {a} {b})))",
               PROVED if verdict == ACCEPT else REFUSE)


    # A motive binds its endpoint before the path. Explicit and
    # inferred domains may mix; a domain cannot mention the wrong index.
    for outer in ("y", "y Nat"):
        for inner in ("p", "p (Id Nat zero y)"):
            f = f"(fn {outer} (fn {inner} (App (fn k Nat Nat) y)))"
            yield from both(based, path(), path(f, beta("zero")), ACCEPT)
            g = f"(fn {outer} (fn {inner} (Id (Id Nat zero y) p p)))"
            direct = "(fn y (fn p (Id (Id Nat zero y) p p)))"
            proof = "(Refl (Refl zero))"
            yield from both(based, path(direct, proof), path(g, proof), ACCEPT, "(Id (Id Nat zero n) q q)")
    for f in ("(fn y Bool (fn p Nat))", "(fn y Nat (fn p (Id Nat zero zero) Nat))",
              "(fn y (fn p (Id Nat y zero) Nat))", "(fn y Nat (fn p Nat Nat))"):
        yield from both(based, path(), path(f), REFUSE)
    yield from both(based, path(), path(base="(succ zero)"), REFUSE)
    yield from both(based, path(), path(endpoint=beta("n")), ACCEPT)
    yield from both(based, path(), path(proof=beta("q", "(Id Nat zero n)")), ACCEPT)
    yield from both(based, path(), "zero", REFUSE)
    yield from both(based, path(endpoint="zero", proof="(Refl zero)"), "zero", ACCEPT)
    yield from both(based, path(endpoint="zero", proof="(Refl zero)"),
                    path(base="True", endpoint="zero", proof="(Refl zero)"), REFUSE)


def articles(binary):
    intro = PRELUDE + """
!(import! &self article)
(= (inspect-proof $q $q2)
   (let* (((Readings $claim (Evidence $service $goal $proof $steps) $issuer)
            (judgment:compare &m $q 150000))
          ((Readings $target $check (Judged $id $ask $native))
            (judgment:replay &m $q2 $proof 150000)))
      (Against $check (car-atom $native)
        (article:usage Dependent $q $proof 150000))))
"""
    changed = [
        (natural(fold(), fold(step=f"(succ {beta('h')})")), natural(fold(), fold(step="(succ i)")),
         {"ElimValue", "NumberElim"}),
        (based(path(), path("(fn y Nat (fn p (App (fn k Nat Nat) y)))")),
         based(path(), path(base="(succ zero)")), {"ElimValue", "PathElim", "OpenPath"}),
    ]
    for claim, other, names in changed:
        row, = run(binary, intro + f"!(inspect-proof (quote {claim}) (quote {other}))")
        tag, proof, native, uses = parse_row(row)
        check((tag, proof, native) == (S("Against"), (S("Rejected"), S("article")), S("Rejected")), row)
        check(uses[0] == S("Rules") and {S(n) for n in names} <= set(uses[1]), row)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    target = parser.parse_args().binary.resolve(strict=True)
    no = "(Report Rejected (NotDerived Dependent))"
    yes = "(Report Equal (Replay True))"
    exact(target, PROGRAM, no, yes, yes, no)
    articles(target)
    rows = list(matrix())
    cases(target, rows)
    print(f"PASS: {len(rows)} blocked comparisons, method, motive, proof and observation controls")
