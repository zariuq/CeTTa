"""Cross-check scoped comparison without treating a failed search as a refutation."""
import argparse
from pathlib import Path

from check_principles import exact
from transport_support import ROOT, S, check, parse_row, run


PROGRAM = ROOT / "examples/relay/compare_packages.metta"
PRELUDE = PROGRAM.read_text().split("!(agree &type", 1)[0]
ACCEPT = "(Report Equal Evidence (Replay True))"
REFUSE = "(Report Rejected (NotDerived Dependent))"
PROVED = "(Report Checked Evidence (Replay True))"


def controls(binary):
    exact(binary, PROGRAM, ACCEPT, REFUSE, PROVED, ACCEPT, REFUSE, REFUSE)
    # A bare binder is available in ExplicitPaths and ScopedEquations.
    # Conversion must not introduce Core's extra identity inclusion there.
    exact(binary, """
!(import! &self theory)
!(bind! &s (quote (Pi f (Pi n Nat Nat) (Pi n Nat Nat))))
!(bind! &short (quote (fn f (fn y (App f y)))))
!(bind! &wrong (quote (fn f (fn y (App f (succ y))))))
(= (ask-at $profile $t $expansion)
   (theory:check $profile (quote (agrees $t (fn f f) $expansion)) 150000))
!(ask-at ExplicitPaths &s &short)
!(ask-at ExplicitPaths &s &wrong)
!(ask-at ScopedEquations &s &short)
!(theory:check CubicalPaths
  (quote (agrees (Pi f (Pi n Nat Nat) (Pi n Nat Nat))
      (fn f (Pi x Nat Nat) f) (fn f (Pi x Nat Nat) (fn n Nat (App f n))))) 150000)
!(theory:check ExplicitPaths
  (quote (checks (fn p (Id (Sort 0) Nat Nat) p)
          (Pi p (Id (Sort 0) Nat Nat) (Id (Sort 1) Nat Nat)))) 150000)
!(theory:check Dependent
  (quote (checks (fn p (Id (Sort 0) Nat Nat) p)
          (Pi p (Id (Sort 0) Nat Nat) (Id (Sort 1) Nat Nat)))) 150000)
""", "(Checked ExplicitPaths)", "(NotDerived ExplicitPaths)",
          "(Checked ScopedEquations)", "(Checked CubicalPaths)",
          "(NotDerived ExplicitPaths)", "(Checked Dependent)")
    # The route really uses both eta principles. A good derivation
    # must be refused at a different conclusion, even in this signature.
    line, = run(binary, PRELUDE + """
!(import! &self theory)
!(import! &self article)
!(let* (($T &type) ($f &left) ($g &right) ($bad &change)
        ($q (quote (agrees $T $f $g))) ($other (quote (agrees $T $f $bad)))
        ((Readings $what (Evidence $service $goal $proof $steps) $issuer)
            (judgment:compare &m $q 150000))
        ((Readings $target $check (Judged $id $ask $native))
            (judgment:replay &m $other $proof 150000)))
   (Articles $check (car-atom $native)
      (article:usage Dependent $q $proof 150000) (theory:replay Dependent $q $proof 0)))
""")
    tag, changed, local, rules, stopped = parse_row(line)
    check((tag, changed, local) == (S("Articles"), (S("Rejected"), S("article")), S("Rejected")), line)
    check(rules[0] == S("Rules") and {S("AtFunction"), S("AtPair"), S("LiftIdentity")} <= set(rules[1]), line)
    exact(binary, PRELUDE + """
!(import! &self theory)
!(let* (($T &type) ($f &left) ($g &right) ($q (quote (agrees $T $f $g))))
   (map-atom (quote (Dependent ExplicitPaths ScopedEquations CubicalPaths)) $profile
      (theory:check $profile $q 150000)))
""", "((Checked Dependent) (Checked ExplicitPaths) (Checked ScopedEquations) (Checked CubicalPaths))")
    check(stopped == (S("Pending"), S("budget")), line)

def ty(tree):
    if tree == "N":
        return "Nat"
    if tree[0] == "F":
        return f"(Pi i Nat {ty(tree[1])})"
    return f"(Sigma p {ty(tree[1])} {ty(tree[2])})"


def expand(tree, x, bad, depth=0):
    """Expand a value exactly, or increment a single Nat output.
    Every changed case is separated by the all-zero inhabitant:
    constant zero at a function and the two zero inhabitants at a pair.
    """
    if tree == "N":
        return f"(succ {x})" if bad == "" else x
    if tree[0] == "F":
        arg = f"n{depth}"
        body = expand(tree[1], f"(App {x} {arg})", bad, depth + 1)
        return f"(fn {arg} Nat {body})"
    a, b = [expand(tree[i], f"({op} {x})",
                   bad[1:] if bad and bad.startswith(side) else None, depth)
            for i, op, side in [(1, "Fst", "L"), (2, "Snd", "R")]]
    return f"(Pair {a} {b})"


def outputs(t, prefix=""):
    if t == "N":
        return [prefix]
    if t[0] == "F":
        return outputs(t[1], prefix)
    return outputs(t[1], prefix + "L") + outputs(t[2], prefix + "R")

def matrix():
    n = "N"
    f, p = ("F", n), ("P", n, n)
    for tree in (f, p, ("F", p), ("P", f, n), ("F", ("F", n)),
                 ("P", p, f), ("F", ("P", f, p)), ("P", ("F", p), ("P", n, f))):
        target = ty(tree)
        first = f"(fn v {target} v)"
        for bad in [None, *outputs(tree)]:
            last = f"(fn v {target} {expand(tree, 'v', bad)})"
            for left, right in ((first, last), (last, first)):
                claim = f"(agrees (Pi v {target} {target}) {left} {right})"
                yield claim, ACCEPT if bad is None else REFUSE


def families():
    fn = "(Pi n Nat Nat)"
    family = f"(Pi g {fn} (Pi h (Id {fn} g g) (Sort 0)))"
    outer = f"(Pi f {fn} (Pi P {family} (Sort 0)))"

    def body(operand, proof):
        return f"(fn f {fn} (fn P {family} (App (App P {operand}) {proof})))"

    direct = body("f", "(Refl f)")
    eta = "(fn x Nat (App f x))"
    changed = "(fn x Nat (App f (succ x)))"
    for other, want in ((body(eta, f"(Refl {eta})"), ACCEPT),
                        (body(changed, f"(Refl {changed})"), REFUSE),
                        (body(eta, "(Refl zero)"), REFUSE)):
        yield f"(agrees {outer} {direct} {other})", want

    # An expected identity can be checked by comparing its endpoints.
    for end, want in ((eta, PROVED), (changed, REFUSE), ("(fn x Bool (App f x))", REFUSE)):
        yield f"(checks (fn f {fn} (Refl f)) (Pi f {fn} (Id {fn} f {end})))", want

    # A variable family, a dependent result, and a type underneath a product.
    fam = f"(Pi i {fn} (Sort 0))"
    for alt, check_result, compare_result in ((eta, PROVED, ACCEPT), (changed, REFUSE, REFUSE)):
        term = f"(fn f {fn} (fn P {fam} (fn v (App P f) v)))"
        sig = f"(Pi f {fn} (Pi P {fam} (Pi v (App P f) (App P {alt}))))"
        yield f"(checks {term} {sig})", check_result
        for op in ("Pi", "Sigma"):
            ty1 = f"({op} k Nat (App P f))"
            ty2 = f"({op} k Nat (App P {alt}))"
            yield (f"(agrees (Pi f {fn} (Pi P {fam} (Sort 0))) "
                   f"(fn f {fn} (fn P {fam} {ty1})) (fn f {fn} (fn P {fam} {ty2})))", compare_result)

    # Check before erasure; proof relevance, levels and Code are not eta shortcuts.
    proof = "(Id Nat zero zero)"
    yield f"(agrees (Pi p {proof} {proof}) (fn p {proof} p) (fn p {proof} (Refl zero)))", REFUSE
    yield "(agrees (Pi x (Sort 0) Nat) (fn x (Sort 1) zero) (fn x (Sort 0) zero))", REFUSE
    yield "(agrees (Sort 2) (Sort 0) (Sort 1))", REFUSE
    yield "(agrees (Sort 0) (Sort 0) (Sort 0))", REFUSE
    yield "(agrees (Code Nat) (quote zero) (quote (App (fn x Nat x) zero)))", REFUSE
    yield "(agrees Nat (App (fn x Nat zero) True) zero)", REFUSE
    yield "(agrees zero zero zero)", REFUSE


def cases(binary, items):
    for start in range(0, len(items), 6):
        group = items[start:start + 6]
        lines = run(binary, PRELUDE + "\n".join(f"!(read-both (quote {q}))" for q, _ in group))
        check(len(lines) == len(group), (len(lines), group))
        for (claim, want), got in zip(group, lines, strict=True):
            check(got == f"[{want}]", (claim, want, got))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    target = parser.parse_args().binary.resolve(strict=True)
    controls(target)
    rows = list(matrix()) + list(families())
    cases(target, rows)
    print(f"PASS: {len(rows)} typed comparisons, article dependencies, replay and budget controls")
