"""Replay a small closed fragment of Relay line evidence in safe Cubical Agda.

Only lexical variables, natural induction, Pi, Sigma, identity and J are
translated here. Other constructors are outside the comparison. The
generated module uses the actual terms, not an asserted verdict.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from check_views import parse
from conformance import Relay


SOURCE = Path(__file__).with_name("cubical") / "ReadingPaths.agda"
PRELUDE = """{-# OPTIONS --safe --cubical --without-K #-}
module Submitted where
open import ReadingPaths
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡ᵖ_)
open import Agda.Primitive.Cubical using (i0; i1)
"""


def term(t, n=0):
    def at(x):
        return term(x, n)

    match t:
        case "Nat" | "zero":
            return t
        case ("idx", int(k)) if 0 <= k < n:
            return f"v{n - 1 - k}"
        case ("Lam", body):
            return f"(λ v{n} → {term(body, n+1)})"
        case ("Lam", ty, body):
            return f"(λ (v{n} : {at(ty)}) → {term(body, n+1)})"
        case ("Pi", a, b):
            return f"((v{n} : {at(a)}) → {term(b, n+1)})"
        case ("Sigma", a, b):
            return f"(Σ {at(a)} (λ v{n} → {term(b, n+1)}))"
        case ("Pair", x, y):
            return f"({at(x)} , {at(y)})"
        case ("Ann", a, x):
            return f"(annotate {at(a)} {at(x)})"
        case ("succ", x):
            return f"(suc {at(x)})"
        case ("App", f, x):
            return f"({at(f)} {at(x)})"
        case ("Refl", x):
            return f"(reflexivity {at(x)})"
        case ("Id", a, x, y):
            return f"(_≡_ {{A = {at(a)}}} {at(x)} {at(y)})"
        case ("J", a, x, m, d, y, h):
            return f"(J {at(a)} {at(x)} {at(m)} {at(d)} {at(y)} {at(h)})"
        case ("IndG", "Nat", ("Params",), motive,
              ("Cases", ("Case", "zero", z), ("Case", "succ", step)), ("Indices",), x):
            return f"(indN {at(motive)} {at(z)} {at(step)} {at(x)})"
        case _:
            raise ValueError(f"outside the term fragment: {str(t)[:80]}")


def line(t):
    match t:
        case ("FromId", a, x, y, h):
            return f"(fromId {term(a)} {term(x)} {term(y)} {term(h)})"
        case ("Pointwise", a, b, f, g, h):
            return f"(pointwise {term(a)} {term(b)} {term(f)} {term(g)} {term(h)})"
        case ("AtArgument", p, x):
            return f"(atArgument {line(p)} {term(x)})"
        case ("Backwards", p):
            return f"(backwards {line(p)})"
        case _:
            raise ValueError(f"outside the line fragment: {str(t)[:80]}")


def declaration(claim, name):
    match claim:
        case ("connects", p, a, x, y):
            ty = f"(_≡ᵖ_ {{A = {term(a)}}} {term(x)} {term(y)})"
            value = line(p)
        case ("endpoint", p, ("IZero" | "IOne") as face, x):
            point = "i0" if face == "IZero" else "i1"
            ty = f"({line(p)} {point}) ≡ {term(x)}"
            value = "refl"
        case _:
            raise ValueError("outside the two path judgments")
    return f"\n{name} : {ty}\n{name} = {value}\n"


def review(agda, claims):
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        shutil.copyfile(SOURCE, root / SOURCE.name)
        target = root / "Submitted.agda"
        declarations = [declaration(q, f"witness{k}") for k, q in enumerate(claims)]
        target.write_text(PRELUDE + "".join(declarations), encoding="utf-8")
        return subprocess.run([agda, "--no-libraries", "--safe", "--cubical",
                               "--ignore-interfaces", "-i", ".", target.name],
                              cwd=root, text=True, capture_output=True, timeout=120)


def read_claims(r):
    cases = Path(__file__).with_name("theory_cases.metta").read_text()
    source = cases + """
!(import! &self relay_watch_price)
(= (checked-line $q)
   (Pair (scope:generalize $q) (theory:check CubicalPaths $q 6000000)))
!(map-atom (watch:faces (watch:invoice)) $x (checked-line $x))
!(map-atom ((watch:receipts (watch:invoice))) $x (checked-line $x))
!(map-atom (cases CubicalPaths) $x (checked-line $x))
"""
    run = r.execute(source, "--quiet")
    if run.returncode or run.stderr:
        raise AssertionError((run.returncode, run.stderr))
    claims = []
    for row, count in zip(run.stdout.splitlines(), (5, 1, 6), strict=True):
        if not (row.startswith("[") and row.endswith("]")):
            raise AssertionError(row[:80])
        batch = parse(row[1:-1])
        if len(batch) != count:
            raise AssertionError("incomplete comparison")
        for record in batch:
            match record:
                case ("Pair", ("Contextual", 0, q), ("Checked", "CubicalPaths")):
                    claims.append(q)
                case _:
                    raise AssertionError(str(record)[:150])
    return claims


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--agda", default="agda")
    args = parser.parse_args()
    agda = shutil.which(args.agda)
    if not agda:
        parser.error("supply the Cubical Agda executable with --agda")
    claims = read_claims(Relay(args.binary))
    good = review(Path(agda).resolve(), claims)
    if good.returncode:
        raise AssertionError(good.stdout + good.stderr)
    _, p, a, x, y = claims[0]
    _, receipts, family, original, _ = claims[5]
    for bad in (("connects", p, a, x, x), ("endpoint", p, "IZero", y),
                ("connects", ("Backwards", p), a, x, y),
                ("connects", receipts, family, original, original)):
        result = review(Path(agda).resolve(), [bad])
        if not result.returncode or "[UnequalTerms]" not in result.stdout + result.stderr:
            raise AssertionError(("expected unequal endpoints", result.stdout, result.stderr))
    for bad in (("idx", 0), ("idx", -1), ("Unknown", "zero")):
        try:
            term(bad)
        except ValueError:
            continue
        raise AssertionError(("untranslatable", bad))
    print(f"PASS: {len(claims)} Cubical Agda checks; four wrong endpoints and three malformed terms refused")


if __name__ == "__main__":
    main()
