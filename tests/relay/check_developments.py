#!/usr/bin/env python3
"""Developments: the statement is the one that was written, and nothing false is accepted.

The checker judges full terms. That the short form was read correctly is a separate
question, so the statements are compared with types written out by hand, and random
equations are compared by their polynomial coefficients.
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import subprocess

EXAMPLE = Path(__file__).resolve().parents[2] / "examples/relay/developments.metta"
EXPECTED = [
    "[((plus Accepted) (plus-zero Accepted) (plus-succ Accepted) (plus-comm Accepted) "
    "(plus-assoc Accepted) (times Accepted) (times-over-plus Accepted))]",
    "[(Normal Nat (succ (succ (succ (succ (succ (succ zero)))))))]",
    "[((append Accepted) (append-nil Accepted) (append-assoc Accepted) (turn Accepted) "
    "(turn-append Accepted) (turn-turn Accepted))]",
    "[(cons apple (cons pear (cons fig nil)))]",
    "[(cons 3 (cons 2 (cons 1 nil)))]",
    "[(Page ((Join nil (cons 1 (cons 2 nil))) (Join (cons 1 nil) (cons 2 nil)) "
    "(Join (cons 1 (cons 2 nil)) nil)) complete)]",
    "[((then Accepted) (supplied Accepted) (by-name Accepted) (by-need Accepted) "
    "(name-on-value Accepted) (need-on-value Accepted))]",
    "[((double Accepted) (nothing-changes (Left ((one (to-show (sum (one y.1) (one y.1)) (one y.1)))))))]",
]

NAT, LISTS = "Nat", "(List A)"
FAMILY = "(Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi X (Sort 0) (Pi A (Sort 0) (Pi x X (Pi c (Client X A) {}))))))"
STATEMENTS = [
    ("plus-comm", "(Pi m Nat (Pi n Nat (Id Nat (Ref plus m n) (Ref plus {}))))", "n m", "m n"),
    ("times-over-plus", "(Pi k Nat (Pi m Nat (Pi n Nat (Id Nat (Ref times (Ref plus k m) n) "
     "(Ref plus (Ref times k n) (Ref times {}))))))", "m n", "k n"),
    ("append-assoc", "(Pi A (Sort 0) (Pi a (List A) (Pi b (List A) (Pi c (List A) (Id (List A) "
     "(Ref append A (Ref append A a b) c) (Ref append A a (Ref append A {})))))))", "b c", "c b"),
    ("turn-turn", "(Pi A (Sort 0) (Pi a (List A) (Id (List A) (Ref turn A (Ref turn A a)) {})))",
     "a", "(Ref turn A a)"),
    ("name-on-value", FAMILY.format("(Id (Asking Q R A) (Ref by-name Q R X A {} c) (Ref supplied Q R X A x c))"),
     "(return Q R X x)", "(stop Q R X)"),
    ("need-on-value", FAMILY.format("(Id (Asking Q R A) (Ref by-need Q R X A {} c) (Ref supplied Q R X A x c))"),
     "(return Q R X x)", "(stop Q R X)"),
]

ARITHMETIC = """(known Nat zero (succ Nat))
  (: plus (-> Nat Nat Nat)) (= (plus zero $n) $n) (= (plus (succ $m) $n) (succ (plus $m $n)))
  (theorem plus-zero (: m Nat) (== (plus m zero) m) (induction m))
  (theorem plus-succ (: m Nat) (: n Nat) (== (plus m (succ n)) (succ (plus m n))) (induction m))
  (theorem plus-assoc (: k Nat) (: m Nat) (: n Nat) (== (plus (plus k m) n) (plus k (plus m n))) (induction k))
  (: times (-> Nat Nat Nat)) (= (times zero $n) zero) (= (times (succ $m) $n) (plus $n (times $m $n)))"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--equations", type=int, default=80)
    parser.add_argument("--search-fuel", type=int, default=1_000_000)
    parser.add_argument("--resume-fuel", type=int, default=0, help="another visit to every paused search")
    parser.add_argument("--show-open", action="store_true", help="print identities without a checked proof")
    options = parser.parse_args()
    if min(options.search_fuel, options.resume_fuel) < 0:
        parser.error("search fuel must be nonnegative")
    binary = options.binary.resolve(strict=True)

    def ask(source, *flags):
        run = subprocess.run([binary, "--quiet", "--lang", "relay", *flags, "/dev/stdin"], input=source,
                             text=True, capture_output=True, timeout=60)
        if run.returncode or run.stderr:
            raise AssertionError((run.returncode, run.stderr[:300], source[:300]))
        return run.stdout.splitlines()

    text = EXAMPLE.read_text()
    if (got := ask(text)) != EXPECTED:
        raise AssertionError(got)

    def numeral(n):
        return "zero" if n == 0 else f"(succ {numeral(n - 1)})"

    # Keep one executable clause and the original arrow type. The
    # saved reference and the current body must diverge after an edit.
    def pending(name, reason):
        return f"[(({name} (Residual {reason})))]"

    expected = [
        f"[{numeral(3)}]", "[((forward Accepted))]", "[1]", "[Definition, ->]",
        f"[{numeral(3)}]", "[Checked]", "[Rejected]", "[2]", "[Rejected]",
        "[Checked]", "[Checked]", "[Residual]", "[Checked]", "[Residual]",
        *(pending(name, "equation-pattern") for name in ("ambiguous", "escape", "diagonal")),
        pending("nested", "equation-coverage"), pending("action", "open-equation"),
        pending("literal", "unknown"), "[0]", "[1]", pending("floating", "unknown"),
        *(f"[(({name} NoDefinition))]" for name in ("no-type", "many", "opaque")), "[0]",
        "[Rejected]", "[0]", "[(Typed Nat)]", "[((wrong Accepted))]", "[7]", "[1]",
    ]
    existing = Path(__file__).with_name("existing_equations.metta")
    if (got := ask(existing.read_text())) != expected:
        raise AssertionError((existing.name, expected, got))

    # The marker for an existing declaration is data, even when the
    # caller has given that spelling a meaning.
    if (got := ask("(= (predeclared $x) mistaken)\n" + existing.read_text())) != expected:
        raise AssertionError(("predeclared collision", expected, got))

    # Neither a partial nor an oversaturated call justifies unfolding
    # a definition at a different signature.
    arities = """
(: plusOne (-> Nat Nat))
(= (plusOne $a) (succ $a))
!(type:check (fn a Nat (Refl (succ a))) (Pi a Nat (Id Nat (plusOne a) (succ a))))
!(type:check (fn a Nat (Refl (succ a))) (Pi a Nat (Id Nat (plusOne a a) (succ a))))
(: two (-> Nat Nat Nat))
(= (two $a $b) $a)
!(type:check (fn a Nat (Refl a)) (Pi a Nat (Id Nat (two a) a)))
!(type:check (fn a Nat (Refl a)) (Pi a Nat (Id Nat (two a a) a)))
"""
    expected_arities = [
        "[(Checked (Pi Nat (Id Nat (succ (idx 0)) (succ (idx 0)))))]",
        "[(Residual equation-signature (type:check (Lam Nat (Refl (succ (idx 0)))) "
        "(Pi Nat (Id Nat (plusOne (idx 0) (idx 0)) (succ (idx 0))))))]",
        "[(Residual equation-signature (type:check (Lam Nat (Refl (idx 0))) "
        "(Pi Nat (Id Nat (two (idx 0)) (idx 0)))))]",
        "[(Checked (Pi Nat (Id Nat (idx 0) (idx 0))))]",
    ]
    if (got := ask(arities)) != expected_arities:
        raise AssertionError(("declared arity", expected_arities, got))

    # One call may change its trailing accumulator, or have several
    # children. A repeated clause is observable even at the same value.
    recursive = Path(__file__).with_name("recursive_equations.metta")
    expected = [
        f"[{numeral(5)}]", f"[{numeral(6)}]",
        "[((advance Accepted) (total Accepted) (copy Accepted))]", "[2]", "[1]",
        f"[(Normal Nat {numeral(5)})]", f"[(Normal Nat {numeral(6)})]", f"[{numeral(6)}]",
        "[(Page () paused)]", "[(Reading Checked Checked)]", "[(Reading Checked Rejected)]",
        "[(Page () complete)]", f"[(Normal Nat {numeral(3)})]", "[2]", "[zero, zero]", "[zero]",
        pending("copies", "equation-overlap"), pending("no-step", "equation-coverage"),
        pending("no-base", "equation-coverage"), pending("constant-step", "recursive-equation"),
        "[((hidden (Rejected type-mismatch)))]", pending("writing", "open-equation"),
        pending("missing", "recursive-equation"), pending("pinned", "recursive-equation"),
        "[0]", "[3]", "[zero, zero]", "[((copies Accepted))]", "[zero]",
        pending("Mark", "family-description"), pending("UnknownFamily", "family-description"),
        "[(Typed Nat)]", "[((count-up Accepted) (twice Accepted) (raise-to Accepted))]",
        "[5]", "[42]", "[8]", *(["[(Found Checked)]"] * 3), *(["[(Page () complete)]"] * 2),
        "[8]", "[((last-of Accepted) (last-value Accepted) (next-value Accepted))]",
        f"[(Normal Nat {numeral(8)})]", "[Checked]", "[Rejected]", "[((rightmost Accepted))]",
        f"[(Normal Nat {numeral(2)})]",
    ]
    if (got := ask(recursive.read_text())) != expected:
        raise AssertionError((recursive.name, expected, got))

    # Exercise the same proof at several cuts, with a second observer
    # comparing against fixed mathematical definitions after live edits.
    rotation = (EXAMPLE.parent / "observations/rotation.metta").read_text()
    indented = (EXAMPLE.parent / "observations/rotation.indent.metta").read_text()
    if ask(rotation, "--print-syntax", "atoms") != ask(indented, "--syntax", "indent", "--print-syntax", "atoms"):
        raise AssertionError("different rotation clauses or proof requests")
    if ask(rotation) != ask(indented, "--syntax", "indent"):
        raise AssertionError("different rotation results")
    plain = rotation.split("!(import!", 1)[0]
    controls = Path(__file__).with_name("rotation_observers.metta").read_text()
    for size in (0, 1, 3, 5):
        chain = "Nil"
        for i in range(size):
            chain = f"(Cons {i % 2} {chain})"
        cuts = range(size, -1, -1)
        same = "[" + ", ".join(f"(At {i} {size})" for i in cuts) + "]"
        twice = "[" + ", ".join(f"(At {i} {2*i})" for i in cuts) + "]"
        if ask(plain + f"!(measure-cuts {chain})") != [same]:
            raise AssertionError(("ordinary program before any development", size))
        program = rotation.replace("(Cons zero (Cons zero (Cons zero Nil)))", chain)
        got = ask(program + f"\n!(bind! &input {chain})\n" + controls)
        if got[-9:] != [twice, "[(Reading Checked Rejected)]", "[(Reading Checked Checked)]",
                        "[(Reading Checked Checked)]", "[Rejected]", "[(Reading Checked Residual)]",
                        "[0]", same, f"[{size+1}]"] or same not in got[:-9]:
            raise AssertionError(("live length theorem", size, got))

    # Check every row before admitting the name. A refused declaration
    # must leave the previous definition available and the unused names free.
    cases = """!(import! &self develop (by-cases))
!(import! &self lists (List nil cons))
!(by-cases &self (quote (measure
   ((A (Sort 0)) (xs (List A))) xs Nat
   ((nil () zero) (cons (x tail ih) (succ ih))))))
!(type:normal (Ref measure Bool (cons True (cons False nil))))
!(by-cases &self (quote (measure
   ((A (Sort 0)) (xs (List A))) xs Nat
   ((nil () zero) (cons (x tail ih) ih)))))
!(type:normal (Ref measure Bool (cons True (cons False nil))))
!(car-atom (by-cases &self (quote (broken
   ((A (Sort 0)) (xs (List A))) xs Nat
   ((nil () zero) (cons (x tail ih) False))))))
!(car-atom (type:infer (Ref broken)))
!(car-atom (by-cases &self (quote (partial
   ((A (Sort 0)) (xs (List A))) xs Nat
   ((nil () zero))))))
!(car-atom (type:infer (Ref partial)))
!(type:normal (Ref measure Bool nil))"""
    if (got := ask(cases)) != [
            "[(Normal Nat (succ (succ zero)))]", "[(Rejected already-declared)]",
            "[(Normal Nat (succ (succ zero)))]", "[Rejected]", "[Residual]",
            "[Rejected]", "[Residual]", "[(Normal Nat zero)]"]:
        raise AssertionError(got)

    def paired(name, expected):
        source = EXAMPLE.parent / "observations" / name
        plain = source.with_suffix(".metta").read_text()
        indent = source.with_suffix(".indent.metta").read_text()
        if ask(plain, "--print-syntax", "atoms") != ask(
                indent, "--syntax", "indent", "--print-syntax", "atoms"):
            raise AssertionError(f"{name} presentations differ in binding or structure")
        for program, syntax in ((plain, "sexpr"), (indent, "indent")):
            if (got := ask(program, "--syntax", syntax)) != expected:
                raise AssertionError((name, syntax, got))
        return plain

    terms = ["[(Normal (Id Nat zero zero) (Refl zero))]", "[Checked]", "[Rejected]", "[Residual]",
             "[(Normal Nat (succ (succ (succ zero))))]", "[(Normal Nat (succ (succ (succ (succ zero)))))]"]
    endpoints = [
        "[(Typed (Pi Nat (Pi Nat (Pi Nat (Pi (Id Nat (idx 2) (idx 1)) (Pi (Id Nat (idx 2) (idx 1)) "
        "(Id Nat (succ (idx 4)) (succ (idx 2)))))))))]",
        "[(Normal (Id Nat (succ zero) (succ zero)) (Refl (succ zero)))]",
        "[(Normal (Id Bool True True) (Refl True))]", "[Residual]", "[Rejected]",
        "[(Normal (Sigma Nat (Id Nat (idx 0) (idx 0))) (Pair (succ zero) (Refl (succ zero))))]",
        "[Rejected]", "[Residual]"]
    short = paired("expected_arguments", endpoints)
    # A recovered component may mention a surrounding binder. The domain
    # is still the caller's, and a bare Pair has no index to project from.
    scoped = """
!(let* (($T (quote (Pi x Nat (Sigma n Nat (Id Nat n n)))))
        ($a (type:elaborate (Ann $T (fn x (Pair (Refl x))))))
        ($b (type:elaborate (Ann $T (fn x (Pair x (Refl x)))))))
   (Scoped (car-atom $a) (== $a $b)))
!(car-atom (type:check (Pair (Refl zero)) (Sigma n Bool (Id Bool n n))))
!(car-atom (type:infer (Pair zero)))
"""
    if (got := ask(scoped)) != ["[(Scoped Elaborated True)]", "[Rejected]", "[Residual]"]:
        raise AssertionError(got)
    # A proof of True = False cannot be installed by proposing an output
    # type. A failed trial must also leave the declaration name available.
    trial = short[:short.index("!(type:normal (Ref forget")].replace(
        "(Id Bool True True)", "(Id Bool True False)")
    repeated = trial + "!(car-atom (type:infer (Ref forget)))\n" + short[short.index("!(by-term &self (quote (forget"):]
    got = ask(repeated)
    if (got[:2] != endpoints[:2] or len(got) != len(endpoints) + 2 or not got[2].startswith("[(Residual ") or
            got[3:] != ["[Residual]", *endpoints[2:]]):
        raise AssertionError(got)

    grouped = paired("proof_inputs", terms)
    if (got := ask(grouped.replace("(x y : A)", "(x A) (y A)").replace(
            "(a b : Nat)", "(a Nat) (b Nat)"))) != terms:
        raise AssertionError(got)
    extra = """
!(by-term &self (quote (circle () Nat zero)))
!(by-term &self (quote (duplicate ((a a : Nat)) Nat a)))
!(by-term &self (quote (malformed ((a b Nat)) Nat a)))
!(by-term &self (quote (capture ((Nat x : Nat)) Nat x)))
!(car-atom (type:infer (Ref capture)))
!(by-term &self (quote (local-only ((z f : (Pi z Nat (Id Nat z z)))) Nat zero)))
!(car-atom (type:infer (Ref local-only)))
!(by-term &self (quote (pick ((a0 b : Nat)) Nat (App (fn u a0) b))))
!(type:normal (Ref pick zero (succ zero)))
!(by-term &self (quote (value () Nat zero)))
!(type:normal (Ref value))"""
    if (got := ask(grouped + extra)) != terms + [
            "[(Rejected already-declared)]", "[(Rejected ambiguous-inputs)]",
            "[(Rejected malformed-inputs)]", "[(Rejected malformed-inputs)]",
            "[Residual]", "[Typed]", "[(Normal Nat zero)]", "[(Normal Nat zero)]"]:
        raise AssertionError(got)

    # Each reading must expose precisely the same recursive fields,
    # including the positions of binders in every constructor type.
    imports = """!(import! &self develop (by-family))
!(import! &self lists (List cons nil))
"""
    spec = """(Inductive 1 (Pi A (Sort 0) (Pi x A (Pi xs (List A) (Sort 0))))
    (Constructors
      (front (Pi A (Sort 0) (Pi x A (Pi xs (List A) (Hit A x (cons A x xs))))))
      (later (Pi A (Sort 0) (Pi x A (Pi y A (Pi xs (List A)
               (Pi p (Hit A x xs) (Hit A x (cons A y xs))))))))))"""
    short = """!(by-family &self (quote (Hit ((A (Sort 0))) ((x A) (xs (List A))) (Sort 0)
    ((front ((x A) (xs (List A))) (x (cons x xs)))
     (later ((x y : A) (xs (List A)) (p (Hit x xs))) (x (cons y xs)))))))
"""
    inspect = """!(type:induction Hit)
!(type:elaborate (Hit zero (cons zero nil)))
!(car-atom (type:check (later zero (succ zero) (cons zero nil) (front zero nil))
                       (Hit Nat zero (cons (succ zero) (cons zero nil)))))
!(car-atom (type:check (later zero (succ zero) nil (front zero nil))
                       (Hit Nat zero (cons (succ zero) (cons zero nil)))))
!(car-atom (type:infer (Hit zero (cons True nil))))
!(car-atom (type:infer (Hit zero)))"""
    explicit = ask(imports + f"(: Hit {spec})\n" + inspect)
    if (len(explicit) != 6 or "(Fields Data Data Data Child)" not in explicit[0] or
            explicit[1] != "[(Elaborated (Sort 0) (Hit Nat zero (lists::cons Nat zero (lists::nil Nat))))]" or
            explicit[2:] != ["[Checked]", "[Rejected]", "[Rejected]", "[Rejected]"]):
        raise AssertionError(explicit)
    preview = f"""!(type:induction Hit {spec})
!(type:induction Hit)
!(car-atom (type:infer (front Nat zero (nil Nat))))
"""
    missing = "[(Residual unknown-family (type:induction Hit))]"
    if (got := ask(imports + preview + short + inspect)) != [explicit[0], missing, "[Residual]", *explicit]:
        raise AssertionError(got)
    for taken in ("Hit", "later"):
        clash = f"(: {taken} String)\n" + short + f"!(match &self (: {taken} $d) $d)\n!(type:induction Hit)"
        if (got := ask(imports + clash)) != ["[(Rejected already-declared)]", "[String]", missing]:
            raise AssertionError((taken, got))
    # A constructor may refer to the family, but even its older siblings
    # are unavailable. A failed trial must leave every name available.
    for inputs, reason in [
            ("() () (Sort 0) ((front ((f (Pi z Hit Nat))) ()))", "negative-occurrence"),
            ("((A (Sort 0))) () (Sort 0) ((front ((f (Hit Nat))) ()))", "nonuniform-recursion"),
            ("() () (Sort 0) ((front ((X (Sort 0))) ()))", "large-field"),
            ("() () (Sort 0) ((front () ()) (front () ()))", "duplicate-constructor"),
            ("() ((n Nat)) (Sort 0) ((front () ()))", "malformed-family"),
            ("((Nat x : Nat)) () (Sort 0) ((front () ()))", "malformed-family"),
            ("() ((x Nat)) (Sort 0) ((front () (True)))", "type-mismatch"),
            ("() ((x Nat)) (Sort 0) ((front () (zero)) (later () (front)))", "unknown"),
            ("() () (Sort 0) ((front () ()) (later))", "malformed-family")]:
        attempt = f"!(by-family &self (quote (Hit {inputs})))\n!(type:induction Hit)\n"
        got = ask(imports + attempt + short + "!(type:induction Hit)")
        tag = "Residual" if reason == "unknown" else "Rejected"
        prefix = f"[({tag} {reason}"
        if len(got) != 3 or not got[0].startswith((prefix + " ", prefix + ")]")) or got[1:] != [missing, explicit[0]]:
            raise AssertionError((reason, got))

    # The second box varies with the index. The earlier constant and the
    # variable shadowed by Pi must remain independent of it.
    expected = [
        "[(Normal (Box (succ zero)) (wrap zero (base (succ zero))))]",
        "[Checked]", "[Rejected]", "[(Normal Nat (succ zero))]", "[Rejected]", "[Residual]",
        "[(Normal Nat (succ (succ zero)))]",
    ]
    indexed = paired("indexed_cases", expected)
    if (got := ask(indexed.replace("a0", "outside"))) != expected:
        raise AssertionError(got)
    # Taking the inner y instead of the outer a0 changes the result.
    changed = indexed.replace("(fn y a0)", "(fn y y)")
    if (got := ask(changed)) != [*expected[:3], "[(Normal Nat zero)]", *expected[4:]]:
        raise AssertionError(got)

    # Nested case splits inside by-cases: preserve elaborated IndG structure,
    # binding hygiene, arbitrary (Each ... Child) depth, and reject bad splits.
    nested_defs = """!(import! &self develop (by-family by-cases))
!(by-family &self (quote (Box () ((n Nat)) (Sort 0)
   ((base ((x Nat)) (zero)) (wrap ((n Nat) (b (Box n))) ((succ n)))))))
!(by-family &self (quote (Tag () ((n Nat)) (Sort 0)
   ((t0 () (zero)) (tS ((k Nat) (t (Tag k))) ((succ k)))))))
!(by-family &self (quote (PairBox () ((n Nat)) (Sort 0)
   ((mk-norm ((n Nat) (t (Tag n)) (b (Box n))) (n))
    (mk-rev  ((n Nat) (b (Box n)) (t (Tag n))) (n))
    (mk-ho   ((n Nat) (f (Pi y Nat (Box n))) (t (Tag n))) (n))))))
!(by-family &self (quote (Layer () ((n Nat)) (Sort 0)
   ((l-base ((n Nat) (t (Tag n))) (n))
    (l-step ((n Nat) (t (Tag n)) (sub (Layer n))) (n))))))
!(by-family &self (quote (DepBranch () ((n Nat)) (Sort 0)
   ((db-leaf ((n Nat) (t (Tag n))) (n))
    (db-node ((n Nat) (t (Tag n)) (k (Pi u Nat (Pi v (Box u) (DepBranch n))))) (n))))))
!(by-family &self (quote (DeepBranch () ((n Nat)) (Sort 0)
   ((dp-leaf ((n Nat) (t (Tag n))) (n))
    (dp-node ((n Nat) (t (Tag n))
      (k (Pi u0 Nat (Pi u1 Nat (Pi u2 Nat (Pi u3 Nat (Pi u4 Nat
         (Pi u5 Nat (Pi u6 Nat (Pi u7 Nat (Pi u8 Nat (Pi u9 Nat (DeepBranch n))))))))))))) (n))))))
!(by-family &self (quote (Mid () ((n Nat)) (Sort 0)
   ((mid-mk ((n Nat) (t (Tag n)) (b (Box n))) (n))))))
!(by-family &self (quote (Outer () ((n Nat)) (Sort 0)
   ((out-mk ((n Nat) (m (Mid n))) (n))))))
!(by-family &self (quote (Swap () ((a b : Nat)) (Sort 0)
   ((sw ((x y : Nat) (t (Tag x)) (bx (Box x)) (by (Box y))) (y x))))))
!(by-family &self (quote (Void () ((n Nat)) (Sort 0) ())))
!(by-family &self (quote (VoidWrap () ((n Nat)) (Sort 0)
   ((vw-mk ((k Nat) (v (Void k))) (k))))))
!(by-family &self (quote (NonVarWrap () () (Sort 0)
   ((nv-mk ((k Nat) (b (Box (succ k)))) ())))))
!(by-family &self (quote (EqBox () ((n Nat) (m Nat)) (Sort 0)
   ((eq-mk ((k Nat)) (k k))))))
!(by-family &self (quote (EqWrap () () (Sort 0)
   ((ew-mk ((k Nat) (e (EqBox k k))) ())))))
!(by-family &self (quote (DepOrd () ((a Nat) (b Nat)) (Sort 0)
   ((do-mk ((a Nat) (b Nat)) (a b))))))
!(by-family &self (quote (BadDepWrap () () (Sort 0)
   ((bd-mk ((k Nat) (b (Box k)) (m (Pi u (Box k) Nat)) (d (DepOrd k (App m b)))) ())))))
"""
    nested_pos = nested_defs + """
!(by-cases &self (quote (pb-extract
   ((n Nat) (p (PairBox n))) p (Box n)
   ((mk-norm (k t b) (split t ((t0 (bb) bb) (tS (j tt ih bb) bb))))
    (mk-rev  (k b t) (split t ((t0 (bb) bb) (tS (j tt ih bb) bb))))
    (mk-ho   (k f t) (split t ((t0 (ff) (App ff zero)) (tS (j tt ih ff) (App ff j)))))))))
(: pb-extract-ref (Definition
  (Pi n Nat (Pi p (PairBox n) (Box n)))
  (fn n (fn p
    (IndG PairBox (Params) (fn n (fn p (Box n)))
      (Cases
        (Case mk-norm (fn k (fn t (fn b
          (App (IndG Tag (Params) (fn k (fn t (Pi b (Box k) (Box k))))
            (Cases (Case t0 (fn bb bb)) (Case tS (fn j (fn tt (fn ih (fn bb bb)))))) (Indices k) t) b)))))
        (Case mk-rev (fn k (fn b (fn t
          (App (IndG Tag (Params) (fn k (fn t (Pi b (Box k) (Box k))))
            (Cases (Case t0 (fn bb bb)) (Case tS (fn j (fn tt (fn ih (fn bb bb)))))) (Indices k) t) b)))))
        (Case mk-ho (fn k (fn f (fn t
          (App (IndG Tag (Params) (fn k (fn t (Pi f (Pi y Nat (Box k)) (Box k))))
            (Cases (Case t0 (fn ff (App ff zero))) (Case tS (fn j (fn tt (fn ih (fn ff (App ff j))))))) (Indices k) t) f))))))
      (Indices n) p)))))
!(match &self (: pb-extract (Definition $T1 $t1))
   (match &self (: pb-extract-ref (Definition $T0 $t0))
     (Exact (== (type:elaborate $T0) (type:elaborate $T1))
            (== (type:elaborate (Ann $T0 $t0)) (type:elaborate (Ann $T1 $t1)))
            (car-atom (type:equal $T0 (Ref pb-extract) (Ref pb-extract-ref))))))
!(type:normal (Ref pb-extract (succ zero) (mk-rev (succ zero) (wrap zero (base (succ zero))) (tS zero t0))))
!(by-cases &self (quote (layer-run
   ((n Nat) (l (Layer n)) (extra (Box n))) l (Box n)
   ((l-base (k t ex) (split t ((t0 (ex0) ex0) (tS (j tt ih ex1) ex1))))
    (l-step (k t sub ih ex) (split t ((t0 (sub0 ih0 ex0) (App ih0 ex0))
                                      (tS (j tt iht sub1 ih1 ex1) (App ih1 ex1)))))))))
!(type:normal (Ref layer-run (succ zero)
   (l-step (succ zero) (tS zero t0) (l-base (succ zero) (tS zero t0)))
   (wrap zero (base (succ zero)))))
!(by-cases &self (quote (dep-run
   ((n Nat) (br (DepBranch n)) (extra (Box n))) br (Box n)
   ((db-leaf (k t ex) (split t ((t0 (ex0) ex0) (tS (j tt ih ex1) ex1))))
    (db-node (k t f ih ex) (split t ((t0 (f0 ih0 ex0) (App (App (App ih0 zero) (base zero)) ex0))
                                     (tS (j tt iht f1 ih1 ex1) (App (App (App ih1 zero) (base zero)) ex1)))))))))
!(type:normal (Ref dep-run zero (db-node zero t0 (fn u (fn v (db-leaf zero t0)))) (base (succ zero))))
!(by-cases &self (quote (deep10-run
   ((n Nat) (br (DeepBranch n)) (extra (Box n))) br (Box n)
   ((dp-leaf (k t ex) (split t ((t0 (ex0) ex0) (tS (j tt ih ex1) ex1))))
    (dp-node (k t f ih ex)
      (split t
        ((t0 (f0 ih0 ex0)
           (App (App (App (App (App (App (App (App (App (App (App ih0 zero) zero) zero) zero) zero) zero) zero) zero) zero) zero) ex0))
         (tS (j tt iht f1 ih1 ex1)
           (App (App (App (App (App (App (App (App (App (App (App ih1 zero) zero) zero) zero) zero) zero) zero) zero) zero) zero) ex1)))))))))
!(type:normal (Ref deep10-run zero
   (dp-node zero t0 (fn u0 (fn u1 (fn u2 (fn u3 (fn u4 (fn u5 (fn u6 (fn u7 (fn u8 (fn u9 (dp-leaf zero t0))))))))))))
   (base (succ zero))))
!(by-cases &self (quote (three-level
   ((n Nat) (o (Outer n))) o (Box n)
   ((out-mk (k m) (split m ((mid-mk (k2 t b) (split t ((t0 (b0) b0) (tS (j tt ih b1) b1)))))))))))
!(type:normal (Ref three-level (succ zero)
   (out-mk (succ zero) (mid-mk (succ zero) (tS zero t0) (wrap zero (base zero))))))
!(by-cases &self (quote (swap-test
   ((a b : Nat) (s (Swap a b))) s (Box b)
   ((sw (a b t ba bb) (split t ((t0 (ba0) ba0) (tS (j tt ih ba1) ba1))))))))
!(type:normal (Ref swap-test (succ zero) zero
   (sw zero (succ zero) t0 (base (succ zero)) (wrap zero (base zero)))))
!(by-cases &self (quote (void-elim
   ((n Nat) (w (VoidWrap n))) w (Box n)
   ((vw-mk (k v) (split v ()))))))
!(car-atom (type:infer (Ref void-elim)))
!(by-cases &self (quote (eta-capture-free
   ((n Nat) (l (Layer n)) (m1 (Box n)) (m2 (Box n))) l (Sigma u (Box n) (Box n))
   ((l-base (k t m2)
      (split t ((t0 (a) (fn rest (Pair a rest))) (tS (j tt ih a) (fn rest (Pair a rest))))))
    (l-step (k t sub ih m2)
      (split t ((t0 (sub0 ih0 a) (fn rest (Pair a rest))) (tS (j tt iht sub1 ih1 a) (fn rest (Pair a rest))))))))))
!(type:normal (Ref eta-capture-free zero (l-base zero t0) (base zero) (base (succ zero))))
!(by-cases &self (quote (scope-hygiene
   ((a0 Nat) (unused Nat) (p (Pi k Nat (Id Nat k k))) (n Nat) (o (Outer n))) o Nat
   ((out-mk (k m) (split m ((mid-mk (unused t b)
      (split t ((t0 (b0) (App (fn y a0) zero)) (tS (j tt ih b1) (App (fn a0 a0) j))))))))))))
!(type:normal (Ref scope-hygiene (succ (succ zero)) zero (fn z (Refl z)) zero
   (out-mk zero (mid-mk zero t0 (base zero)))))
!(type:normal (Ref scope-hygiene (succ (succ zero)) zero (fn z (Refl z)) (succ zero)
   (out-mk (succ zero) (mid-mk (succ zero) (tS zero t0) (wrap zero (base zero))))))
"""
    nested_expected = [
        "[(Exact True True Equal)]",
        "[(Normal (Box (succ zero)) (wrap zero (base (succ zero))))]",
        "[(Normal (Box (succ zero)) (wrap zero (base (succ zero))))]",
        "[(Normal (Box zero) (base (succ zero)))]",
        "[(Normal (Box zero) (base (succ zero)))]",
        "[(Normal (Box (succ zero)) (wrap zero (base zero)))]",
        "[(Normal (Box zero) (base (succ zero)))]",
        "[Typed]",
        "[(Normal (Sigma (Box zero) (Box zero)) (Pair (base zero) (base (succ zero))))]",
        "[(Normal Nat (succ (succ zero)))]",
        "[(Normal Nat zero)]",
    ]
    if (got := ask(nested_pos)) != nested_expected:
        raise AssertionError(got)
    if (got := ask(nested_pos.replace("a0", "outside"))) != nested_expected:
        raise AssertionError(got)
    if (got := ask(nested_pos.replace("(App (fn a0 a0) j)", "(App (fn y a0) j)"))) != [
            *nested_expected[:-1], "[(Normal Nat (succ (succ zero)))]"]:
        raise AssertionError(got)

    # Bad, missing, shadowed and ill-indexed nested splits fail cleanly and leave &self vacant.
    nested_neg = nested_defs + """
!(by-cases &self (quote (kept ((n Nat) (o (Outer n))) o (Box n)
   ((out-mk (k m) (split m ((mid-mk (k2 t b) (split t ((t0 (b0) b0) (tS (j tt ih b1) b1)))))))))))
!(car-atom (by-cases &self (quote (bad-branch ((n Nat) (o (Outer n))) o (Box n)
   ((out-mk (k m) (split m ((mid-mk (k2 t b) (split t ((t0 (b0) zero) (tS (j tt ih b1) b1))))))))))))
!(car-atom (type:infer (Ref bad-branch)))
!(car-atom (by-cases &self (quote (missing-branch ((n Nat) (o (Outer n))) o (Box n)
   ((out-mk (k m) (split m ((mid-mk (k2 t b) (split t ((t0 (b0) b0))))))))))))
!(car-atom (type:infer (Ref missing-branch)))
!(by-cases &self (quote (missing-subj ((n Nat) (o (Outer n))) o (Box n)
   ((out-mk (k m) (split nope ((t0 () (base zero)))))))))
!(car-atom (type:infer (Ref missing-subj)))
!(by-cases &self (quote (non-family ((A (Sort 0)) (a A) (n Nat) (o (Outer n))) o A
   ((out-mk (k m) (split a ((foo () a))))))))
!(car-atom (type:infer (Ref non-family)))
!(by-cases &self (quote (nonvar-idx ((w NonVarWrap)) w Nat
   ((nv-mk (k b) (split b ((base (x) x) (wrap (j b2 ih) j))))))))
!(car-atom (type:infer (Ref nonvar-idx)))
!(by-cases &self (quote (repeat-idx ((w EqWrap)) w Nat
   ((ew-mk (k e) (split e ((eq-mk (j) j))))))))
!(car-atom (type:infer (Ref repeat-idx)))
!(by-cases &self (quote (shadow-live ((a0 Nat) (n Nat) (o (Outer n))) o (Id Nat a0 a0)
   ((out-mk (a0 m) (split m ((mid-mk (k t b) (Refl a0)))))))))
!(car-atom (type:infer (Ref shadow-live)))
!(by-cases &self (quote (dup-binders ((n Nat) (o (Outer n))) o (Box n)
   ((out-mk (k k) (split k ((t0 () (base zero)))))))))
!(car-atom (type:infer (Ref dup-binders)))
!(by-cases &self (quote (bad-arity ((n Nat) (o (Outer n))) o (Box n)
   ((out-mk (k) (split k ((t0 () (base zero)))))))))
!(car-atom (type:infer (Ref bad-arity)))
!(by-cases &self (quote (bad-split ((n Nat) (o (Outer n))) o (Box n)
   ((out-mk (k m) (split m))))))
!(car-atom (type:infer (Ref bad-split)))
!(by-cases &self (quote (bad-rows ((n Nat) (o (Outer n))) o (Box n)
   ((out-mk (k m) (split m not-a-list))))))
!(car-atom (type:infer (Ref bad-rows)))
!(by-cases &self (quote (bad-order ((w BadDepWrap)) w Nat
   ((bd-mk (k b m d) (split d ((do-mk (a c) a))))))))
!(car-atom (type:infer (Ref bad-order)))
!(by-cases &self (quote (kept ((n Nat) (o (Outer n))) o (Box n)
   ((out-mk (k m) (split m ((mid-mk (k2 t b) b))))))))
!(car-atom (type:infer (Ref kept)))
"""
    if (got := ask(nested_neg)) != [
            "[Rejected]", "[Residual]",
            "[Rejected]", "[Residual]",
            "[(Rejected missing-subject)]", "[Residual]",
            "[(Rejected expected-family)]", "[Residual]",
            "[(Rejected ambiguous-indices)]", "[Residual]",
            "[(Rejected ambiguous-indices)]", "[Residual]",
            "[(Rejected shadowed-name)]", "[Residual]",
            "[(Rejected ambiguous-binders)]", "[Residual]",
            "[(Rejected branch-arity)]", "[Residual]",
            "[(Rejected malformed-split)]", "[Residual]",
            "[(Rejected malformed-split)]", "[Residual]",
            "[(Rejected ambiguous-indices)]", "[Residual]",
            "[(Rejected already-declared)]", "[Typed]"]:
        raise AssertionError(got)

    # Preview leaves names free. An opaque proof can be used without
    # unfolding it, but publication still requires the symmetry rule.
    reverse = """
!(import! &self develop (by-symmetry))
(: base (Opaque (Pi n Nat (Id Nat (App (fn x Nat x) n) n)) (fn n (Refl n))))
(: other (Opaque (Id Nat zero (App (fn n Nat n) zero)) (Refl zero)))
(: constant (Definition Nat zero))
!(by-symmetry &self base)
!(by-symmetry &self other)
!(by-symmetry &self bwd constant)
!(by-symmetry &self bwd unknown)
!(car-atom (by-symmetry &self bwd base))
!(car-atom (type:infer (Ref bwd)))
!(import! &self identity (sym))
!(by-symmetry &self bwd base)
!(type:infer (Ref bwd))
!(by-symmetry &self bwd base)
!(by-symmetry &self (invalid) base)
!(by-symmetry &self done-back other)
!(type:infer (Ref done-back))
!(by-symmetry &self twice bwd)
!(match &self (: twice (Definition $T $t)) $T)
"""
    if (got := ask(reverse)) != [
            "[(Proposed (Pi Nat (Id Nat (idx 0) (App (Lam Nat (idx 0)) (idx 0)))) "
            "(Lam (Ref identity::sym (Ref base (idx 0)))))]",
            "[(Proposed (Id Nat (App (Lam Nat (idx 0)) zero) zero) (Ref identity::sym (Ref other)))]",
            "[(Rejected expected-identity)]", "[(Rejected expected-theorem)]", "[Residual]", "[Residual]",
            "[(Typed (Pi Nat (Id Nat (idx 0) (idx 0))))]", "[(Rejected already-declared)]",
            "[(Rejected malformed-inputs)]", "[(Typed (Id Nat zero zero))]",
            "[(Pi Nat (Id Nat (App (Lam Nat (idx 0)) (idx 0)) (idx 0)))]"]:
        raise AssertionError(got)

    # The start and end come from Trip, the middle from the two edges.
    # A bad second occurrence must fail. Omitting both edges is ambiguous.
    via = """
!(import! &self develop (by-family))
!(by-family &self (quote (Edge () ((a b : Nat)) (Sort 0)
     ((up ((n Nat)) (n (succ n)))))))
!(by-family &self (quote (Trip () ((a c : Nat)) (Sort 0)
     ((via ((a b c : Nat) (left (Edge a b)) (right (Edge b c))) (a c))))))
!(type:elaborate (Ann (Trip zero (succ (succ zero))) (via up up)))
!(car-atom (type:check (via up up) (Trip zero (succ zero))))
!(car-atom (type:check (via up (up zero)) (Trip zero (succ (succ zero)))))
!(car-atom (type:check (fn n (via up up)) (Pi n Nat (Trip n (succ (succ n))))))
!(car-atom (type:infer (via up up)))
!(car-atom (type:check (via (up zero) (up (succ zero))) (Trip zero (succ (succ zero)))))
!(car-atom (type:check via (Trip zero (succ (succ zero)))))
"""
    if (got := ask(via)) != [
            "[(Elaborated (Trip zero (succ (succ zero))) (Ann (Trip zero (succ (succ zero))) "
            "(via zero (succ zero) (succ (succ zero)) (up zero) (up (succ zero)))))]",
            "[Rejected]", "[Rejected]", "[Checked]", "[Residual]", "[Checked]", "[Rejected]"]:
        raise AssertionError(got)

    # owned_memory progress uses nested by-cases and elaborates identically to raw nested IndG.
    owned_src = (EXAMPLE.parent / "observations/owned_memory.metta").read_text()
    broken = owned_src[:owned_src.index("!(by-term &self (quote (no-reachable-stuck")]
    broken = broken.replace("(Pair step-free)", "(Pair step-write)")
    got = ask(broken + "!(car-atom (type:infer (Ref progress)))")
    if len(got) != 2 or not got[0].startswith("[(Residual unknown ") or got[1] != "[Residual]":
        raise AssertionError(("a mismatched step published progress", got))
    owned_ref = """
(: progress-raw (Definition
  (Pi Name (Sort 0) (Pi tick Name (Pi H (List (State Name)) (Pi c (Cfg Name H)
    (Ref Progress tick c)))))
  (fn Name (fn tick (fn H (fn c
    (IndG Cfg (Params Name)
      (fn B (fn cc (Ref Progress tick cc)))
      (Cases
        (Case cfg (fn B (fn A (fn pr (fn m
          (App (IndG Prog (Params Name)
            (fn X (fn Y (fn p0 (Pi mm (Ref Mem X)
              (Ref Progress tick (cfg X p0 mm))))))
            (Cases
              (Case done (fn X (fn mm (inl (Pair mm (Refl (cfg X done mm)))))))
              (Case new (fn X (fn Y (fn v (fn k (fn ih (fn mm
                (inr (Pair (cfg (cons (State Name) (owned Name tick) X) (App k tick) (Pair v mm)) step-new)))))))))
              (Case lend (fn X (fn Y (fn p (fn F (fn s (fn k (fn ih (fn mm
                (inr (Pair (cfg (App F (lent Name p tick)) (App k tick)
                          (Ref mem-restate (lent Name p tick) s mm)) step-lend)))))))))))
              (Case back (fn X (fn Y (fn p (fn l (fn F (fn s (fn k (fn ih (fn mm
                (inr (Pair (cfg (App F (owned Name p)) k
                          (Ref mem-restate (owned Name p) s mm)) step-back))))))))))))
              (Case write (fn X (fn Y (fn p (fn pos (fn v (fn k (fn ih (fn mm
                (inr (Pair (cfg X k (Ref mem-write pos v mm)) step-write)))))))))))
              (Case free (fn X (fn X2 (fn Y (fn p (fn d (fn k (fn ih (fn mm
                (inr (Pair (cfg X2 k (Ref mem-drop d mm)) step-free))))))))))))
            (Indices A B) pr) m)))))))
      (Indices H) c)))))))
!(match &self (: progress (Definition $T1 $t1))
   (match &self (: progress-raw (Definition $T0 $t0))
     (ProgressExact (== (type:elaborate $T0) (type:elaborate $T1))
                    (== (type:elaborate (Ann $T0 $t0)) (type:elaborate (Ann $T1 $t1)))
                    (car-atom (type:equal $T0 (Ref progress) (Ref progress-raw))))))
"""
    # Retain the intermediate and final states explicitly in the reference.
    owned_ref += """
!(by-cases &self (quote (expanded-reaches-done
  ((Name (Sort 0)) (tick Name) (G H : (List (State Name)))
   (prog (Prog Name G H)) (m (Ref Mem G)))
  prog (Star Name H tick (cfg Name H G prog m)
         (cfg Name H H (done Name H) (Ref exec tick prog m)))
  ((done (A m) star-refl)
   (new (A B v k ih m)
     (star-step
       (cfg (cons (State Name) (owned Name tick) A) (App k tick) (Pair v m))
       (cfg B done (Ref exec tick (new Name A B v k) m)) step-new
       (App (App ih tick) (Pair v m))))
   (lend (A B p F s k ih m)
     (star-step
       (cfg (App F (lent Name p tick)) (App k tick) (Ref mem-restate (lent Name p tick) s m))
       (cfg B done (Ref exec tick (lend Name A B p F s k) m)) step-lend
       (App (App ih tick) (Ref mem-restate (lent Name p tick) s m))))
   (back (A B p l F s k ih m)
     (star-step
       (cfg (App F (owned Name p)) k (Ref mem-restate (owned Name p) s m))
       (cfg B done (Ref exec tick (back Name A B p l F s k) m)) step-back
       (App ih (Ref mem-restate (owned Name p) s m))))
   (write (A B p pos v k ih m)
     (star-step
       (cfg A k (Ref mem-write pos v m))
       (cfg B done (Ref exec tick (write Name A B p pos v k) m)) step-write
       (App ih (Ref mem-write pos v m))))
   (free (A A2 B p d k ih m)
     (star-step
       (cfg A2 k (Ref mem-drop d m))
       (cfg B done (Ref exec tick (free Name A A2 B p d k) m)) step-free
       (App ih (Ref mem-drop d m))))))))
!(match &self (: reaches-done (Definition $T $t))
    (match &self (: expanded-reaches-done (Definition $U $u))
     (let* (($small (type:elaborate (Ann $T $t)))
            ($full (type:elaborate (Ann $U $u))))
       (Same reaches-done (car-atom $full) (== $small $full)
             (car-atom (type:equal $T (Ref reaches-done) (Ref expanded-reaches-done)))))))
"""
    # Reinsert the result type independently. Merely producing convertible
    # endpoint terms would change the proof that a recipient can inspect.
    for name, carriers in (("mswap-mappend", ["B A"]),
                           ("frameR-sound", ["B D"] * 4),
                           ("run-right-sound", ["D H2", "H2 D"]),
                           ("separate-commute", ["H1 H2"] * 2)):
        start = owned_src.index("(quote (" + name + "\n")
        section = owned_src[owned_src.rindex("!(by-", 0, start):].split("\n\n", 1)[0]
        explicit, *parts = section.replace("(quote (" + name, "(quote (expanded-" + name).split("(Ref cong (fn")
        for indices, rest in zip(carriers, parts, strict=True):
            explicit += f"(Ref cong (Ref Mem (Ref append {indices})) (fn{rest}"
        owned_ref += explicit + f"""
!(match &self (: {name} (Definition $T $t))
   (match &self (: expanded-{name} (Definition $U $u))
     (let* (($small (type:elaborate (Ann $T $t)))
            ($full (type:elaborate (Ann $U $u))))
       (Same {name} (car-atom $full) (== $small $full)
             (car-atom (type:equal $T (Ref {name}) (Ref expanded-{name})))))))
"""
    owned_got = ask(owned_src + owned_ref)
    if owned_got != [
        "[(FromGoal Unit (lists::nil (State Unit)) (Checked (Prog Unit (lists::nil (State Unit)) (lists::nil (State Unit)))) (Replay (Checked (Prog Unit (lists::nil (State Unit)) (lists::nil (State Unit))))))]",
        "[(DifferentMemories Variable Variable Residual)]",
        "[(Theorems (ExecClosed Checked) (ReachesEmpty Checked) (NoReachableStuck Checked) (FrameSound Checked) (SeparateCommute Checked))]",
        "[(Execution (ClosedRight (Normal vectors::End vectors::end)) (Order1 (Cells 3 5)) (Order2 (Cells 3 5)))]",
        "[(MistakesRefused (FreedTooEarly (Rejected type-mismatch)) (ChangedWhileLent (Rejected type-mismatch)) (Forgotten (Rejected type-mismatch)) (WrongLoan (Rejected type-mismatch)) (ShadowLeak (Rejected type-mismatch)))]",
        "[(ProgressExact True True Equal)]",
        "[(Same reaches-done Elaborated True Equal)]",
        "[(Same mswap-mappend Elaborated True Equal)]",
        "[(Same frameR-sound Elaborated True Equal)]",
        "[(Same run-right-sound Elaborated True Equal)]",
        "[(Same separate-commute Elaborated True Equal)]",
    ]:
        raise AssertionError(owned_got)

    # The theorem has the type written by hand, and not its neighbour.
    questions = "\n".join(f"!(type:check (Ref {name}) {shape.format(which)})"
                          for name, shape, right, wrong in STATEMENTS for which in (right, wrong))
    verdicts = ask(text + questions)[len(EXPECTED):]
    for (name, *_), right, wrong in zip(STATEMENTS, verdicts[::2], verdicts[1::2], strict=True):
        if not right.startswith("[(Checked") or not wrong.startswith("[(Rejected"):
            raise AssertionError((name, right[:200], wrong[:200]))

    # Both notations of types and binders give the same declarations.
    short = ("(given (A : Type)) (data (Box (T : Type)) (box T T) (deep (T -> Box T))) "
             "(swap : (A -> Box A) -> Box A -> Box A) (= (swap $f (box $a $b)) (box $b $a)) "
             "(= (swap $f (deep $g)) (deep $f)) (theorem same (f : A -> Box A) (x y : A) "
             "(== (swap f (box x y)) (box y x)))")
    plain = ("(given (: A Type)) (data (Box (: T Type)) (box T T) (deep (-> T (Box T)))) "
             "(: swap (-> (-> A (Box A)) (Box A) (Box A))) (= (swap $f (box $a $b)) (box $b $a)) "
             "(= (swap $f (deep $g)) (deep $f)) (theorem same (: f (-> A (Box A))) (: x A) (: y A) "
             "(== (swap f (box x y)) (box y x)))")
    readings = [ask(f"!(import! &self develop (develop))\n!(develop &self (quote ({items})))\n"
                    "!(match &self (: Box $d) $d) !(match &self (: swap $d) $d) !(match &self (: same $d) $d)")
                for items in (short, plain)]
    if readings[0] != readings[1] or readings[0][0] != "[((swap Accepted) (same Accepted))]" or len(readings[0]) != 4:
        raise AssertionError(readings)

    # A function that runs as written gives what its checked definition computes.
    calls = [(f, m, n) for f in ("plus", "times") for m, n in product(range(4), repeat=2)]
    ran = ask(f"!(import! &self develop (develop))\n!(develop &self (quote ({ARITHMETIC})))\n" + "\n".join(
        f"!({f} {numeral(m)} {numeral(n)})\n!(type:normal (Ref {f} {numeral(m)} {numeral(n)}))" for f, m, n in calls))[1:]
    for (f, m, n), run, normal in zip(calls, ran[::2], ran[1::2], strict=True):
        result = numeral(m + n if f == "plus" else m * n)
        if run != f"[{result}]" or normal != f"[(Normal Nat {result})]":
            raise AssertionError((f, m, n, run, normal))

    # A case without an equation, and a call on something that is not smaller.
    for equations in ("(= (f zero) zero)", "(= (f zero) zero) (= (f (succ $n)) (f (succ $n)))",
                      "(= (f zero) zero) (= (f (succ $n)) (f (succ (succ $n))))"):
        got = ask("!(import! &self develop (develop))\n!(develop &self (quote ((known Nat zero (succ Nat)) "
                  f"(: f (-> Nat Nat)) {equations} (theorem t (: n Nat) (== (f n) zero) (induction n)))))")
        if got != ["[((f NoDefinition))]"]:
            raise AssertionError((equations, got))

    # This fragment denotes polynomials over the naturals. Keep one
    # coefficient per monomial, counting repeated variables and terms.
    # A finite grid can miss an error. For k = 0,1,2,3 the two sides
    # k^4 + 11k^2 and 6k^3 + 6k agree, then differ by 24 at k = 4.
    rng = random.Random(20261226)

    def term(depth):
        if depth == 0 or rng.random() < .25:
            return rng.choice(["k", "m", "n", "zero"])
        head = rng.choice(["plus", "plus", "times", "succ"])
        return (head, *(term(depth - 1) for _ in range(1 if head == "succ" else 2)))

    def show(t):
        return t if isinstance(t, str) else f"({' '.join(map(show, t))})"

    def coefficients(t):
        match t:
            case "zero":
                return Counter()
            case str():
                return Counter({(t,): 1})
            case ("succ", a):
                return coefficients(a) + Counter({(): 1})
            case ("plus", a, b):
                return coefficients(a) + coefficients(b)
            case ("times", a, b):
                terms = Counter()
                for (u, n), (v, m) in product(coefficients(a).items(), coefficients(b).items()):
                    terms[tuple(sorted(u + v))] += n * m
                return terms
            case _:
                raise AssertionError(t)

    square = ("times", ("plus", "k", "m"), ("plus", "k", "m"))
    if coefficients(square) != {("k", "k"): 1, ("k", "m"): 2, ("m", "m"): 1}:
        raise AssertionError("incorrect cross term")
    pairs = []
    while len(pairs) < options.equations:
        a, b = term(3), term(3)
        true = coefficients(a) == coefficients(b)
        # Most random equations are false. Keep the true ones and as many false ones.
        if a != b and (true or sum(not p[2] for p in pairs) < options.equations // 2):
            pairs.append((a, b, true))
    # Every equation is a development of its own, in a fresh Space.
    source = "!(import! &self develop (develop))\n" + "\n".join(
        f"!(let $s (new-space) (develop $s (quote ({ARITHMETIC} (theorem t (: k Nat) (: m Nat) (: n Nat) "
        f"(== {show(a)} {show(b)}) (induction {'kmn'[i % 3]}) (using plus-zero plus-succ plus-assoc))))))"
        for i, (a, b, _) in enumerate(pairs))
    accepted = 0
    for (a, b, true), line in zip(pairs, ask(source), strict=True):
        if line.endswith("(t Accepted))]"):
            accepted += 1
            if not true:
                raise AssertionError(("a false equation was accepted", show(a), show(b)))
    truths = sum(p[2] for p in pairs)
    if not accepted:
        raise AssertionError("no random equation was proved, so nothing was tested")
    print(f"PASS: {len(EXPECTED)} developments, {2 * len(STATEMENTS)} statements compared, "
          f"{len(calls)} calls run and computed, "
          f"{len(pairs)} random equations: {truths} true, {accepted} of them proved, no false one")

    # Search the same goals without a supplied induction variable. A
    # received proof must survive a fresh reading of both endpoints and
    # fail when the right endpoint is replaced by its successor.
    methods = {
        "addition": "(using plus-zero plus-succ plus-assoc)",
        "addition and multiplication": "(using times-zero times-succ plus-zero plus-succ plus-assoc)",
    }
    verdicts = {label: Counter() for label in methods}
    for start in range(0, len(pairs), 10):
        group = pairs[start:start+10]
        questions = ['!(include "arithmetic_search.metta")',
                     '!(seek-law (quote (times k zero)) zero (quote (using times-zero)) 0 0)']
        trials = [(label, a, b, true) for a, b, true in group for label in methods]
        questions.extend(f'!(seek-law (quote {show(a)}) (quote {show(b)}) '
                         f'(quote {methods[label]}) {options.search_fuel} {options.resume_fuel})'
                         for label, a, b, _ in trials)
        responses = subprocess.run(
            [binary, "--quiet", "--lang", "relay", "-e", "\n".join(questions)],
            cwd=Path(__file__).resolve().parent, text=True, capture_output=True, timeout=90, check=True)
        result = responses.stdout.splitlines()
        if responses.stderr or result[:1] != ["[Paused]"]:
            raise AssertionError((start, responses.stderr, result[:1]))
        for (label, a, b, true), line in zip(trials, result[1:], strict=True):
            if line.startswith("[(Resumed ") and line.endswith(")]"):
                if not options.resume_fuel:
                    raise AssertionError(("unexpected second visit", line))
                verdicts[label][true, "resumed"] += 1
                line = "[" + line[len("[(Resumed "):-2] + "]"
                if line == "[(Proof Checked Rejected)]":
                    verdicts[label][true, "proved on resume"] += 1
            if line == "[(Proof Checked Rejected)]":
                if not true:
                    raise AssertionError(("automatic false proof", show(a), show(b)))
            elif line not in {"[Paused]", "[Exhausted]"}:
                raise AssertionError(("unexpected search result", show(a), show(b), line))
            elif options.show_open and true:
                print(label, line, show(a), "==", show(b))
            verdicts[label][true, line] += 1
    for label, counts in verdicts.items():
        proved = counts[True, "[(Proof Checked Rejected)]"]
        if options.search_fuel >= 1_000_000 and not proved:
            raise AssertionError(("no proof reached the independent goal check", label))
        print(f"PASS: auto with {label} lemmas proved {proved}/{truths} identities, "
              f"{counts[True, '[Exhausted]']} exhausted, {counts[True, '[Paused]']} paused, "
              f"{proved} altered goals refused. For {len(pairs)-truths} false equations "
              f"{counts[False, '[Exhausted]']} exhausted and {counts[False, '[Paused]']} paused.")
        if options.resume_fuel:
            print(f"Second visit with {label} lemmas proved {counts[True, 'proved on resume']} "
                  f"of {counts[True, 'resumed']} paused identities. "
                  f"Also resumed {counts[False, 'resumed']} false equations.")


if __name__ == "__main__":
    main()
