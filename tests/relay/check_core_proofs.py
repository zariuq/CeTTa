"""Proof terms computed from the declared dependent judgments, across sessions."""
from argparse import ArgumentParser
from pathlib import Path

from check_theories import COUNTS, IMPORT, QUESTIONS, ROOT, check, run
from check_explicit_paths import PRELUDE, dependent_uses
from conformance import Relay, paired_presentations
from gslt2parse_schema_v1 import Symbol, parse_sexprs, render

PROOF_GROUPS = {
    "Dependent": ("Dependent", "ScopeJudgments"),
    "ExplicitPaths": ("Dependent", "ExplicitPaths", "ScopeJudgments"),
}
GROUP_SIZE = {**COUNTS, "ScopeJudgments": 23}


def constructors(t):
    if isinstance(t, tuple):
        for field in t:
            yield from constructors(field)
    elif isinstance(t, Symbol) and t.text.startswith("proof:"):
        yield t.text.removeprefix("proof:")


def roundtrip(binary, profile, checker, questions):
    # The receiver has the generated checker and supplied terms. It has no
    # discovery trace, no saved bindings and no imports from the author.
    # Discovery may select a different derivation than a supplied article.
    # Both encodings of the supplied article must reconstruct exactly the
    # same proof. Check the original goal independently in both directions.
    rows = run(binary, QUESTIONS + """
!(import! &self article)
!(map-atom (across QUESTIONS) $q
   (case (article:certify PROFILE $q 60000)
      (((Certified CHECKER $full)
        (let* ((($op $args) (decons-atom $full))
               ((Evidence $n $g $plain $fields) (theory:explain PROFILE $q 60000))
               ((Evidence $m $u $compact $table) (theory:shared PROFILE $q 60000))
               ($a (article:export PROFILE $q $plain 60000))
               ($b (article:export PROFILE $q $compact 60000)))
          (case $a
            (((Certified CHECKER $other)
              (if (and (== $a $b) (and (== $q (cons-atom $op (cdr-atom $args)))
                       (== $q (cons-atom (car-atom $other) (cdr-atom (cdr-atom $other))))))
                 (unique-atom (quote ($full $other))) Changed))
             ($bad $bad)))))
       ($bad $bad))))
""".replace("PROFILE", profile).replace("CHECKER", checker).replace("QUESTIONS", questions))
    if len(rows) != 1 or not rows[0].startswith("[(") or not rows[0].endswith(")]"):
        raise AssertionError(str(rows)[:400])
    n = GROUP_SIZE[questions]
    [pairs] = parse_sexprs(rows[0][1:-1])
    if len(pairs) != n:
        raise AssertionError((profile, questions, len(pairs), n))
    for i, pair in enumerate(pairs):
        if not (isinstance(pair, tuple) and len(pair) in (1, 2)
                and all(isinstance(q, tuple) and len(q) >= 2 for q in pair)):
            raise AssertionError((profile, questions, i, str(pair)[:220]))
    claims = tuple(q for pair in pairs for q in pair)
    check(binary, IMPORT + """
!(map-atom (quote CLAIMS) $full
   (let* ((($op $args) (decons-atom $full))
          ($p (car-atom $args))
          ($q (quote ($op $p)))
          ((Inferred CHECKER $a) (theory:infer CHECKER $q 60000))
          ((Derived CHECKER $b $proof) (theory:select-shared CHECKER $q 60000)))
      (and (== $full $a) (== $full $b))))
""".replace("CHECKER", checker).replace("CLAIMS", render(claims)), "(" + " ".join(["True"] * len(claims)) + ")")
    return {op for claim in claims for op in constructors(claim[1])}


def dependent_routes(binary):
    # Keep every proof of a translation. The target type can depend on
    # a transported argument, even when the source body stays unchanged.
    code = PRELUDE + """
!(import! &self article)
(= (portable $src)
   (let* (((Translation $k (Has $t $a) (Has $u $b) $proof) (judgment:translate &m $src 500000))
          ($q (quote (translate $t $a $u $b))))
     (case (article:export ExplicitPaths $q $proof 500000)
       (((Certified $target $full)
         (let $p (index-atom $full 1)
           (case (theory:infer $target (quote (translate $p)) 500000)
             (((Inferred $name $claim) (Results (== $claim $full)
                (theory:check $name (quote (translate $p $t $a $t $b)) 500000)))
              ($bad $bad)))))
        ($bad $bad)))))
"""
    expected = []
    for _, term, ty, count in dependent_uses(0, 1):
        code += f"!(portable (quote (Has {term} {ty})))\n"
        expected.append("[" + ", ".join(["(Results True (NotDerived ExplicitPathsProofs))"] * count) + "]")
    rows = run(binary, code)
    if rows != expected:
        raise AssertionError((rows, expected))
    return sum(row.count("(Results ") for row in rows)


def coverage(binary, name, used, missing):
    # Count distinct operations occurring in the proof fields alone.
    # Read the expected labels from the original inferences.
    [line] = run(binary, IMPORT + f"""
!(map-atom (filter-atom (theory:forms {name}) $r (== (car-atom $r) rule-site)) $r (index-atom $r 1))
""")
    [rules] = parse_sexprs(line[1:-1])
    labels = {s.text for s in rules}
    if len(labels) != len(rules) or not used <= labels:
        raise AssertionError((name, len(rules), len(labels), used - labels))
    print(f"{name} round trips used {len(used)}/{len(labels)} proof constructors")
    if name == "Dependent" and labels != used:
        raise AssertionError(("Core rules without a proof example", sorted(labels - used)))
    if missing and labels != used:
        print("Unexercised", *sorted(labels - used))


def listed_contexts(binary):
    # Repack the nested scopes as linked entries. Listing the first
    # binding before the second hypothesis also changes its position.
    n = 0
    for use in ("x", "y"):
        claim = (f"(has (fn x Nat (fn y Nat (Refl {use}))) "
                 f"(Pi x Nat (Pi y Nat (Id Nat {use} {use}))))")
        prefix = IMPORT + f"!(import! &self article)\n!(bind! &q (quote {claim}))\n"
        for mode in ("explain", "shared"):
            [line] = run(binary, prefix + f"!(let (Evidence $n $g $p $v) (theory:{mode} Dependent &q 60000) $p)")
            [(kind, *rows)] = parse_sexprs(line[1:-1])
            tables = [rows.pop(0)] if rows[0][0] == Symbol("terms") else []
            scopes, steps = [], []
            for label, (*ports, ctx), *rest in rows:
                hyps = [x for x in ctx[1:] if x[0] == Symbol("hypothesis")]
                names = [x for x in ctx[1:] if x[0] == Symbol("binding")]
                for i, (h, v) in enumerate(zip(hyps, names, strict=True)):
                    entry = (Symbol("context"), i, h, v)
                    if i == len(scopes):
                        scopes.append(entry)
                    elif scopes[i] != entry:
                        raise AssertionError((entry, scopes[i]))
                if label == Symbol("assumption"):
                    rest[0] = 2 * hyps.index(ctx[rest[0]]) + 1
                steps.append((label, (*ports, len(hyps)), *rest))
            if len(scopes) != 2:
                raise AssertionError(scopes)
            proof = render((kind, *tables, (Symbol("contexts"), *scopes), *steps))
            n += check(binary, prefix + f"""
!(let* (($p (quote {proof}))
        ((Certified $name $claim) (article:certify Dependent &q 60000))
        ($export (article:export Dependent &q $p 60000)))
   (Verify (theory:replay Dependent &q $p 60000) (== $export (quote (Certified $name $claim)))))
""", "(Verify (Checked Dependent) True)")
    return n


def changed_claims(binary, profile):
    # Rejection requires a complete search. Two nested path comparisons
    # require over 70,000 units. The supplied proof has its own replay cap.
    checker = profile + "Proofs"
    n = GROUP_SIZE["ScopeJudgments"]
    check(binary, QUESTIONS + """
!(import! &self article)
!(map-atom (scope-judgments) ($good $bad)
   (let* (((Certified CHECKER $full) (article:certify PROFILE $good 60000))
          (($head $args) (decons-atom $bad))
          ($changed (cons-atom $head (cons-atom (index-atom $full 1) $args))))
      (and (== (article:certify PROFILE $bad 100000) (NotDerived PROFILE))
           (== (theory:check CHECKER $changed 60000) (NotDerived CHECKER)))))
""".replace("CHECKER", checker).replace("PROFILE", profile), "(" + " ".join(["True"] * n) + ")")
    return 2 * n


def controls(binary):
    return check(binary, IMPORT + """
!(import! &self article)
!(article:certify Dependent (quote (has zero Bool)) 6000)
!(article:certify Dependent (quote (has zero Nat)) 0)
!(article:certify Dependent (quote (has zero Nat)) 1)
!(article:certify Dependent (quote (has $open Nat)) 5000)
!(article:certify Shared (quote (has zero Nat)) 5000)
!(let (Evidence $n $goal $p $v) (theory:shared Dependent (quote (has zero Nat)) 60000)
   (article:export Dependent (quote (has False Bool)) $p 60000))
!(article:export Dependent (quote (has zero Nat)) (quote (ByProof)) 60000)
!(article:certify Dependent (quote (has (fn x Nat (quote x)) (Pi y Nat (Code Nat)))) 60000)
!(theory:check DependentProofs (quote (has zero Nat)) 5000)
!(theory:check DependentProofs (quote (has (proof:AtHome (proof:Initial Here)) zero Bool)) 5000)
!(theory:check DependentProofs (quote (has (proof:AtHome (proof:FalseIntro Here)) zero Nat)) 5000)
!(theory:check DependentProofs (quote (has (proof:AtHome (proof:Initial Elsewhere)) zero Nat)) 5000)
!(theory:check Dependent (quote (has (proof:AtHome (proof:Initial Here)) zero Nat)) 5000)
!(theory:check DependentProofs (quote (has (proof:AtHome (proof:Initial Here)) zero Nat)) 1)
!(let* (($q (quote (checks (fn p (Id (Sort 0) Nat Nat) p)
          (Pi p (Id (Sort 0) Nat Nat) (Id (Sort 1) Nat Nat)))))
        ((Certified $page $full) (article:certify Dependent $q 150000)))
    (Policies (theory:check $page $full 150000)
              (article:certify ExplicitPaths $q 150000)
              (theory:check ExplicitPathsProofs $full 150000)))
!(let* (($q (quote (has (fn x Nat (fn y Nat (Refl x))) (Pi x Nat (Pi y Nat (Id Nat x x))))))
        ((Certified $target (has $p $x $a)) (article:certify Dependent $q 60000))
        ($r (quote (has (fn x Nat (fn y Nat (Refl y))) (Pi x Nat (Pi y Nat (Id Nat y y))))))
        ($changed (cons-atom has (cons-atom $p (cdr-atom $r)))))
   (Results (theory:check Dependent $r 60000) (theory:check $target $changed 60000)))
!(let* (($q (quote (has (proof:AtHome (proof:Initial Here)))))
        ((Derived $name $claim $proof) (theory:select-shared DependentProofs $q 5000)))
   (Verify (theory:shared-results $q $proof 1)
     (theory:replay $name $claim $proof 5000)
     (theory:replay $name (quote (has (proof:AtHome (proof:FalseIntro Here)) False Bool)) $proof 5000)))
""", "(NotDerived Dependent)", "(Pending budget)", "(Pending search)", "(Outside open)",
          "(Outside proof-layout)", "(Rejected article)", "(Rejected article)",
          "(NotDerived Dependent)", "(Outside judgment)",
          *["(NotDerived DependentProofs)"] * 3,
          "(Outside judgment)", "(Pending search)",
          "(Policies (Checked DependentProofs) (NotDerived ExplicitPaths) (NotDerived ExplicitPathsProofs))",
          "(Results (Checked Dependent) (NotDerived DependentProofs))",
          "(Verify (Pending output) (Checked DependentProofs) (Rejected article))")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--missing", action="store_true", help="list constructors absent from the round trips")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    r = Relay(binary)
    paired_presentations(r, ROOT / "examples/relay/observations", "core_proofs",
                         "(Reconstructed True True Nat (Normal Nat zero))",
                         "(Results (Checked DependentProofs) (Checked Dependent) (NotDerived DependentProofs))",
                         "(Checked DependentProofs)",
                         "(Policies (NotDerived Dependent) (Checked ExplicitPathsProofs) (NotDerived DependentProofs))",
                         '(Prepared DependentProofs True (Rejected (Scope widens 0 "Proof")))',
                         args=("--quiet",))
    n = wrong = 0
    for profile, groups in PROOF_GROUPS.items():
        checker = profile + "Proofs"
        used = set()
        for group in groups:
            used.update(roundtrip(binary, profile, checker, group))
            n += GROUP_SIZE[group]
        wrong += changed_claims(binary, profile)
        coverage(binary, profile, used, args.missing)
    print(f"PASS: {n} proof terms exported and reconstructed in fresh sessions in both formats, "
          f"{dependent_routes(binary)} dependent translations, "
          f"{listed_contexts(binary)} listed contexts, {wrong + controls(binary) + r.count} controls and notation checks")


if __name__ == "__main__":
    main()
