"""Proof terms computed from the declared dependent judgments, across sessions."""
from argparse import ArgumentParser
from pathlib import Path

from check_theories import COUNTS, IMPORT, QUESTIONS, ROOT, check, run
from check_explicit_paths import PRELUDE, dependent_uses
from conformance import Relay, paired_presentations
from gslt2parse_schema_v1 import Symbol, parse_sexprs, render

PROOF_GROUPS = {
    "Dependent": ("Dependent", "ScopeJudgments", "EquationJudgments"),
    "ExplicitPaths": ("Dependent", "ExplicitPaths", "ScopeJudgments", "EquationJudgments"),
}
GROUP_SIZE = {**COUNTS, "ScopeJudgments": 23, "EquationJudgments": 10}
PATH_PROGRAM = (ROOT / "benchmarks/relay/explicit_paths.metta").read_text().removesuffix("!(run-paths)\n")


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


def path_cases(binary):
    """Keep different proofs of one statement as well as different translations."""
    [line] = run(binary, PATH_PROGRAM + """
!(map-atom (questions) ($name $n $q)
   (let $rows (certificates $q)
     (Cases $name $n $q (map-atom $rows (Certified ExplicitPathsProofs $claim)
         (Pair $claim (change-input $claim))))))
""")
    [groups] = parse_sexprs(line[1:-1])
    assert len(groups) == 23 and len({g[1] for g in groups}) == len(groups)
    total = 0
    for tag, name, n, inputs, rows in groups:
        assert tag == Symbol("Cases") and len(rows) == n, (name, n, len(rows))
        claims = [q for _, q, _ in rows]
        assert len({q[1] for q in claims}) == n, name
        statements = {(q[0], *q[2:]) for q in claims}
        assert len(statements) == (1 if name == Symbol("successor") else n), name
        for pair, full, wrong in rows:
            assert pair == Symbol("Pair") and full != wrong and full[:2] == wrong[:2]
            assert (full[0], *full[2:len(inputs)+1]) == inputs, name
        total += n
        yield rows
    assert total == 30


def path_roundtrips(binary):
    used = set()
    count = 0
    for rows in path_cases(binary):
        # A fresh reader gets the proof and no source article or search state.
        check(binary, IMPORT + """
!(map-atom (quote CASES) (Pair $claim $bad)
   (let* ((($op $args) (decons-atom $claim))
          ($p (car-atom $args))
          ($q (quote ($op $p)))
          ((Inferred ExplicitPathsProofs $a) (theory:infer ExplicitPathsProofs $q 500000))
          ((Derived ExplicitPathsProofs $b $proof) (theory:select-shared ExplicitPathsProofs $q 500000)))
     (and (and (== $claim $a) (== $claim $b))
          (== (theory:check ExplicitPathsProofs $bad 500000) (NotDerived ExplicitPathsProofs)))))
""".replace("CASES", render(rows)), "(" + " ".join(["True"] * len(rows)) + ")")
        for _, full, _ in rows:
            used.update(constructors(full[1]))
        count += len(rows)
    return used, count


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
    if missing and labels != used:
        print("Unexercised", *sorted(labels - used))
    if labels != used:
        raise AssertionError((name, "rules without a proof example", sorted(labels - used)))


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


def equation_controls(binary):
    # The second domain depends on the matched constructor. A proof
    # for the other branch cannot pass at either value.
    return check(binary, QUESTIONS + """
!(type:elaborate (at-index 1 (Refl 0)))
!(type:elaborate (at-index 0 (Refl 1)))
!(type:elaborate (first-of Bool True zero))
!(type:elaborate (from-left True 2))
!(let (Elaborated $a $t) (type:elaborate (+ 1 2))
   (Reading $a (theory:check Dependent (quote (has $t $a)) 60000)
               (theory:check ExplicitPaths (quote (has $t $a)) 60000)))
""", "(Rejected endpoints (type:elaborate (at-index 1 (Refl 0))))",
          "(Rejected endpoints (type:elaborate (at-index 0 (Refl 1))))",
          "(Rejected type-mismatch (type:elaborate (first-of Bool True zero)))",
          "(Rejected type-mismatch (type:elaborate (from-left True 2)))",
          "(Reading Number (NotDerived Dependent) (NotDerived ExplicitPaths))")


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


def expansion_controls(binary):
    return check(binary, """
!(import! &self article)
!(import! &self theory)
(: fixed (Opaque Nat zero))
(: point (Definition Nat zero))
(: another (Definition Nat (Ref point)))
!(article:question &self (quote (Ref another)) 0)
!(article:question &self (quote (Ref another)) 1)
!(article:question &self (quote (Ref another)) 2)
!(article:question &self (quote (Ref another)) 3)
!(article:question &self (quote (Ref fixed)) 2)
!(theory:check Dependent (article:question &self (quote (Ref fixed)) 2) 8000)
!(article:question &self (quote (Ref absent)) 3)
!(car-atom (article:question &self (quote (Ref another zero)) 3))
!(article:question &self (quote zero) 2)
!(article:question &self (quote (Ref another)) -1)
!(let $q (article:question &self (quote (Ref another)) 3)
   (theory:check Dependent $q 8000))
""", "(Pending expansion)", "(Pending expansion)", "(Pending expansion)",
        "(has (Ann Nat (Ann Nat zero)) Nat)", "(has (Ref fixed) Nat)", "(NotDerived Dependent)",
        "(Residual unknown-definition (type:elaborate (Ref absent)))", "Rejected",
        "(has zero Nat)", "(Pending expansion)", "(Checked Dependent)")


def library_proof(binary):
    """Pass only a proof across the boundary, with no identity library at the receiver."""
    outputs = [
        "[(Pending expansion)]",
        "[(Expansion True False Equal (NotDerived ExplicitPaths) (NotDerived Dependent))]",
        "[(Recovered ExplicitPathsProofs True True)]",
        "[(Alternative Checked Rejected (NotDerived ExplicitPathsProofs))]",
    ]
    reader = Relay(binary)
    atoms = []
    for syntax, suffix in (("sexpr", ""), ("indent", ".indent")):
        example = ROOT / f"examples/relay/observations/proof_library{suffix}.metta"
        program = example.read_text().replace('"proof_inputs.metta"',
                                             '"examples/relay/observations/proof_inputs.metta"')
        result = reader.execute(program, "--quiet", "--syntax", syntax)
        if result.returncode or result.stderr or result.stdout.splitlines() != outputs:
            raise AssertionError((syntax, result))
        structure = reader.execute(program, "--syntax", syntax, "--print-syntax", "atoms")
        if structure.returncode or not structure.stdout:
            raise AssertionError(structure)
        atoms.append(structure.stdout)
    if atoms[0] != atoms[1]:
        raise AssertionError("proof presentations read differently")
    header = '!(include "examples/relay/observations/proof_library.metta")\n'
    [line] = run(binary, header + "!(let (Certified ExplicitPathsProofs $full) &cert $full)")
    [claim] = parse_sexprs(line[1:-1])
    relation, proof, term, typ = claim
    if relation != Symbol("has") or "(Ref " in render(term) or "(Ref " in render(typ):
        raise AssertionError(line[:160])
    # This process receives no proposed type, term, helper or source definition.
    check(binary, IMPORT + "!(car-atom (type:infer (Ref circle)))\n"
          f"!(theory:infer ExplicitPathsProofs (quote (has {render(proof)})) 100000)",
          "Residual", f"(Inferred ExplicitPathsProofs {line[1:-1]})")
    check(binary, IMPORT + f"!(theory:check ExplicitPathsProofs (quote {line[1:-1]}) 100000)",
          "(Checked ExplicitPathsProofs)")
    return set(constructors(proof))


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
                         "(Revised 8 True False (Equal Nat) (NotDerived DependentProofs))",
                         args=("--quiet",))
    matrix = "(" + " ".join("(" + " ".join(
        "Checked" if i == j else "NotDerived" for j in range(4)) + ")" for i in range(4)) + ")"
    paired_presentations(r, ROOT / "examples/relay/observations", "path_routes",
                         "(Results 4 1 (Normal (Sigma (Id (Sort 1) Nat Nat) "
                         "(Id (Id (Sort 1) Nat Nat) (idx 0) (Refl Nat))) (Pair (Refl Nat) (Refl (Refl Nat)))))",
                         "(True True True True)", matrix, args=("--quiet",))
    n = 0
    wrong = equation_controls(binary) + expansion_controls(binary)
    for profile, groups in PROOF_GROUPS.items():
        checker = profile + "Proofs"
        used = set()
        for group in groups:
            used.update(roundtrip(binary, profile, checker, group))
            n += GROUP_SIZE[group]
        wrong += changed_claims(binary, profile)
        if profile == "ExplicitPaths":
            used.update(library_proof(binary))
            n += 1
            extra, count = path_roundtrips(binary)
            used.update(extra)
            n += count
            wrong += count
        coverage(binary, profile, used, args.missing)
    print(f"PASS: {n} proof terms reconstructed in fresh sessions, "
          f"{dependent_routes(binary)} dependent translations, "
          f"{listed_contexts(binary)} listed contexts, {wrong + controls(binary) + r.count} controls and notation checks")


if __name__ == "__main__":
    main()
