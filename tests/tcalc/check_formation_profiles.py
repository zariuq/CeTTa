#!/usr/bin/env python3
"""Authored LF and CoC formation profiles compiled to plain CeTTa Transform."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run
from guest_derivations import forms


def profile(program, constructors):
    """Read the actual sort axioms and binary product table, in declaration order."""
    rows = []
    for item in forms(program):
        if not isinstance(item, tuple) or not item or item[0] != "infer":
            continue
        head, *arguments = item[-1]
        if head in constructors:
            assert len(item) == 4 and item[2] == "---", item
            row = tuple(json.loads(x[0]) if isinstance(x, tuple) else x for x in arguments)
            rows.append((constructors.index(head), row))
    return rows


def check_profiles(binary, work, reference=None):
    work.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).with_name("formation_profiles.module").resolve(strict=True)
    library = source.parents[2] / "lib/tcalc_gslt_transform.metta"
    theories = (("LF", 13), ("Polymorphic", 14), ("CoC", 15))
    driver = work / "compile-profiles.metta"
    driver.write_text("\n".join([
        f"!(import! &self {json.dumps(str(library))})",
        *(compile_theory(source, name, work / f"{name}.tcalc") for name, _ in theories),
        "",
    ]))
    compiled = run(binary, driver).splitlines()
    assert compiled == ["true", *(f'(compiled "{name}" {count} 0)' for name, count in theories)], compiled

    lf_prog, middle, coc_prog = [(work / f"{name}.tcalc").read_text() for name, _ in theories]
    assert middle.startswith(lf_prog) and coc_prog.startswith(middle)
    assert middle.removeprefix(lf_prog).strip() == '(infer ProductOverTypes --- (productSort ("Kind") ("Type") ("Type")))'
    assert coc_prog.removeprefix(middle).strip() == '(infer ProductOverKinds --- (productSort ("Kind") ("Kind") ("Kind")))'
    if reference is not None:
        for program, text in zip((lf_prog, coc_prog), reference, strict=True):
            actual = profile(program, ("sortAxiom", "productSort"))
            wanted = profile(text, ("sort-axiom", "product-sort"))
            assert wanted and actual == wanted, (actual, wanted)

    nat, family = '("Const" ("Nat"))', '("Const" ("Family"))'
    zero, one = '("Const" ("Zero"))', '("Const" ("One"))'
    fam_n, fam_i = f'("App" {family} n)', f'("App" {family} i)'
    fam_zero, fam_one = f'("App" {family} {zero})', f'("App" {family} {one})'

    dep_id = f'("Lam" {nat} (n. ("Lam" {fam_n} (x. x))))'
    dep_bad = f'("Lam" {nat} (n. ("Lam" {fam_n} (x. n))))'
    dep_ty = f'("Pi" {nat} (i. ("Pi" {fam_i} (y. {fam_i}))))'
    beta_val = f'("Lam" {fam_zero} (h. h))'
    beta_ty = f'("Pi" {fam_zero} (h. {fam_zero}))'
    wrong_ty = f'("Pi" {fam_one} (h. {fam_one}))'
    wrong_val = f'("Lam" {fam_one} (h. h))'
    family_kind = f'("Pi" {nat} (n. ("Sort" ("Type"))))'

    poly_id = '("Lam" ("Sort" ("Type")) (A. ("Lam" A (x. x))))'
    poly_bad = '("Lam" ("Sort" ("Type")) (A. ("Lam" A (x. A))))'
    poly_ty = '("Pi" ("Sort" ("Type")) (B. ("Pi" B (y. B))))'
    type_op = '("Lam" ("Sort" ("Type")) (A. A))'
    type_op_ty = '("Pi" ("Sort" ("Type")) (B. ("Sort" ("Type"))))'

    shared_queries = [
        f'(query typing {zero} (out {nat}))',
        '(query typing ("Sort" ("Type")) (out ("Sort" ("Kind"))))',
        '(query typing ("Sort" ("Kind")))',
        f'(query typing {family_kind} (out ("Sort" ("Kind"))))',
        f'(query typing {dep_id})',
        f'(query typing {dep_id} (out {dep_ty}))',
        f'(query typing {dep_bad} (out {dep_ty}))',
        f'(query typing ("App" {dep_id} {zero}) (out {beta_ty}))',
        f'(query typing ("App" {dep_id} {zero}) (out {wrong_ty}))',
        f'(query beta ("App" ("Lam" {nat} (x. x)) {zero}) (out {zero} {nat}))',
        f'(query beta ("App" {dep_id} {zero}) (out {beta_val} {beta_ty}))',
        f'(query beta ("App" {dep_id} {zero}) (out {beta_val} {wrong_ty}))',
        f'(query beta ("App" {dep_id} {zero}) (out {wrong_val} {beta_ty}))',
    ]
    coc_only_queries = [
        f'(query typing {poly_id})',
        f'(query typing {poly_id} (out {poly_ty}))',
        f'(query typing {poly_bad} (out {poly_ty}))',
        f'(query beta ("App" {poly_id} {nat}) (out ("Lam" {nat} (x. x)) ("Pi" {nat} (y. {nat}))))',
        f'(query typing {type_op_ty} (out ("Sort" ("Kind"))))',
        f'(query typing {type_op} (out {type_op_ty}))',
        f'(query beta ("App" {type_op} {nat}) (out {nat} ("Sort" ("Type"))))',
    ]

    shared_expected = [
        "(queried typing answered)", "(queried typing answered)", "(queried typing refused)",
        "(queried typing answered)", "(queried typing answered)", "(queried typing answered)",
        "(queried typing refused)", "(queried typing answered)", "(queried typing refused)",
        "(queried beta answered)", "(queried beta answered)", "(queried beta refused)",
        "(queried beta refused)",
    ]
    lf_coc_expected = ["(queried typing refused)"] * 3 + ["(queried beta refused)"] + [
        "(queried typing refused)", "(queried typing refused)", "(queried beta refused)"
    ]
    coc_coc_expected = [
        "(queried typing answered)", "(queried typing answered)", "(queried typing refused)",
        "(queried beta answered)", "(queried typing answered)", "(queried typing answered)",
        "(queried beta answered)",
    ]
    # Only quantification over types returning an ordinary type has
    # become available at the middle stage.
    middle_expected = coc_coc_expected[:4] + lf_coc_expected[4:]
    for label, prog, tail_expected in (("LF", lf_prog, lf_coc_expected), ("Polymorphic", middle, middle_expected),
                                       ("CoC", coc_prog, coc_coc_expected)):
        verdicts, trace = query(binary, work, f"{label}-profile", prog, *shared_queries, *coc_only_queries)
        assert verdicts == shared_expected + tail_expected, (label, verdicts)
        assert any(
            '(answer typing (arguments ("Pi" ("Const" ("Nat")) (x. ("Pi" ("App" ("Const" ("Family")) x) (x_1. ("App" ("Const" ("Family")) x))))))' in l
            for l in trace
        ), trace
        for rule in ("SortIntro ", "Constant ", "Product ", "Abstraction ", "Application ", "Beta ", "assumption ",
                     "Universe ", "ProductType ", "ProductKind "):
            assert any(f" {rule}(parents" in line for line in trace), (label, rule)
        if label == "CoC":
            for rule in ("ProductOverTypes ", "ProductOverKinds "):
                assert any(f" {rule}(parents" in line for line in trace), rule
            assert any('(answer typing (arguments ("Pi" ("Sort" ("Type")) (x. ("Pi" x (x_1. x)))))' in l
                       for l in trace), trace

    # Derivations (plain and shared) and replay across LF and CoC.
    dep_deriv_cmd = f'(derive typing {dep_id} (out {dep_ty}))'
    dep_shared_cmd = f'(derive typing {dep_id} (out {dep_ty}) (shared))'
    beta_deriv_cmd = f'(derive beta ("App" {dep_id} {zero}) (out {beta_val} {beta_ty}))'
    poly_deriv_cmd = f'(derive typing {poly_id} (out {poly_ty}))'
    poly_shared_cmd = f'(derive typing {poly_id} (out {poly_ty}) (shared))'
    type_op_cmd = f'(derive typing {type_op} (out {type_op_ty}))'

    dep_claim = (
        '(typing (arguments ("Lam" ("Const" ("Nat")) (lam ("Lam" ("App" ("Const" ("Family")) ^0) (lam ^0))))) '
        '(arguments ("Pi" ("Const" ("Nat")) (lam ("Pi" ("App" ("Const" ("Family")) ^0) (lam ("App" ("Const" ("Family")) ^1)))))))'
    )
    beta_claim = (
        '(beta (arguments ("App" ("Lam" ("Const" ("Nat")) (lam ("Lam" ("App" ("Const" ("Family")) ^0) (lam ^0)))) ("Const" ("Zero")))) '
        '(arguments ("Lam" ("App" ("Const" ("Family")) ("Const" ("Zero"))) (lam ^0)) '
        '("Pi" ("App" ("Const" ("Family")) ("Const" ("Zero"))) (lam ("App" ("Const" ("Family")) ("Const" ("Zero")))))))'
    )
    poly_claim = (
        '(typing (arguments ("Lam" ("Sort" ("Type")) (lam ("Lam" ^0 (lam ^0))))) '
        '(arguments ("Pi" ("Sort" ("Type")) (lam ("Pi" ^0 (lam ^1))))))'
    )
    type_op_claim = (
        '(typing (arguments ("Lam" ("Sort" ("Type")) (lam ^0))) '
        '(arguments ("Pi" ("Sort" ("Type")) (lam ("Sort" ("Type"))))))'
    )

    for name, src_prog, cmd, lf_ok, coc_ok, expected_claim in (
        ("dep-plain", lf_prog, dep_deriv_cmd, True, True, dep_claim),
        ("dep-shared", lf_prog, dep_shared_cmd, True, True, None),
        ("beta-plain", lf_prog, beta_deriv_cmd, True, True, beta_claim),
        ("poly-plain", coc_prog, poly_deriv_cmd, False, True, poly_claim),
        ("poly-shared", coc_prog, poly_shared_cmd, False, True, None),
        ("typeop-plain", coc_prog, type_op_cmd, False, True, type_op_claim),
    ):
        verdicts, trace = query(binary, work, f"derive-{name}", src_prog, cmd)
        assert len(verdicts) == 1 and verdicts[0].endswith(" answered)"), (name, verdicts)
        [receipt] = [line for line in trace if line.startswith("(derivation ")]
        if "shared" in name:
            assert "(terms " in receipt, receipt
        else:
            assert "(assumption " in receipt, receipt
        for target_name, target_prog, ok in (("lf", lf_prog, lf_ok), ("coc", coc_prog, coc_ok)):
            _, replay = query(binary, work, f"replay-{name}-{target_name}", target_prog, f"(read-judgment {receipt})")
            if not ok:
                assert replay == ["(judgment-proof invalid)"], (name, target_name, replay)
            elif expected_claim is not None:
                assert replay == [f"(judgment-proof checked {expected_claim})"], (name, target_name, replay)
            else:
                assert len(replay) == 1 and replay[0].startswith("(judgment-proof checked (shared "), replay
        if name == "beta-plain":
            head, tail = receipt.rsplit('("Zero")', 1)
            tampered = head + '("One")' + tail
            for target_name, target_prog in (("lf", lf_prog), ("coc", coc_prog)):
                _, rejected = query(binary, work, f"tampered-{target_name}", target_prog, f"(read-judgment {tampered})")
                assert rejected == ["(judgment-proof invalid)"], (target_name, rejected)

    print("Authored LF and CoC formation profiles, typed beta, polymorphism, and shared replay passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    check_profiles(options.cetta.resolve(strict=True), options.work.resolve())
