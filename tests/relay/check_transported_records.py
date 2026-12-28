"""Verify examples/relay/transported_records.metta, adversarial J/eta/quote laws, and optional costs."""
import argparse
from pathlib import Path

from transport_support import ROOT, S, check, measure_cmd, parse_row, run

EXAMPLE = ROOT / "examples/relay/transported_records.metta"
CONVERSION = ROOT / "examples/relay/conversion.metta"


def example_header():
    marker = "; 1. Permitted eta expansion"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing section marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)[0]


def verify_example(binary):
    rows = run(binary, EXAMPLE)
    records = [parse_row(r) for r in rows]
    check(len(records) == 5, f"expected 5 summary rows, got {len(records)}: {records}")

    two = (S("succ"), (S("succ"), S("zero")))
    consumed_two = (S("Consumed"), two, (S("Refl"), two))

    eta, index_change, refused, quoting, revision = records

    # 1. Permitted eta expansion (pair + function): direct and J-on-Refl reduce to Bound 0.
    check(eta == (
        S("Eta"),
        (S("ReducedHead"), (S("Bound"), 0)),
        (S("SameNormal"), S("True")),
        (S("EqualVal"), S("Equal")),
        (S("DirectConcrete"), consumed_two),
        (S("ViaJConcrete"), consumed_two),
    ), f"unexpected Eta row: {eta}")

    # 2. Genuine index changes stay neutral (Leaf J / Leaf IndG) on open/abstract paths and compute on concrete input.
    check(index_change == (
        S("IndexChange"),
        (S("OpenNeutral"), (S("Leaf"), S("J"))),
        (S("AbstractNeutral"), (S("Leaf"), S("J"))),
        (S("AbstractProofNeutral"), (S("Leaf"), S("IndG"))),
        (S("ConcreteTransport"), consumed_two),
    ), f"unexpected IndexChange row: {index_change}")

    # 3. Non-convertible mismatches without a path are refused.
    check(refused == (
        S("RefusedCases"),
        (S("DirectWithoutPath"), (S("Rejected"), S("type-mismatch"))),
        (S("ReflOnNonConvertible"), (S("Rejected"), S("endpoints"))),
        (S("ShiftedCurve"), (S("Rejected"), S("type-mismatch"))),
        (S("WrongReading"), (S("Rejected"), S("endpoints"))),
    ), f"unexpected RefusedCases row: {refused}")

    # 4. Quoting observes differences erased by conversion, and Unquote restores equality.
    check(quoting == (
        S("Quoting"),
        (S("ProfileEta"), S("Equal"), (S("Rejected"), S("not-convertible")), S("Equal")),
        (S("TransportVsDirect"), S("Equal"), (S("Rejected"), S("not-convertible")), S("Equal")),
        (S("StagedConsumer"),
         (S("Rejected"), S("not-convertible")),
         (S("Normal"), S("Nat"), two)),
    ), f"unexpected Quoting row: {quoting}")

    # 5. Same point, distinct observations.
    check(revision == (
        S("Revision"), (S("StrictReplay"), S("ChangedSignature")),
        (S("AtOne"), S("Equal"), S("Equal")),
        (S("IndexedRecord"), (S("Rejected"), S("type-mismatch"))),
        (S("AtZero"), (S("Quoted"), S("Equal")),
         (S("Value"), (S("Rejected"), S("not-convertible")))),
    ), f"unexpected Revision row: {revision}")


def verify_carry(binary):
    # At zero the new curve really does yield two. A record claiming
    # this was the original answer must still fail at the origin.
    source = EXAMPLE.read_text() + """
!(let* (((Judged $key $goal $old) &at-zero)
        ($fake (Judged $key $goal (Normal Nat (succ (succ zero)))))
        ($fresh (math:carry &original &replacement &reading))
        ((Judged $newkey $ask $result) $fresh))
   (Review (math:carry &original &replacement $fake)
           (math:carry &replacement &replacement &reading)
           (math:carry &original &replacement (Judged $key $goal (Normal Nat $unfilled)))
           (math:carry &original &replacement (math:review &original (quote (type:infer zero))))
           (math:recheck &replacement $fresh)
           (math:recheck &original $fresh)
           (== $key $newkey) (car-atom $ask) $result))
!(let* (((Judged $key $goal $old) &at-zero)
        ($fake (Judged $key $goal (Normal Nat (succ (succ zero)))))
        ($rows (&reading &at-zero $fake &reading &program &row &evidence wrong))
        ($many (math:carry-all &original &replacement $rows))
        ($single (map-atom $rows $r (math:carry &original &replacement $r))))
   (Batch (size-atom $many) (== $many $single) (== (index-atom $many 0) (index-atom $many 3))
     (index-atom $many 2) (index-atom $many 7)
     (math:carry-all &original &replacement ())
     (math:carry-all &original &replacement (quote ($open wrong)))
     (math:carry-all &original missing ($fake))
     (math:carry-all missing &replacement (&reading))
     (math:carry-all &original missing (&reading))))
"""
    rows = run(binary, source)
    check(len(rows) == 7 and rows[-2] == (
        "[(Review (SourceRefused ChangedAnswer) (SourceRefused ChangedSignature) "
        "OpenRecord NotANormalResult Replayed ChangedSignature False type:equal (Equal Nat))]"
    ), rows[-2:])
    check(rows[-1] == (
        "[(Batch 8 True True (SourceRefused ChangedAnswer) NotANormalResult () "
        "(OpenRecord NotANormalResult) ((SourceRefused ChangedAnswer)) "
        "((SourceRefused (NotRecorded not-installed))) ((NotRecorded not-installed)))]"
    ), rows[-1])


def verify_adversarial(binary):
    header = example_header()

    # A. Separate function-only eta vs pair-only eta under Record and Code,
    #    bare check-only lambda through recheck-at (via Ann), bad J motive/base,
    #    opaque path staying neutral under J, and math:recheck verifying actual answer.
    adversarial = header + """
!(import-as! &self mathematics math)

; Opaque equality path between two profiles: must stay neutral under J.
(: opaque-eq (Opaque
  (Pi s (Ref Profile) (Id (Ref Profile) s (Ref eta-profile s)))
  (fn s (Refl s))))

!(bind! &frozen (math:freeze))
!(bind! &receipt (math:review &frozen (quote (type:normal
   (Ref reading-of (Pair (Ref bump) (succ zero))
     (Ref transport (fn u (Record u))
       (Pair (Ref bump) (Ref plus (succ zero) zero))
       (Pair (Ref bump) (succ zero))
       (Ref pair-path (Ref bump) (succ zero))
       (entry (Pair (Ref bump) (Ref plus (succ zero) zero))
              (succ (succ zero)) (Refl (succ (succ zero))))))))))

!(let* (($fn-eta-ty (quote (Pi f (Pi k Nat Nat) (Pi r (Record (Pair f zero))
          (Record (Pair (fn n Nat (App f n)) zero))))))
        ($fn-id (quote (fn f (Pi k Nat Nat) (fn r (Record (Pair f zero)) r))))
        ($pair-eta-ty (quote (Pi s (Ref Profile) (Pi r (Record s)
          (Record (Pair (Fst s) (Snd s)))))))
        ($eta-ty (quote (Pi s (Ref Profile) (Pi r (Record s) (Record (Ref eta-profile s))))))
        ($id-r (quote (fn s (Ref Profile) (fn r (Record s) r))))
        ($bare-r (quote (fn s (fn r r))))
        ($opaque-term (quote (fn s (Ref Profile) (fn r (Record s)
          (Ref transport (fn u (Record u)) s (Ref eta-profile s) (Ref opaque-eq s) r)))))
        ((Preserved $v-id) (recheck-at $id-r $eta-ty))
        ((Preserved $v-bare) (recheck-at $bare-r $eta-ty))
        ((Preserved $v-op) (recheck-at $opaque-term $eta-ty))
        ($ok-recheck (math:recheck &frozen &receipt))
        ((Judged $key $goal $ans) &receipt)
        ($bad-recheck (math:recheck &frozen (Judged $key $goal forged))))
   (Adversarial
     (FnOnlyEta
       (verdict (type:check $fn-id $fn-eta-ty))
       (verdict (type:equal (Code (Pi f (Pi n Nat Nat) (Pi n Nat Nat)))
         (quote (fn f (Pi n Nat Nat) f))
         (quote (fn f (Pi n Nat Nat) (fn n Nat (App f n)))))))
     (PairOnlyEta
       (verdict (type:check $id-r $pair-eta-ty))
       (verdict (type:equal (Code (Pi s (Ref Profile) (Ref Profile)))
         (quote (fn s (Ref Profile) s))
         (quote (fn s (Ref Profile) (Pair (Fst s) (Snd s)))))))
     (BareLambdaRecheck
       (verdict (type:equal $eta-ty $v-bare $v-id))
       (body-head (Contextual 0 $v-bare)))
     (BadJMotive (verdict (type:infer
       (fn s (Ref Profile) (fn r (Record s)
         (J (Ref Profile) s
           (fn u (Ref Profile) (fn h (Id (Ref Profile) u s) (Record u)))
           r s (Refl s)))))))
     (BadJBase (verdict (type:infer
       (fn s (Ref Profile)
         (J (Ref Profile) s
           (fn u (Ref Profile) (fn h (Id (Ref Profile) s u) (Record u)))
           zero s (Refl s))))))
     (OpaqueStaysNeutral
       (body-head (Contextual 0 $v-op))
       (not (== $v-op $v-id)))
     (ModuleRecheck $ans $ok-recheck $bad-recheck)))
"""
    rows = [parse_row(r) for r in run(binary, adversarial)]
    check(len(rows) == 1, f"expected 1 Adversarial row, got {rows}")
    adv = rows[0]
    two = (S("succ"), (S("succ"), S("zero")))
    check(adv == (
        S("Adversarial"),
        (S("FnOnlyEta"), S("Checked"), (S("Rejected"), S("not-convertible"))),
        (S("PairOnlyEta"), S("Checked"), (S("Rejected"), S("not-convertible"))),
        (S("BareLambdaRecheck"), S("Equal"), (S("Bound"), 0)),
        (S("BadJMotive"), (S("Rejected"), S("motive"))),
        (S("BadJBase"), (S("Rejected"), S("type-mismatch"))),
        (S("OpaqueStaysNeutral"), (S("Leaf"), S("J")), S("True")),
        (S("ModuleRecheck"), (S("Normal"), S("Nat"), two), S("Replayed"), S("ChangedAnswer")),
    ), f"unexpected Adversarial result: {adv}")


def revision_program(count, shared):
    """Same questions, two immutable signatures, all judgment rows retained."""
    inputs = []
    x = "zero"
    for _ in range(count):
        inputs.append(f"(type:normal (Ref bump {x}))")
        x = f"(succ {x})"
    source = example_header() + f"""
!(import-as! &self mathematics math)
!(bind! &original (math:freeze))
!(bind! &questions (quote ({" ".join(inputs)})))
"""
    if shared:
        source += """!(bind! &saved (let $review (math:reviewer &original)
   (map-atom &questions $q (App $review $q))))
"""
    else:
        source += "!(bind! &saved (map-atom &questions $q (math:review &original $q)))\n"
    source += """
!(remove-atom &self (quote (: bump (Definition (Pi n Nat Nat) (fn n (succ n))))))
(: bump (Definition (Pi n Nat Nat) (fn n (succ (succ zero)))))
!(bind! &replacement (math:freeze))
"""
    if shared:
        return source + "!(math:carry-all &original &replacement &saved)\n"
    return source + "!(map-atom &saved $r (math:carry &original &replacement $r))\n"


def compare_revision(binary, count):
    programs = [revision_program(count, shared) for shared in (False, True)]
    separate, shared = (run(binary, src) for src in programs)
    check(separate == shared and len(shared) == 1, (separate, shared))
    records = parse_row(shared[0])
    check(len(records) == count, records)
    for i, (tag, key, goal, ans) in enumerate(records):
        check(tag == S("Judged") and key == records[0][1] and goal[0] == S("type:equal"), goal)
        want = ((S("Equal"), S("Nat")) if i == 1 else
                (S("Rejected"), S("not-convertible"), goal))
        check(ans == want, (i, ans, want))
    return programs, shared


def revision_cost(binary, runs):
    print("Record revision: count / separate or shared / instructions / peak KiB")
    for count in (1, 5, 16):
        programs, expected = compare_revision(binary, count)
        for label, src in zip(("separate", "shared"), programs, strict=True):
            ins, peak, _ = measure_cmd(
                [str(binary), "--quiet", "--lang", "relay", "-e", src], runs, expected)
            print(count, label, ins, peak)


def run_comparison(binary, runs):
    header = example_header()
    eta_ty = "(Pi s (Ref Profile) (Pi r (Record s) (Record (Ref eta-profile s))))"
    open_ty = "(Pi f (Pi k Nat Nat) (Pi n Nat (Pi r (Record (Pair f (Ref plus n zero))) (Record (Pair f n)))))"
    abs_ty = "(Pi s1 (Ref Profile) (Pi s2 (Ref Profile) (Pi eq (Id (Ref Profile) s1 s2) (Pi r (Record s1) (Record s2)))))"

    cases = [
        ("direct_eta_recheck",
         "(fn s (Ref Profile) (fn r (Record s) r))",
         f"(recheck-at (quote (fn s (Ref Profile) (fn r (Record s) r))) (quote {eta_ty}))",
         ["[Preserved]"]),
        ("j_on_refl_eta_recheck",
         "(fn s (Ref Profile) (fn r (Record s) (Ref transport (fn u (Record u)) s (Ref eta-profile s) (Refl s) r)))",
         f"(recheck-at (quote (fn s (Ref Profile) (fn r (Record s) (Ref transport (fn u (Record u)) s (Ref eta-profile s) (Refl s) r)))) (quote {eta_ty}))",
         ["[Preserved]"]),
        ("abstract_j_recheck",
         "(fn s1 (Ref Profile) (fn s2 (Ref Profile) (fn eq (Id (Ref Profile) s1 s2) (fn r (Record s1) (Ref transport (fn u (Record u)) s1 s2 eq r)))))",
         f"(recheck-at (quote (fn s1 (Ref Profile) (fn s2 (Ref Profile) (fn eq (Id (Ref Profile) s1 s2) (fn r (Record s1) (Ref transport (fn u (Record u)) s1 s2 eq r)))))) (quote {abs_ty}))",
         ["[Preserved]"]),
        ("open_plus_zero_j_recheck",
         "(fn f (Pi k Nat Nat) (fn n Nat (fn r (Record (Pair f (Ref plus n zero))) (Ref transport (fn u (Record u)) (Pair f (Ref plus n zero)) (Pair f n) (Ref pair-path f n) r))))",
         f"(recheck-at (quote (fn f (Pi k Nat Nat) (fn n Nat (fn r (Record (Pair f (Ref plus n zero))) (Ref transport (fn u (Record u)) (Pair f (Ref plus n zero)) (Pair f n) (Ref pair-path f n) r))))) (quote {open_ty}))",
         ["[Preserved]"]),
        ("quoted_eta_code_diff",
         "(quote (fn s (Ref Profile) (Pair (fn n Nat (App (Fst s) n)) (Snd s))))",
         "(verdict (type:equal (Code (Pi s (Ref Profile) (Ref Profile))) (quote (fn s (Ref Profile) s)) (quote (fn s (Ref Profile) (Pair (fn n Nat (App (Fst s) n)) (Snd s))))))",
         ["[Rejected]"]),
    ]

    # Measure shared header admission baseline with a trivial type judgment
    # (declaration admission is lazy on the first type:* query).
    base_src = header + "\n!(car-atom (type:check zero Nat))\n"
    base_ins, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e", base_src],
        runs,
        expected_lines=["[Checked]"],
    )

    print(f"\n=== SOURCE SIZE & INSTRUCTION COMPARISON (median of {runs} runs; header admit={base_ins/1e6:.2f}M) ===")
    print(f"  {'case':26s} {'term_B':>7s} {'query_B':>8s} {'total(M)':>9s} {'delta(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for label, term_src, query_expr, expected in cases:
        full_src = header + f"\n!(car-atom {query_expr})\n"
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e", full_src],
            runs,
            expected_lines=expected,
        )
        print(f"  {label:26s} {len(term_src.encode()):7d} {len(query_expr.encode()):8d} "
              f"{ins/1e6:9.2f} {(ins-base_ins)/1e6:+9.2f} {rss/1024:9.1f} {dt:6.3f}")

    conv_lines = run(binary, CONVERSION)
    check(len(conv_lines) == 7 and conv_lines[:3] == ["[Preserved]"] * 3,
          f"unexpected conversion.metta output: {conv_lines}")
    ex_lines = run(binary, EXAMPLE)
    check(len(ex_lines) == 5, f"unexpected transported_records.metta output: {ex_lines}")

    print("\n=== FILE-LEVEL COMPARISON ===")
    print(f"  {'file':30s} {'lines':>6s} {'bytes':>7s} {'ins(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for path, expected in ((CONVERSION, conv_lines), (EXAMPLE, ex_lines)):
        text = path.read_text()
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", str(path)],
            runs,
            expected_lines=expected,
        )
        print(f"  {path.name:30s} {len(text.splitlines()):6d} {len(text.encode()):7d} "
              f"{ins/1e6:9.2f} {rss/1024:9.1f} {dt:6.3f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true",
                        help="also run perf/time source-size and instruction comparisons")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    verify_example(binary)
    verify_adversarial(binary)
    verify_carry(binary)
    compare_revision(binary, 5)
    print("PASS: transported records, eta, J, quoting, proof extraction and revision")
    if args.bench:
        run_comparison(binary, args.runs)
        revision_cost(binary, args.runs)


if __name__ == "__main__":
    main()
