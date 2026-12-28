"""Verify examples/relay/path_consumers.metta, adversarial path laws, and optional route costs."""
import argparse
from pathlib import Path

from transport_support import ROOT, S, check, measure_cmd, parse_row, run

EXAMPLE = ROOT / "examples/relay/path_consumers.metta"
PATH_TRANSPORT = ROOT / "examples/relay/path_transport.metta"


def example_header():
    marker = "; 1. Both consumers share"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing section marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)[0]


def verify_example(binary):
    rows = run(binary, EXAMPLE)
    records = [parse_row(r) for r in rows]
    check(len(records) == 5, f"expected 5 summary rows, got {len(records)}: {records}")

    two = (S("succ"), (S("succ"), S("zero")))
    refl_nat = (S("Refl"), S("Nat"))
    refl_refl_nat = (S("Refl"), refl_nat)
    sealed_two = (S("seal"), S("Nat"), S("Nat"), refl_nat, two, refl_refl_nat)
    shared, agreement, executable, routes_refusals, generated = records

    check(generated == (S("Generated"), S("Checked"), S("Equal"),
                        (S("Rejected"), S("type-mismatch"))), generated)

    # 1. Shared p used as-is and widened via explicit J; neutral heads confirmed via scope:view.
    check(shared == (
        S("SharedProof"),
        (S("DirectHead"), (S("Leaf"), S("seal"))),
        (S("StagedHead"), (S("Leaf"), S("seal"))),
        (S("RetargetHead"), (S("Leaf"), S("J"))),
        (S("LoopConsumerHead"), (S("Leaf"), S("IndG"))),
    ), f"unexpected SharedProof row: {shared}")

    # 2. Definitional separation vs propositional agreement (both neutral J) on open p;
    #    definitional agreement on Refl Nat.
    check(agreement == (
        S("Agreement"),
        (S("OpenRoutesDef"), (S("Rejected"), S("not-convertible"))),
        (S("OpenRoutesProp"), (S("Leaf"), S("J"))),
        (S("OpenDirectAtStaged"), (S("Rejected"), S("type-mismatch"))),
        (S("OpenConsumersDef"), (S("Rejected"), S("not-convertible"))),
        (S("OpenConsumersProp"), (S("Leaf"), S("J"))),
        (S("ClosedRoutesDef"), S("Equal")),
        (S("ClosedConsumersDef"), S("Equal")),
    ), f"unexpected Agreement row: {agreement}")

    # 3. Executable live Ref calls and checked normal forms agree on concrete Refl Nat,
    #    including the exact coherence witness payload.
    check(executable == (
        S("Executable"),
        (S("LiveValues"), two, two, two),
        (S("MatchesNormal"), S("True"), S("True")),
        (S("LiveLoop"), refl_refl_nat),
        (S("LiveAgree"), (S("Refl"), sealed_two)),
    ), f"unexpected Executable row: {executable}")

    # 4. Library alignment (path:lift, path:route, path:cohere) and exact invalid-route refusals.
    check(routes_refusals == (
        S("RoutesAndRefusals"),
        (S("MatchesLift"), S("Equal")),
        (S("MatchesRoute"), S("Equal")),
        (S("MatchesCohere"), S("Equal")),
        (S("DownhillRoute"), (S("Rejected"), S("type-mismatch"))),
        (S("LowerStep"), (S("Rejected"), S("type-mismatch"))),
        (S("ExplicitLower"), (S("Rejected"), S("type-mismatch"))),
        (S("ReflBetweenRoutes"), (S("Rejected"), S("endpoints"))),
        (S("WrongEndpoint"), (S("Rejected"), S("type-mismatch"))),
    ), f"unexpected RoutesAndRefusals row: {routes_refusals}")


def verify_adversarial(binary):
    header = example_header()

    # Adversarial checks:
    # - Opaque small equality keeps retarget-staged / audit-val neutral and non-convertible
    #   to run-staged while consumers-agree still proves propositional equality (neutral J).
    # - Three-step route Sort 0 -> Sort 1 -> Sort 2 -> Sort 3 coheres with direct Sort 0 -> Sort 3
    #   and rejects a descending tail Sort 0 -> Sort 1 -> Sort 3 -> Sort 2 with type-mismatch.
    # - Reversed 2-cell coherence path is rejected by transport-audit.
    # - Target types of ExplicitLower and WrongEndpoint are independently well-formed (and
    #   WrongEndpoint's target is inhabited), proving those refusals are non-vacuous.
    # - Frozen mathematics:review/recheck validates the concrete retargeted audit value and
    #   rejects a forged receipt.
    adversarial = header + """
!(import-as! &self mathematics math)

(: opaque-p (Opaque (Id (Sort 0) Nat Nat) (Refl Nat)))

!(bind! &frozen (math:freeze))
!(bind! &receipt (math:review &frozen (quote (type:normal
   (Ref audit-val Nat Nat (Ref lift-staged Nat Nat (Refl Nat))
     (Ref retarget-staged Nat Nat (Refl Nat) (succ (succ zero))))))))

!(let* (($t-op-staged (quote (Audit Nat Nat (Ref lift-staged Nat Nat (Ref opaque-p)))))
        ($t-op-agree (quote (Id (Audit Nat Nat (Ref lift-staged Nat Nat (Ref opaque-p)))
                       (Ref retarget-staged Nat Nat (Ref opaque-p) (succ zero))
                       (Ref run-staged Nat Nat (Ref opaque-p) (succ zero)))))
        ((Preserved $v-op-ret) (recheck-at
           (quote (Ref retarget-staged Nat Nat (Ref opaque-p) (succ zero))) $t-op-staged))
        ((Preserved $v-op-val) (recheck-at
           (quote (Ref audit-val Nat Nat (Ref lift-staged Nat Nat (Ref opaque-p))
                    (Ref retarget-staged Nat Nat (Ref opaque-p) (succ zero))))
           (quote Nat)))
        ((Preserved $v-op-ag) (recheck-at
           (quote (Ref consumers-agree Nat Nat (Ref opaque-p) (succ zero))) $t-op-agree))
        ((Has $p03 $t03) (path:lift (quote (Sort 0)) (quote (Sort 3))))
        ((Has $r03 $_t) (path:route (quote (Sort 0)) (quote ((Sort 1) (Sort 2) (Sort 3)))))
        ((Has $c03 $tc03) (path:cohere (quote (Sort 0)) (quote (Sort 3)) $p03 $r03))
        ($bad-3 (path:route (quote (Sort 0)) (quote ((Sort 1) (Sort 3) (Sort 2)))))
        ((Judged $key $goal $ans) &receipt)
        ($ok-recheck (math:recheck &frozen &receipt))
        ($bad-recheck (math:recheck &frozen (Judged $key $goal forged))))
   (Adversarial
     (OpaqueRetargetHead (body-head (Contextual 0 $v-op-ret)))
     (OpaqueValHead (body-head (Contextual 0 $v-op-val)))
     (OpaqueDefEq (verdict (type:equal $t-op-staged
       (Ref retarget-staged Nat Nat (Ref opaque-p) (succ zero))
       (Ref run-staged Nat Nat (Ref opaque-p) (succ zero)))))
     (OpaquePropAgreeHead (body-head (Contextual 0 $v-op-ag)))
     (ThreeStepDiff (verdict (type:equal $t03 $p03 $r03)))
     (ThreeStepCohere (verdict (type:check $c03 $tc03)))
     (ThreeStepDownhill (verdict $bad-3))
     (ReversedCoherence (verdict (type:check
       (fn p (Id (Sort 0) Nat Nat) (fn n Nat
         (Ref transport-audit Nat Nat
           (Ref lift-staged Nat Nat p)
           (Ref lift-direct Nat Nat p)
           (Ref routes-agree Nat Nat p)
           (Ref run-staged Nat Nat p n))))
       (Pi p (Id (Sort 0) Nat Nat) (Pi n Nat (Audit Nat Nat (Ref lift-direct Nat Nat p)))))))
     (ExplicitLowerTargetWellTyped (type:infer
       (Pi x (Sort 0) (Pi y (Sort 0) (Pi p (Id (Sort 1) x y) (Id (Sort 0) x y))))))
     (WrongEndpointTargetInhabited (verdict (type:check
       (fn p (Id (Sort 0) Nat Bool) (Ref run-direct Nat Bool p zero))
       (Pi p (Id (Sort 0) Nat Bool) (Audit Nat Bool (Ref lift-direct Nat Bool p))))))
     (ModuleRecheck $ans $ok-recheck $bad-recheck)))
"""
    rows = [parse_row(r) for r in run(binary, adversarial)]
    check(len(rows) == 1, f"expected 1 Adversarial row, got {rows}")
    adv = rows[0]
    two = (S("succ"), (S("succ"), S("zero")))
    check(adv == (
        S("Adversarial"),
        (S("OpaqueRetargetHead"), (S("Leaf"), S("J"))),
        (S("OpaqueValHead"), (S("Leaf"), S("IndG"))),
        (S("OpaqueDefEq"), (S("Rejected"), S("not-convertible"))),
        (S("OpaquePropAgreeHead"), (S("Leaf"), S("J"))),
        (S("ThreeStepDiff"), (S("Rejected"), S("not-convertible"))),
        (S("ThreeStepCohere"), S("Checked")),
        (S("ThreeStepDownhill"), (S("Rejected"), S("type-mismatch"))),
        (S("ReversedCoherence"), (S("Rejected"), S("type-mismatch"))),
        (S("ExplicitLowerTargetWellTyped"), (S("Typed"), (S("Sort"), 2))),
        (S("WrongEndpointTargetInhabited"), S("Checked")),
        (S("ModuleRecheck"), (S("Normal"), S("Nat"), two), S("Replayed"), S("ChangedAnswer")),
    ), f"unexpected Adversarial result: {adv}")


def witness(binary):
    # The direct and staged routes on one fixed, opaque proof agree
    # by a path, not by conversion. Reversing the path changes its type.
    rows = run(binary, example_header() + """
(: opaque-p (Opaque (Id (Sort 0) Nat Nat) (Refl Nat)))
!(let* (($f (quote (fn B (Sort 0) (fn p (Id (Sort 0) Nat B)
            (Ref lift-direct Nat Nat (Ref opaque-p))))))
        ($g (quote (fn B (Sort 0) (fn p (Id (Sort 0) Nat B)
            (Ref lift-staged Nat Nat (Ref opaque-p))))))
        ($e (quote (Ref routes-agree Nat Nat (Ref opaque-p))))
        ((Has $t $T) (path:agree-by Nat $f $g $e)))
     (Base (path:agree Nat $f $g)
           (verdict (path:agree-by Nat $g $f $e))
           (verdict (type:check $t $T))
           (verdict (type:equal (Id (Id (Sort 2) Nat Nat)
                      (Ref lift-direct Nat Nat (Ref opaque-p))
                      (Ref lift-staged Nat Nat (Ref opaque-p)))
                    (App (App $t Nat) (Refl Nat)) $e))))
!(path:agree Nat zero zero)
""")
    check(rows == ["[(Base (Unresolved endpoints) (Rejected type-mismatch) Checked Equal)]",
                   "[ExpectedFamily]"], rows)


def run_comparison(binary, runs):
    header = example_header()
    t_direct = "(Pi p (Id (Sort 0) Nat Nat) (Pi n Nat (Audit Nat Nat (Ref lift-direct Nat Nat p))))"
    t_staged = "(Pi p (Id (Sort 0) Nat Nat) (Pi n Nat (Audit Nat Nat (Ref lift-staged Nat Nat p))))"
    t_agree = ("(Pi p (Id (Sort 0) Nat Nat) (Pi n Nat "
               "(Id (Audit Nat Nat (Ref lift-staged Nat Nat p)) "
               "(Ref retarget-staged Nat Nat p n) (Ref run-staged Nat Nat p n))))")

    cases = [
        ("direct_audit_recheck",
         "(fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref run-direct Nat Nat p n)))",
         f"(recheck-at (quote (fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref run-direct Nat Nat p n)))) (quote {t_direct}))",
         ["[Preserved]"], False),
        ("staged_audit_recheck",
         "(fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref run-staged Nat Nat p n)))",
         f"(recheck-at (quote (fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref run-staged Nat Nat p n)))) (quote {t_staged}))",
         ["[Preserved]"], False),
        ("retarget_staged_recheck",
         "(fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref retarget-staged Nat Nat p n)))",
         f"(recheck-at (quote (fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref retarget-staged Nat Nat p n)))) (quote {t_staged}))",
         ["[Preserved]"], False),
        ("consumers_agree_recheck",
         "(fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref consumers-agree Nat Nat p n)))",
         f"(recheck-at (quote (fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref consumers-agree Nat Nat p n)))) (quote {t_agree}))",
         ["[Preserved]"], False),
        ("concrete_retarget_exec",
         "(Ref audit-val Nat Nat (Ref lift-staged Nat Nat (Refl Nat)) (Ref retarget-staged Nat Nat (Refl Nat) (succ (succ zero))))",
         "(Ref audit-val Nat Nat (Ref lift-staged Nat Nat (Refl Nat)) (Ref retarget-staged Nat Nat (Refl Nat) (succ (succ zero))))",
         ["[(succ (succ zero))]"], True),
    ]

    # Warm declaration admission (lazy establish(), which includes consumers-agree)
    # in the baseline so per-case deltas reflect only the measured operation.
    base_src = header + "\n!(car-atom (type:check zero Nat))\n"
    base_ins, _, _ = measure_cmd(
        [str(binary), "--quiet", "--lang", "relay", "-e", base_src],
        runs,
        expected_lines=["[Checked]"],
    )

    print(f"\n=== ROUTE & CONSUMER COST COMPARISON (median of {runs} runs; header admit={base_ins/1e6:.2f}M) ===")
    print(f"  {'case':26s} {'call_B':>7s} {'norm_B':>7s} {'total(M)':>9s} {'delta(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for label, call_src, query_expr, expected, is_exec in cases:
        if is_exec:
            norm_out = run(binary, header + f"\n!{query_expr}\n")
            norm_bytes = len(norm_out[0][1:-1].encode())
            tail = f"\n!{query_expr}\n"
        else:
            norm_out = run(binary, header + f"\n!(let (Preserved $v) {query_expr} $v)\n")
            norm_bytes = len(norm_out[0][1:-1].encode())
            tail = f"\n!(car-atom {query_expr})\n"
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e", header + tail],
            runs,
            expected_lines=expected,
        )
        print(f"  {label:26s} {len(call_src.encode()):7d} {norm_bytes:7d} "
              f"{ins/1e6:9.2f} {(ins-base_ins)/1e6:+9.2f} {rss/1024:9.1f} {dt:6.3f}")

    pt_lines = run(binary, PATH_TRANSPORT)
    check(len(pt_lines) == 4, f"unexpected path_transport.metta output: {pt_lines}")
    ex_lines = run(binary, EXAMPLE)
    check(len(ex_lines) == 5, f"unexpected path_consumers.metta output: {ex_lines}")

    print("\n=== FILE-LEVEL COMPARISON ===")
    print(f"  {'file':26s} {'lines':>6s} {'bytes':>7s} {'ins(M)':>9s} {'RSS(MiB)':>9s} {'sec':>6s}")
    for path, expected in ((PATH_TRANSPORT, pt_lines), (EXAMPLE, ex_lines)):
        text = path.read_text()
        ins, rss, dt = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", str(path)],
            runs,
            expected_lines=expected,
        )
        print(f"  {path.name:26s} {len(text.splitlines()):6d} {len(text.encode()):7d} "
              f"{ins/1e6:9.2f} {rss/1024:9.1f} {dt:6.3f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true",
                        help="also run perf/time route and consumer cost comparisons")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    verify_example(binary)
    verify_adversarial(binary)
    witness(binary)
    print("PASS: path_consumers example, shared-p widening, route coherence, executable use & adversarial checks")
    if args.bench:
        run_comparison(binary, args.runs)


if __name__ == "__main__":
    main()
