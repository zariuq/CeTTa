"""Verify examples/relay/mixed_laws.metta: mixed computational vs type-only transparent definitions."""
import argparse
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/mixed_laws.metta"


def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def contains(expr, target):
    if expr == target:
        return True
    return isinstance(expr, tuple) and any(contains(part, target) for part in expr)


def has_transparent_decl(expr, name):
    if (isinstance(expr, tuple) and len(expr) == 2 and expr[0] == S("Record")
            and isinstance(expr[1], tuple) and len(expr[1]) == 3 and expr[1][:2] == (S(":"), S(name))
            and isinstance(expr[1][2], tuple) and expr[1][2][:1] == (S("Definition"),)):
        return True
    return isinstance(expr, tuple) and any(has_transparent_decl(part, name) for part in expr)


def peel_binders(expr, head):
    bs, cur = [], expr
    while isinstance(cur, tuple) and len(cur) == 4 and cur[0] == S(head) and isinstance(cur[1], S):
        bs.append((cur[1].text, cur[2]))
        cur = cur[3]
    return bs, cur


def verify_surface_contract():
    header_text, summary_text = example_parts()
    header_forms = parse_sexprs(header_text, source=f"{EXAMPLE}:header")
    summary_forms = parse_sexprs(summary_text, source=f"{EXAMPLE}:summary")

    # 1. Confirm make-mod declares all three symbols as transparent Definitions (never Opaque).
    make_defs = [f for f in header_forms if isinstance(f, tuple) and len(f) == 3 and f[0] == S("=")
                 and isinstance(f[1], tuple) and f[1][:1] == (S("make-mod"),)]
    check(len(make_defs) == 1, f"expected single make-mod definition, got {len(make_defs)}")
    body = make_defs[0][2]
    for name in ("bias", "shift", "policy"):
        check(has_transparent_decl(body, name), f"make-mod must declare {name} as transparent Definition")
    check(not contains(body, S("Opaque")), "make-mod must not use Opaque")

    # 2. Extract unique header bindings and verify revision deltas.
    binds = {}
    for f in header_forms:
        if isinstance(f, tuple) and len(f) == 3 and f[0] == S("bind!") and isinstance(f[1], S):
            name = f[1].text
            check(name not in binds, f"duplicate bind! {name}")
            binds[name] = f[2]
    check({"&v1", "&rev-type-only", "&rev-compute", "&theorem"} <= set(binds), f"missing bindings: {sorted(binds)}")
    v1_call, rt_call, rc_call = binds["&v1"], binds["&rev-type-only"], binds["&rev-compute"]
    for label, call in (("&v1", v1_call), ("&rev-type-only", rt_call), ("&rev-compute", rc_call)):
        check(isinstance(call, tuple) and len(call) == 3 and call[0] == S("make-mod"), f"bad {label}: {call!r}")
    check(v1_call[1] == rt_call[1] and v1_call[2] != rt_call[2], "&rev-type-only must change only policy body")
    check(v1_call[1] != rc_call[1] and v1_call[2] == rc_call[2], "&rev-compute must change only bias body")

    # 3. Verify &theorem is a non-tautological open higher-order Id computing (Ref shift n) while keeping (Ref policy).
    thm = binds["&theorem"]
    check(isinstance(thm, tuple) and len(thm) == 2 and thm[0] == S("quote")
          and isinstance(thm[1], tuple) and len(thm[1]) == 3 and thm[1][0] == S("Has"), "bad &theorem Has")
    _, term, ty = thm[1]
    t_bs, t_body = peel_binders(term, "fn")
    y_bs, y_body = peel_binders(ty, "Pi")
    check(t_bs == y_bs and len(t_bs) == 2 and t_bs[0] == ("n", S("Nat")) and t_bs[1][0] == "eval",
          f"&theorem binders mismatch: {t_bs}")
    check(isinstance(t_body, tuple) and len(t_body) == 2 and t_body[0] == S("Refl")
          and isinstance(y_body, tuple) and len(y_body) == 4 and y_body[:2] == (S("Id"), S("Nat")),
          f"&theorem must be Refl of (Id Nat lhs rhs): {t_body!r} : {y_body!r}")
    lhs, rhs = y_body[2], y_body[3]
    check(rhs == t_body[1] and lhs != rhs, "&theorem must be non-tautological (lhs != rhs == Refl arg)")
    check(contains(lhs, (S("Ref"), S("shift"), S("n"))) and contains(lhs, (S("Ref"), S("policy"))),
          f"&theorem LHS must compute (Ref shift n) and pass (Ref policy): {lhs!r}")
    check(contains(rhs, (S("succ"), S("n"))) and contains(rhs, (S("Ref"), S("policy")))
          and not contains(rhs, (S("Ref"), S("shift"), S("n"))),
          f"&theorem RHS must use (succ n) and (Ref policy) without (Ref shift n): {rhs!r}")

    # 4. Verify summary section actually runs the native, translation, and carry checks (no hardcoded rows).
    for req in ("check-in", "eval-in", "interface:translate-one", "summarize-route", "interface:carry", "summarize-carry"):
        check(any(contains(sf, S(req)) for sf in summary_forms), f"summary must invoke {req!r}")


def verify_example(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 3, f"expected 3 summary rows, got {len(rows)}: {rows}")
    native_row, trans_row, carry_row = rows

    one = (S("succ"), S("zero"))
    two = (S("succ"), one)
    check(native_row == (
        S("NativeChecks"),
        (S("V1"), S("Checked")),
        (S("RevTypeOnly"), S("Checked")),
        (S("RevCompute"), (S("Rejected"), S("endpoints"))),
        (S("EvalV1"), (S("Refl"), one)),
        (S("EvalRevTypeOnly"), (S("Refl"), two)),
    ), f"unexpected NativeChecks: {native_row}")

    check(trans_row[0] == S("TranslationChecks") and len(trans_row) == 4, f"bad TranslationChecks: {trans_row}")
    v1_tag, v1_res = trans_row[1]
    rt_tag, rt_res = trans_row[2]
    rc_tag, rc_res = trans_row[3]
    check(v1_tag == S("V1") and rt_tag == S("RevTypeOnly") and rc_tag == S("RevCompute"), trans_row)
    check(rc_res == S("SourceRefused"), f"RevCompute translation must be SourceRefused: {rc_res}")

    elim_key = (S("Eliminate"), S("Nat"), (S("zero"), S("succ")))
    for label, res in (("V1", v1_res), ("RevTypeOnly", rt_res)):
        check(isinstance(res, tuple) and len(res) == 4 and res[:3] == (S("Ok"), S("True"), S("True")),
              f"{label} translation failed: {res}")
        slot_pairs = res[3]
        check(isinstance(slot_pairs, tuple) and len(slot_pairs) == 4, f"{label}: expected 4 slots, got {slot_pairs}")
        slots = dict(slot_pairs)
        check(len(slots) == 4 and set(slots) == {S("bias"), S("shift"), S("policy"), elim_key},
              f"{label}: unexpected slot set {slot_pairs}")
        check(slots[S("bias")] == S("Visible") and slots[S("shift")] == S("Visible")
              and slots[elim_key] == S("Layout"), f"{label}: unexpected computational slots {slots}")
        check(slots[S("policy")] == S("Definition"),
              f"{label}: unexpected policy slot mode {slots[S('policy')]}")
    check(v1_res[3] == rt_res[3], f"V1 and RevTypeOnly must agree on exact slots: {v1_res[3]} vs {rt_res[3]}")

    check(carry_row[0] == S("CarryChecks") and len(carry_row) == 3, f"bad CarryChecks: {carry_row}")
    ct_tag, ct_res = carry_row[1]
    cc_tag, cc_res = carry_row[2]
    check(ct_tag == S("CarryTypeOnly") and cc_tag == S("CarryCompute") and cc_res == S("SourceRefused"), carry_row)

    check(ct_res == (S("Carried"), S("True"), S("True"), S("True"), S("True")),
          f"type-only policy slot must carry cleanly (SigChanged, SameArt, Unchanged, Replayed), got {ct_res}")


def verify_controls(binary):
    probe = example_parts()[0] + """
(= (make-raw $b $s $p) (module:install (quote (Source (Record $b) (Record $s) (Record $p)))))
!(bind! &b-def (quote (: bias (Definition Nat (succ zero)))))
!(bind! &s-def (quote (: shift (Definition (Pi n Nat Nat)
  (fn n (IndG Nat (Params) (fn k Nat)
    (Cases (Case zero n) (Case succ (fn k (fn ih (succ ih)))))
    (Indices) (Ref bias)))))))
!(bind! &p-def (quote (: policy (Definition (Pi k Nat Nat) (fn k k)))))
!(bind! &b-op (quote (: bias (Opaque Nat (succ zero)))))
!(bind! &s-op (quote (: shift (Opaque (Pi n Nat Nat)
  (fn n (IndG Nat (Params) (fn k Nat)
    (Cases (Case zero n) (Case succ (fn k (fn ih (succ ih)))))
    (Indices) (Ref bias)))))))
!(bind! &p-op1 (quote (: policy (Opaque (Pi k Nat Nat) (fn k k)))))
!(bind! &p-op2 (quote (: policy (Opaque (Pi k Nat Nat) (fn k (succ k))))))
!(bind! &p-bad (quote (: policy (Definition Nat zero))))

!(bind! &m-pol-op1 (make-raw &b-def &s-def &p-op1))
!(bind! &m-pol-op2 (make-raw &b-def &s-def &p-op2))
!(bind! &m-no-pol (module:install (quote (Source (Record &b-def) (Record &s-def)))))
!(let* (($t-v1 (interface:translate-one &v1 &theorem 3000000))
        ($t-op1 (interface:translate-one &m-pol-op1 &theorem 3000000)))
   (Controls
     (PolMissing (check-in &m-no-pol))
     (PolBadType (check-in (make-raw &b-def &s-def &p-bad)))
     (PolOpaque (check-in &m-pol-op1))
     (BiasOpaque (check-in (make-raw &b-op &s-def &p-def)))
     (ShiftOpaque (check-in (make-raw &b-def &s-op &p-def)))
     (OpaqueCarry (summarize-carry $t-op1 &m-pol-op2 (interface:carry &m-pol-op1 &m-pol-op2 &theorem $t-op1 3000000)))
     (CrossReplay (interface:replay &rev-type-only &theorem $t-v1 3000000))))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    check(rows == [(
        S("Controls"),
        (S("PolMissing"), (S("Residual"), S("unknown-definition"))),
        (S("PolBadType"), (S("Rejected"), S("type-mismatch"))),
        (S("PolOpaque"), S("Checked")),
        (S("BiasOpaque"), (S("Rejected"), S("endpoints"))),
        (S("ShiftOpaque"), (S("Rejected"), S("endpoints"))),
        (S("OpaqueCarry"), (S("Carried"), S("True"), S("True"), S("True"), S("True"))),
        (S("CrossReplay"), S("ChangedSignature")),
    )], f"unexpected Controls: {rows}")


def run_bench(binary, runs):
    ex_lines = run(binary, EXAMPLE)
    ins, rss, dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"  mixed_laws.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
          f"{ins/1e6:.2f}M ins | {rss/1024:.1f} MiB RSS | {dt:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    verify_surface_contract()
    verify_example(binary)
    verify_controls(binary)
    print("PASS: mixed laws, policy-independent proof, changed result and refused bias")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
