"""Verify examples/relay/reordered_folds.metta: independent indexed families across reordered revisions."""
import argparse
from pathlib import Path
from check_principles import expected
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/reordered_folds.metta"
CARRIED = (S("Carried"),) + (S("True"),) * 4


def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def contains(expr, target):
    if expr == target:
        return True
    return isinstance(expr, tuple) and any(contains(part, target) for part in expr)


def contains_unquoted(expr, target):
    if expr == target:
        return True
    if not isinstance(expr, tuple) or (expr and expr[0] == S("quote")):
        return False
    return any(contains_unquoted(part, target) for part in expr)


def find_prefix(expr, prefix):
    if isinstance(expr, tuple) and expr[:len(prefix)] == prefix:
        return expr
    if isinstance(expr, tuple):
        for part in expr:
            hit = find_prefix(part, prefix)
            if hit is not None:
                return hit
    return None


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

    binds = {}
    for f in header_forms:
        if isinstance(f, tuple) and len(f) == 3 and f[0] == S("bind!") and isinstance(f[1], S):
            name = f[1].text
            check(name not in binds, f"duplicate bind! {name}")
            binds[name] = f[2]
    needed = {"&tape-rec", "&gate-rec", "&init-v1", "&init-v2", "&spare-rec",
              "&v1", "&with-spare", "&reordered", "&changed", "&theorem"}
    check(needed <= set(binds), f"missing header bindings: {sorted(needed - set(binds))}")

    # 1. Exact independent family and transparent Definition records.
    exp_tape, = parse_sexprs("""(quote (Record (: Tape (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
      (Constructors
        (tnil (Pi A (Sort 0) (Tape A zero)))
        (tcons (Pi A (Sort 0) (Pi n Nat (Pi hd A (Pi tl (Tape A n) (Tape A (succ n))))))))))))""")
    exp_gate, = parse_sexprs("""(quote (Record (: Gate (Inductive 0 (Pi w (Id (Sort 1) Nat Nat) (Sort 2))
      (Constructors
        (halt (Pi w (Id (Sort 1) Nat Nat) (Pi out Nat (Gate w))))
        (ask (Pi w (Id (Sort 1) Nat Nat) (Pi key Nat (Pi next (Pi k Nat (Gate w)) (Gate w))))))))))""")
    exp_i1, = parse_sexprs("(quote (Record (: init (Definition Nat zero))))")
    exp_i2, = parse_sexprs("(quote (Record (: init (Definition Nat (succ zero)))))")
    exp_sp, = parse_sexprs("(quote (Record (: spare (Definition Nat (succ (succ zero))))))")
    check(binds["&tape-rec"] == exp_tape, "unexpected &tape-rec shape")
    check(binds["&gate-rec"] == exp_gate, "unexpected &gate-rec shape")
    check(binds["&init-v1"] == exp_i1 and binds["&init-v2"] == exp_i2 and binds["&spare-rec"] == exp_sp,
          "unexpected init/spare transparent Definitions")

    # 2. Exact revision layouts (reordered blocks + inserted spare, unchanged per-family recs).
    check(binds["&v1"] == (S("module:install"), (S("Source"), S("&tape-rec"), S("&gate-rec"), S("&init-v1"))),
          f"bad &v1: {binds['&v1']!r}")
    check(binds["&with-spare"] == (S("module:install"), (S("Source"), S("&spare-rec"), S("&tape-rec"), S("&gate-rec"), S("&init-v1"))),
          f"bad &with-spare: {binds['&with-spare']!r}")
    check(binds["&reordered"] == (S("module:install"), (S("Source"), S("&spare-rec"), S("&gate-rec"), S("&init-v1"), S("&tape-rec"))),
          f"bad &reordered: {binds['&reordered']!r}")
    check(binds["&changed"] == (S("module:install"), (S("Source"), S("&tape-rec"), S("&gate-rec"), S("&init-v2"))),
          f"bad &changed: {binds['&changed']!r}")

    # 3. Strict &theorem structure: p : Id (Sort 0) Nat Nat, HO step, open x, nested Tape + Gate + init.
    thm = binds["&theorem"]
    check(isinstance(thm, tuple) and len(thm) == 2 and thm[0] == S("quote")
          and isinstance(thm[1], tuple) and len(thm[1]) == 3 and thm[1][0] == S("Has"), "bad &theorem")
    _, term, ty = thm[1]
    t_bs, t_body = peel_binders(term, "fn")
    y_bs, y_body = peel_binders(ty, "Pi")
    exp_bs, = parse_sexprs("((p (Id (Sort 0) Nat Nat)) (step (Pi v Nat (Pi acc Nat Nat))) (x Nat))")
    check(t_bs == y_bs == [(b[0].text, b[1]) for b in exp_bs], f"bad &theorem binders: {t_bs}")
    check(isinstance(t_body, tuple) and len(t_body) == 2 and t_body[0] == S("Refl")
          and isinstance(y_body, tuple) and len(y_body) == 4 and y_body[:2] == (S("Id"), S("Nat")), "bad &theorem Id")
    lhs, rhs = y_body[2], y_body[3]
    exp_rhs, = parse_sexprs("(App (App step (succ (succ x))) (App (App step x) zero))")
    check(rhs == t_body[1] == exp_rhs and lhs != rhs, f"&theorem RHS mismatch: {rhs!r}")
    check(isinstance(lhs, tuple) and len(lhs) == 7 and lhs[:2] == (S("IndG"), S("Tape")), "LHS must be IndG Tape")
    tape_cases, tape_subj = lhs[4], lhs[6]
    check(contains(tape_cases, (S("Ref"), S("init"))) and contains(tape_cases, S("step"))
          and contains(tape_cases, S("ih")) and contains(tape_cases, S("hd")), "Tape fold must use init, step, hd, ih")
    gate_ind = find_prefix(tape_subj, (S("IndG"), S("Gate")))
    check(gate_ind is not None and len(gate_ind) == 7 and gate_ind[5] == (S("Indices"), S("p"))
          and contains(gate_ind[4], S("ih")) and contains(gate_ind[4], S("key"))
          and find_prefix(gate_ind[6], (S("ask"), S("p"), S("x"))) is not None
          and contains(gate_ind[6], S("halt")), "Gate fold must dispatch via ask p x with ih/key and halt")

    # One reviewed article, sent to each target by the same closure.
    carrier, = parse_sexprs("(interface:carrier &v1 &theorem &tr-v1 5000000)")
    for req in (S("check-in"), S("interface:translate-one"), S("summarize-route"),
                S("summarize-carry"), S("math:review"), carrier,
                *((S("App"), S("$send"), S(target)) for target in ("&with-spare", "&reordered", "&changed"))):
        check(any(contains_unquoted(sf, req) for sf in summary_forms), f"summary missing real call {req!r}")



def verify_example(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 3, f"expected 3 summary rows, got {len(rows)}: {rows}")
    native_row, trans_row, carry_row = rows

    four = (S("succ"), (S("succ"), (S("succ"), (S("succ"), S("zero")))))
    check(native_row == (
        S("NativeChecks"),
        (S("V1"), S("Checked")),
        (S("WithSpare"), S("Checked")),
        (S("Reordered"), S("Checked")),
        (S("Changed"), (S("Rejected"), S("endpoints"))),
    ), f"unexpected NativeChecks: {native_row}")

    check(trans_row[0] == S("TranslationChecks") and len(trans_row) == 6, f"bad TranslationChecks: {trans_row}")
    v1_tag, v1_res = trans_row[1]
    re_tag, re_res = trans_row[2]
    check(v1_tag == S("V1") and re_tag == S("Reordered"), trans_row)
    check(trans_row[3] == (S("SameDst"), S("True")), f"reordered translation must produce same dst: {trans_row[3]}")
    check(trans_row[4] == (S("Changed"), S("SourceRefused")), f"changed translation must refuse: {trans_row[4]}")
    check(trans_row[5] == (S("ConcreteEval"), (S("Refl"), four)), f"unexpected ConcreteEval: {trans_row[5]}")

    elim_gate = (S("Eliminate"), S("Gate"), (S("halt"), S("ask")))
    elim_tape = (S("Eliminate"), S("Tape"), (S("tnil"), S("tcons")))
    expected_v1_slots = (S("Tape"), S("tnil"), S("tcons"), S("Gate"), S("halt"), S("ask"), S("init"), elim_gate, elim_tape)
    expected_re_slots = (S("Gate"), S("halt"), S("ask"), S("init"), S("Tape"), S("tnil"), S("tcons"), elim_gate, elim_tape)

    for label, res, exp_slots in (("V1", v1_res, expected_v1_slots), ("Reordered", re_res, expected_re_slots)):
        check(isinstance(res, tuple) and len(res) == 4 and res[:3] == (S("Ok"), S("True"), S("True"))
              and res[3] == exp_slots, f"{label} translation/slots mismatch: {res}")

    check(carry_row == (S("CarryChecks"), (S("CarrySpare"), CARRIED),
                        (S("CarryReordered"), CARRIED), (S("CarryChanged"), S("SourceRefused"))), carry_row)


def verify_controls(binary):
    probe = example_parts()[0] + """
!(bind! &init-op (quote (Record (: init (Opaque Nat zero)))))
!(bind! &m-init-op (module:install (Source &tape-rec &gate-rec &init-op)))
!(bind! &m-no-tape (module:install (Source &gate-rec &init-v1)))
!(bind! &m-no-gate (module:install (Source &tape-rec &init-v1)))
!(bind! &thm-swapped (quote (Has
  (fn p (Id (Sort 0) Nat Nat) (fn step (Pi v Nat (Pi acc Nat Nat)) (fn x Nat
    (Refl (App (App step x) (App (App step (succ (succ x))) zero))))))
  (Pi p (Id (Sort 0) Nat Nat) (Pi step (Pi v Nat (Pi acc Nat Nat)) (Pi x Nat
    (Id Nat
      (IndG Tape (Params Nat) (fn k (fn t Nat))
        (Cases (Case tnil (Ref init))
               (Case tcons (fn k (fn hd (fn tl (fn ih (App (App step hd) ih)))))))
        (Indices (succ (succ zero)))
        (tcons Nat (succ zero)
          (IndG Gate (Params) (fn u (fn g Nat))
            (Cases (Case halt (fn u (fn out out)))
                   (Case ask (fn u (fn key (fn next (fn ih (succ (App ih key))))))))
            (Indices p)
            (ask p x (fn k Nat (halt p (succ k)))))
          (tcons Nat zero x (tnil Nat))))
      (App (App step x) (App (App step (succ (succ x))) zero)))))))))
!(bind! &thm-swap-cases (quote (Has
  (fn p (Id (Sort 0) Nat Nat) (fn step (Pi v Nat (Pi acc Nat Nat)) (fn x Nat
    (Refl (App (App step (succ (succ x))) (App (App step x) zero))))))
  (Pi p (Id (Sort 0) Nat Nat) (Pi step (Pi v Nat (Pi acc Nat Nat)) (Pi x Nat
    (Id Nat
      (IndG Tape (Params Nat) (fn k (fn t Nat))
        (Cases (Case tcons (fn k (fn hd (fn tl (fn ih (App (App step hd) ih))))))
               (Case tnil (Ref init)))
        (Indices (succ (succ zero)))
        (tcons Nat (succ zero)
          (IndG Gate (Params) (fn u (fn g Nat))
            (Cases (Case halt (fn u (fn out out)))
                   (Case ask (fn u (fn key (fn next (fn ih (succ (App ih key))))))))
            (Indices p)
            (ask p x (fn k Nat (halt p (succ k)))))
          (tcons Nat zero x (tnil Nat))))
      (App (App step (succ (succ x))) (App (App step x) zero)))))))))
!(let* (($t1 (interface:translate-one &v1 &theorem 5000000))
        ($tr (interface:translate-one &reordered &theorem 5000000))
        ((Translation $k1 $sl1 $s1 $d1 $a1) $t1)
        ($bad-slots (cons-atom (index-atom $sl1 1) (cons-atom (index-atom $sl1 0) (cdr-atom (cdr-atom $sl1)))))
        ((Has $st $sT) &thm-swapped)
        ((Judged $_sk $_sg $sr) (math:review &v1 (quote (type:check $st $sT)))))
   (Controls
     (InitOpaque (check-in &m-init-op))
     (DropTape (check-in &m-no-tape))
     (DropGate (check-in &m-no-gate))
     (SwappedOrder (verdict $sr))
     (CrossReplay (interface:replay &reordered &theorem $t1 5000000))
     (SwappedCasesCarry (interface:carry &v1 &reordered &thm-swap-cases $t1 5000000))
     (ForgedForwardSlot (interface:replay &v1 &theorem (Translation $k1 $bad-slots $s1 $d1 $a1) 5000000))
     (ReverseCarry (summarize-carry $tr &v1 (interface:carry &reordered &v1 &theorem $tr 5000000)))
     (Src $s1) (Dst $d1)))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    check(len(rows) == 1 and rows[0][0] == S("Controls") and len(rows[0]) == 11, f"bad Controls: {rows}")
    ctrl = rows[0]
    check(ctrl[:8] == (
        S("Controls"),
        (S("InitOpaque"), (S("Rejected"), S("endpoints"))),
        (S("DropTape"), (S("Residual"), S("unknown-family"))),
        (S("DropGate"), (S("Residual"), S("unknown-family"))),
        (S("SwappedOrder"), (S("Rejected"), S("endpoints"))),
        (S("CrossReplay"), S("ChangedSignature")),
        (S("SwappedCasesCarry"), (S("OriginRefused"), (S("Rejected"), S("source")))),
        (S("ForgedForwardSlot"), (S("Rejected"), S("source"))),
    ), f"unexpected Controls: {ctrl[:8]}")
    check(ctrl[8] == (S("ReverseCarry"), CARRIED), ctrl[8])
    (_, src), (_, dst) = ctrl[9:]
    check(src != dst and expected(src) == dst, (expected(src), dst))


def run_bench(binary, runs):
    """Charge installation and the first translation equally to every strategy."""
    setup = example_parts()[0] + """
!(bind! &old (interface:translate-one &v1 &theorem 5000000))
(= (observed $m $packet)
   (case $packet
     (((Translation $key $_slots $src $dst $_article)
        (let (Signature $fresh) (math:stamp $m)
          (Ok (== $fresh $key) (== $src &theorem) (== $dst (index-atom &old 4)))))
      ((SourceRefused $_why) SourceRefused)
      ($other $other))))
"""
    strategies = {
        "rediscover": "(interface:translate-one $m &theorem 5000000)",
        "repeat": "(interface:carry &v1 $m &theorem &old 5000000)",
        "pin": "(App $send $m)",
    }
    print("targets strategy instructions peak_KiB seconds")
    for targets in (["&reordered"], ["&with-spare", "&reordered", "&changed"]):
        expected_row = " ".join("SourceRefused" if m == "&changed" else "(Ok True True True)" for m in targets)
        for label, route in strategies.items():
            task = "(map-atom (" + " ".join(targets) + f") $m (observed $m {route}))"
            if label == "pin":
                task = f"(let (Ready $send) (interface:carrier &v1 &theorem &old 5000000) {task})"
            ins, rss, dt = measure_cmd(
                [str(binary), "--quiet", "--lang", "relay", "-e", setup + "!" + task],
                runs, [f"[({expected_row})]"])
            print(len(targets), label, int(ins), int(rss), f"{dt:.3f}", flush=True)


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
    print("PASS: reorder in both directions, exact path lifts, changed computation and invalid slot controls")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
