#!/usr/bin/env python3
"""Tests for removing artificial work, recursion, and refusal-diagnosis limits
in CeTTa's native Lean 4 kernel.

Covers:
1. Unbounded default work (>100M steps accepted in both verdict and evidence
   modes; explicit --steps still terminates cleanly with rc=4 / "work").
2. Bounded shortcuts with complete ordinary-conversion fallback (non-brief
   LD_DEF congruence, projection same_receiver/selection, and saturated
   eliminator congruence on diverging/huge discarded arguments) in both
   verdict and evidence modes.
3. Zero state leak from cut trials (a cut trial on a >4096-step pair leaves
   no 'different', 'neutral', place-store, or diagnosis poison for subsequent
   comparisons in the same declaration).
4. BigInt overflow / unrepresentable powers and shifts fail cleanly as
   resource errors ("memory" / "literal exponent") instead of aborting.
"""
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from perf_ladder import NDJSONBuilder


def add_bool(b: NDJSONBuilder):
    u = b.lparam("u")
    s1 = b.sort(b.lsucc(0))
    su = b.sort(u)
    bl = b.const("Bool")
    bf = b.const("Bool.false")
    bt = b.const("Bool.true")
    mot = b.pi("t", bl, su)
    mf = b.app(b.bvar(0), bf)
    mt = b.app(b.bvar(1), bt)
    rec_ty = b.pi("motive", mot,
             b.pi("false", mf,
             b.pi("true", mt,
             b.pi("t", bl, b.app(b.bvar(3), b.bvar(0))))), "implicit")
    rhs_f = b.lam("motive", mot, b.lam("false", mf, b.lam("true", mt, b.bvar(1))), "implicit")
    rhs_t = b.lam("motive", mot, b.lam("false", mf, b.lam("true", mt, b.bvar(0))), "implicit")
    b._emit({"inductive": {
        "ctors": [
            {"cidx": 0, "induct": b.name("Bool"), "isUnsafe": False, "levelParams": [],
             "name": b.name("Bool.false"), "numFields": 0, "numParams": 0, "type": bl},
            {"cidx": 1, "induct": b.name("Bool"), "isUnsafe": False, "levelParams": [],
             "name": b.name("Bool.true"), "numFields": 0, "numParams": 0, "type": bl},
        ],
        "recs": [{
            "all": [b.name("Bool")], "isUnsafe": False, "k": False,
            "levelParams": [b.name("u")], "name": b.name("Bool.rec"),
            "numIndices": 0, "numMinors": 2, "numMotives": 1, "numParams": 0,
            "rules": [
                {"ctor": b.name("Bool.false"), "nfields": 0, "rhs": rhs_f},
                {"ctor": b.name("Bool.true"), "nfields": 0, "rhs": rhs_t},
            ],
            "type": rec_ty,
        }],
        "types": [{
            "all": [b.name("Bool")], "ctors": [b.name("Bool.false"), b.name("Bool.true")],
            "isRec": False, "isReflexive": False, "isUnsafe": False,
            "levelParams": [], "name": b.name("Bool"),
            "numIndices": 0, "numNested": 0, "numParams": 0, "type": s1,
        }],
    }})


def add_pair(b: NDJSONBuilder):
    u = b.lparam("u")
    s1 = b.sort(b.lsucc(0))
    su = b.sort(u)
    nat = b.const("Nat")
    pair = b.const("NatPair")
    mk = b.const("NatPair.mk")
    mk_ty = b.pi("a", nat, b.pi("b", nat, pair))
    mot = b.pi("p", pair, su)
    min_ty = b.pi("a", nat, b.pi("b", nat, b.app(b.bvar(2), b.apps(mk, b.bvar(1), b.bvar(0)))))
    rec_ty = b.pi("motive", mot, b.pi("mk", min_ty, b.pi("p", pair, b.app(b.bvar(2), b.bvar(0)))), "implicit")
    rhs = b.lam("motive", mot, b.lam("mk", min_ty,
          b.lam("a", nat, b.lam("b", nat, b.apps(b.bvar(2), b.bvar(1), b.bvar(0))))), "implicit")
    b._emit({"inductive": {
        "ctors": [{"cidx": 0, "induct": b.name("NatPair"), "isUnsafe": False, "levelParams": [],
                   "name": b.name("NatPair.mk"), "numFields": 2, "numParams": 0, "type": mk_ty}],
        "recs": [{"all": [b.name("NatPair")], "isUnsafe": False, "k": False,
                  "levelParams": [b.name("u")], "name": b.name("NatPair.rec"),
                  "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 0,
                  "rules": [{"ctor": b.name("NatPair.mk"), "nfields": 2, "rhs": rhs}],
                  "type": rec_ty}],
        "types": [{"all": [b.name("NatPair")], "ctors": [b.name("NatPair.mk")],
                   "isRec": False, "isReflexive": False, "isUnsafe": False,
                   "levelParams": [], "name": b.name("NatPair"),
                   "numIndices": 0, "numNested": 0, "numParams": 0, "type": s1}],
    }})


def add_helpers(b: NDJSONBuilder):
    b.add_eq()
    b.add_nat_like("Nat")
    add_bool(b)
    add_pair(b)
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    nat_rec_1 = b.const("Nat.rec", [l1])
    z = b.const("Nat.zero")
    s = b.const("Nat.succ")
    add_rhs = b.lam("x", nat, b.lam("y", nat,
        b.apps(nat_rec_1, b.lam("_", nat, nat), b.bvar(1),
               b.lam("_", nat, b.lam("ih", nat, b.app(s, b.bvar(0)))), b.bvar(0))))
    b._emit({"def": {
        "all": [b.name("Nat.add")], "hints": {"regular": 1},
        "levelParams": [], "name": b.name("Nat.add"), "safety": "safe",
        "type": b.pi("x", nat, b.pi("y", nat, nat)), "value": add_rhs,
    }})
    # tree (n : Nat) (s : Nat) : Nat
    # Distinct-argument binary tree recursion: 2^n nodes with O(n) stack and
    # O(n) live heap (~2.16 ticks/node; d=14 -> ~36k ticks, d=25 -> ~72M ticks).
    nat_add = b.const("Nat.add")
    fn_ty = b.pi("s", nat, nat)
    two_s = b.apps(nat_add, b.bvar(0), b.bvar(0))
    left = b.app(b.bvar(1), b.apps(nat_add, two_s, b.nat_val(1)))
    right = b.app(b.bvar(1), b.apps(nat_add, two_s, b.nat_val(2)))
    b._emit({"def": {
        "all": [b.name("tree")], "hints": {"regular": 3},
        "levelParams": [], "name": b.name("tree"), "safety": "safe",
        "type": b.pi("n", nat, fn_ty),
        "value": b.lam("n", nat,
            b.apps(nat_rec_1, b.lam("_", nat, fn_ty),
                   b.lam("s", nat, z),
                   b.lam("_", nat, b.lam("ih", fn_ty,
                       b.lam("s", nat, b.apps(nat_add, left, right)))),
                   b.bvar(0))),
    }})
    # Non-brief definition (regular height 5) that discards its argument.
    b._emit({"def": {
        "all": [b.name("discard")], "hints": {"regular": 5},
        "levelParams": [], "name": b.name("discard"), "safety": "safe",
        "type": b.pi("x", nat, nat),
        "value": b.lam("x", nat, b.let_e("y", nat, z, b.bvar(0))),
    }})
    # Two-step non-brief discarding chain: tests unfold-probe congruence bounding.
    b._emit({"def": {
        "all": [b.name("discard2")], "hints": {"regular": 6},
        "levelParams": [], "name": b.name("discard2"), "safety": "safe",
        "type": b.pi("x", nat, nat),
        "value": b.lam("x", nat, b.app(b.const("discard"), b.bvar(0))),
    }})
    # Non-brief definition returning NatPair.mk 0 x (for projection same_receiver).
    pair = b.const("NatPair")
    mk = b.const("NatPair.mk")
    b._emit({"def": {
        "all": [b.name("mkPair")], "hints": {"regular": 5},
        "levelParams": [], "name": b.name("mkPair"), "safety": "safe",
        "type": b.pi("x", nat, pair),
        "value": b.lam("x", nat, b.let_e("p", pair, b.apps(mk, z, b.bvar(0)), b.bvar(0))),
    }})


def proj(b: NDJSONBuilder, struct_name: str, idx: int, obj: int) -> int:
    sn = b.name(struct_name)
    return b._expr(("proj", sn, idx, obj), {"proj": {"idx": idx, "typeName": sn, "struct": obj}})


def add_thm(b: NDJSONBuilder, name: str, ty: int, val: int):
    b._emit({"thm": {
        "all": [b.name(name)], "levelParams": [], "name": b.name(name),
        "type": ty, "value": val,
    }})


def run_cetta(binary: str, ndjson: str, extra_args=(), timeout=120):
    cmd = [binary, "--lang", "lean", *extra_args, "-"]
    p = subprocess.run(cmd, input=ndjson.encode(), capture_output=True, timeout=timeout)
    return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")


def parse_work(stderr: str) -> int:
    m = re.search(r"\bwork=(\d+)", stderr)
    if m:
        return int(m.group(1))
    m = re.search(r"max_work=(\d+)", stderr)
    return int(m.group(1)) if m else 0


def test_shortcuts_and_no_poison(binary: str):
    """Shortcut trials cut cleanly and fall back to ordinary conversion without
    poisoning later comparisons in the same declaration (verdict + evidence)."""
    b = NDJSONBuilder()
    add_helpers(b)
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    pair = b.const("NatPair")
    eq1 = b.const("Eq", [l1])
    refl1 = b.const("Eq.refl", [l1])
    tree = b.const("tree")
    discard = b.const("discard")
    mkPair = b.const("mkPair")
    mk = b.const("NatPair.mk")
    bool_rec_1 = b.const("Bool.rec", [l1])
    bt = b.const("Bool.true")
    z = b.nat_val(0)
    one = b.nat_val(1)
    # Huge: 2^60 steps — any unbounded shortcut on this hangs forever.
    huge = b.apps(tree, b.nat_val(60), one)
    # Mid: ~36k ticks (> 4096 trial cap, ~20ms) — tests zero memo poisoning.
    mid = b.apps(tree, b.nat_val(14), one)

    # 1. Non-brief LD_DEF congruence shortcut on huge arg vs 0 (1-step & 2-step).
    add_thm(b, "shortcut_def",
            b.apps(eq1, nat, b.app(discard, huge), b.app(discard, z)),
            b.apps(refl1, nat, z))
    discard2 = b.const("discard2")
    add_thm(b, "shortcut_def_chain",
            b.apps(eq1, nat, b.app(discard2, huge), b.app(discard2, z)),
            b.apps(refl1, nat, z))
    # 2. L_PROJ same_receiver / selection shortcut on huge arg vs 0.
    p_huge = proj(b, "NatPair", 0, b.app(mkPair, huge))
    p_zero = proj(b, "NatPair", 0, b.app(mkPair, z))
    add_thm(b, "shortcut_proj",
            b.apps(eq1, nat, p_huge, p_zero),
            b.apps(refl1, nat, z))
    # 3. Saturated Bool.rec congruence shortcut when untaken branch is huge vs 1.
    br_huge = b.apps(bool_rec_1, b.lam("_", b.const("Bool"), nat), huge, z, bt)
    br_one = b.apps(bool_rec_1, b.lam("_", b.const("Bool"), nat), one, z, bt)
    add_thm(b, "shortcut_rec",
            b.apps(eq1, nat, br_huge, br_one),
            b.apps(refl1, nat, z))
    # 4. Condition (b) no-poisoning: arg 0 cuts `mid == 0` in trial, arg 1 needs `mid == 0`.
    lhs_ok = b.apps(mk, b.app(discard, mid), mid)
    rhs_ok = b.apps(mk, b.app(discard, z), z)
    add_thm(b, "no_poison_accept",
            b.apps(eq1, pair, lhs_ok, rhs_ok),
            b.apps(refl1, pair, rhs_ok))

    doc = "\n".join(b.lines) + "\n"
    for label, extra in [("verdict", ()), ("evidence", ("--explain",))]:
        rc, out, err = run_cetta(binary, doc, extra_args=extra, timeout=30)
        assert rc == 0, f"shortcuts+no_poison ({label}) failed: rc={rc} out={out[:200]} err={err[:200]}"
    print("PASS: shortcuts fallback + zero trial poison (verdict & evidence)", flush=True)

    # 5. Condition (b) refusal: cut trial in arg 0 must not confuse refusal of arg 1.
    lhs_bad = b.apps(mk, b.app(discard, huge), z)
    rhs_bad = b.apps(mk, b.app(discard, z), one)
    add_thm(b, "no_poison_refuse",
            b.apps(eq1, pair, lhs_bad, rhs_bad),
            b.apps(refl1, pair, rhs_bad))
    doc_bad = "\n".join(b.lines) + "\n"
    for label, extra in [("verdict", ()), ("evidence", ("--explain",))]:
        rc, out, err = run_cetta(binary, doc_bad, extra_args=extra, timeout=30)
        assert rc == 1, f"no_poison_refuse ({label}) expected rc=1, got rc={rc} err={err[:200]}"
    print("PASS: cut trial leaves refusal diagnosis clean (verdict & evidence)", flush=True)

    # 6. Explicit --steps N still ends cleanly with rc=4 and "work".
    rc, out, err = run_cetta(binary, doc, extra_args=("--steps", "10000"), timeout=30)
    assert rc == 4 and "work" in err, f"--steps 10000 expected rc=4/work, got rc={rc} err={err[:200]}"
    print("PASS: explicit --steps N still stops with rc=4 ('work')", flush=True)


def test_over_old_50m_cap(binary: str):
    """A genuine right proof needing >50M steps (~72M ticks) succeeds by default
    in both verdict and evidence modes, and fails with 'work' under --steps 50000000."""
    b = NDJSONBuilder()
    add_helpers(b)
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    eq1 = b.const("Eq", [l1])
    refl1 = b.const("Eq.refl", [l1])
    tree = b.const("tree")
    z = b.nat_val(0)
    one = b.nat_val(1)
    # 2^25 binary tree nodes => ~72M ticks in lean_observe (O(25) stack & RAM).
    big = b.apps(tree, b.nat_val(25), one)
    add_thm(b, "over_50m_steps",
            b.apps(eq1, nat, big, z),
            b.apps(refl1, nat, z))
    doc = "\n".join(b.lines) + "\n"

    # Under the old 50M cap, this proof fails with rc=4 ('work').
    rc, _, err = run_cetta(binary, doc, extra_args=("--steps", "50000000"), timeout=120)
    assert rc == 4 and "work" in err, f"--steps 50000000 expected rc=4/work, got rc={rc} err={err[:200]}"

    for label, extra in [
        ("verdict", ("--emit-runtime-stats",)),
        ("evidence", ("--explain", "--emit-runtime-stats")),
    ]:
        rc, out, err = run_cetta(binary, doc, extra_args=extra, timeout=180)
        assert rc == 0, f"over_50m_steps ({label}) failed: rc={rc} out={out[:200]} err={err[:300]}"
        w = parse_work(err)
        assert w > 50_000_000, f"over_50m_steps ({label}) work={w} did not exceed 50M (err={err[:300]})"
        print(f"PASS: over-50M-steps proof ({label}, work={w:,})", flush=True)


def test_bigint_overflow_clean(binary: str):
    """Unrepresentable powers/shifts fail cleanly as resource errors instead of aborting."""
    def make_pow_doc(exp_val: int) -> str:
        b = NDJSONBuilder()
        b.add_eq()
        b.add_nat_like("Nat")
        l1 = b.lsucc(0)
        nat = b.const("Nat")
        nat_rec_1 = b.const("Nat.rec", [l1])
        z = b.const("Nat.zero")
        s = b.const("Nat.succ")
        eq1 = b.const("Eq", [l1])
        refl1 = b.const("Eq.refl", [l1])
        # Nat.add, Nat.mul, Nat.pow (canonical recursive definitions so arithmetic is licensed)
        add_rhs = b.lam("x", nat, b.lam("y", nat,
            b.apps(nat_rec_1, b.lam("_", nat, nat), b.bvar(1),
                   b.lam("_", nat, b.lam("ih", nat, b.app(s, b.bvar(0)))), b.bvar(0))))
        b._emit({"def": {"all": [b.name("Nat.add")], "hints": {"regular": 1}, "levelParams": [],
                         "name": b.name("Nat.add"), "safety": "safe",
                         "type": b.pi("x", nat, b.pi("y", nat, nat)), "value": add_rhs}})
        mul_rhs = b.lam("x", nat, b.lam("y", nat,
            b.apps(nat_rec_1, b.lam("_", nat, nat), z,
                   b.lam("_", nat, b.lam("ih", nat, b.apps(b.const("Nat.add"), b.bvar(0), b.bvar(3)))), b.bvar(0))))
        b._emit({"def": {"all": [b.name("Nat.mul")], "hints": {"regular": 2}, "levelParams": [],
                         "name": b.name("Nat.mul"), "safety": "safe",
                         "type": b.pi("x", nat, b.pi("y", nat, nat)), "value": mul_rhs}})
        pow_rhs = b.lam("x", nat, b.lam("y", nat,
            b.apps(nat_rec_1, b.lam("_", nat, nat), b.app(s, z),
                   b.lam("_", nat, b.lam("ih", nat, b.apps(b.const("Nat.mul"), b.bvar(0), b.bvar(3)))), b.bvar(0))))
        b._emit({"def": {"all": [b.name("Nat.pow")], "hints": {"regular": 3}, "levelParams": [],
                         "name": b.name("Nat.pow"), "safety": "safe",
                         "type": b.pi("x", nat, b.pi("y", nat, nat)), "value": pow_rhs}})
        call = b.apps(b.const("Nat.pow"), b.nat_val(2), b.nat_val(exp_val))
        add_thm(b, "huge_pow",
                b.apps(eq1, nat, call, b.nat_val(1)),
                b.apps(refl1, nat, b.nat_val(1)))
        return "\n".join(b.lines) + "\n"

    # 2 ^ (2^40) == 1: exponent fits int64, result exceeds GMP mpz_t / RAM -> must not SIGABRT!
    rc, _, err = run_cetta(binary, make_pow_doc(1 << 40), timeout=30)
    assert rc == 4 and "memory" in err, f"2^(2^40) expected rc=4/memory, got rc={rc} err={err[:200]}"
    print("PASS: 2^(2^40) cleanly fails as rc=4 ('memory') without abort", flush=True)

    # 2 ^ (2^64) == 1: exponent exceeds 64 bits -> clean rc=4 ('literal exponent')!
    rc, _, err = run_cetta(binary, make_pow_doc(1 << 64), timeout=30)
    assert rc == 4 and "exponent" in err, f"2^(2^64) expected rc=4/exponent, got rc={rc} err={err[:200]}"
    print("PASS: 2^(2^64) cleanly fails as rc=4 ('literal exponent') without abort", flush=True)


def test_deep_diagnosis_beyond_32(binary: str):
    """Refusal diagnosis must not give up (decline) at depth > 32 in
    arrested_neutral or waits_for_stock."""
    b = NDJSONBuilder()
    b.add_eq()
    b.add_nat_like("Nat")
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    eq1 = b.const("Eq", [l1])
    refl1 = b.const("Eq.refl", [l1])
    # 80-deep saturated Nat.rec over rigid axiom `rigidA`: arrested_neutral and
    # waits_for_stock both walk through every major premise without a fixed cap.
    nat_rec_1 = b.const("Nat.rec", [l1])
    z = b.nat_val(0)
    b._emit({"opaque": {"all": [b.name("rigidA")], "isUnsafe": False, "levelParams": [],
                        "name": b.name("rigidA"), "type": nat, "value": b.const("Nat.zero")}})
    term = b.const("rigidA")
    motive = b.lam("_", nat, nat)
    step = b.lam("_", nat, b.lam("ih", nat, b.bvar(0)))
    for _ in range(80):
        term = b.apps(nat_rec_1, motive, z, step, term)
    # `term` is an 80-deep saturated Nat.rec on rigid axiom `rigidA`.
    # Comparing `term` against `0` must REFUSE (rc=1), never DECLINE (rc=2)!
    add_thm(b, "deep_neutral_refuse",
            b.apps(eq1, nat, term, z),
            b.apps(refl1, nat, z))
    doc = "\n".join(b.lines) + "\n"
    for label, extra in [("verdict", ()), ("evidence", ("--explain",))]:
        rc, _, err = run_cetta(binary, doc, extra_args=extra, timeout=60)
        assert rc == 1, f"deep_neutral_refuse ({label}) expected rc=1, got rc={rc} err={err[:200]}"
    print("PASS: 80-deep arrested_neutral/waits_for_stock refusal strictly returns rc=1 (verdict & evidence)", flush=True)


def run_cetta_stream(binary: str, gen_chunks, extra_args=(), timeout=180):
    cmd = [binary, "--lang", "lean", *extra_args, "-"]
    p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert p.stdin is not None
    try:
        for chunk in gen_chunks():
            p.stdin.write(chunk)
        p.stdin.close()
    except BrokenPipeError:
        pass
    out, err = p.communicate(timeout=timeout)
    return p.returncode, out.decode("utf-8", "replace"), err.decode("utf-8", "replace")


def test_multi_million_deep_term(binary: str):
    """A valid term nested >2,000,000 deep accepts cleanly, and the same term
    with one wrong leaf strictly returns rc=1 (refused), never rc=2 (declined)."""
    DEPTH = 2_200_000

    def make_stream(wrong_leaf: bool):
        def gen():
            b = NDJSONBuilder()
            b.add_nat_like("Nat")
            add_bool(b)
            nat = b.const("Nat")
            f_ty = b.pi("x", nat, nat)
            b._emit({"def": {"all": [b.name("idNat")], "hints": {"regular": 1}, "levelParams": [],
                             "name": b.name("idNat"), "safety": "safe",
                             "type": f_ty, "value": b.lam("x", nat, b.bvar(0))}})
            f_id = b.const("idNat")
            x_id = b.const("Nat.zero")
            y_id = b.const("Bool.true")
            deep_nm = b.name("deep")
            yield ("\n".join(b.lines) + "\n").encode()

            leaf = y_id if wrong_leaf else x_id
            first_id = b.next_e
            buf = [f'{{"ie":{first_id},"app":{{"fn":{f_id},"arg":{leaf}}}}}\n']
            CHUNK = 8192
            for eid in range(first_id + 1, first_id + DEPTH):
                buf.append(f'{{"ie":{eid},"app":{{"fn":{f_id},"arg":{eid - 1}}}}}\n')
                if len(buf) >= CHUNK:
                    yield "".join(buf).encode()
                    buf.clear()
            top = first_id + DEPTH - 1
            buf.append(
                f'{{"def":{{"all":[{deep_nm}],"hints":{{"regular":2}},"levelParams":[],'
                f'"name":{deep_nm},"safety":"safe","type":{nat},"value":{top}}}}}\n'
            )
            yield "".join(buf).encode()
        return gen

    rc, out, err = run_cetta_stream(binary, make_stream(wrong_leaf=False), timeout=180)
    assert rc == 0, f"deep valid ({DEPTH}) expected rc=0, got rc={rc} out={out[:200]} err={err[:200]}"
    print(f"PASS: valid {DEPTH:,}-deep term accepted (rc=0)", flush=True)

    rc, out, err = run_cetta_stream(binary, make_stream(wrong_leaf=True), timeout=180)
    assert rc == 1, f"deep wrong leaf ({DEPTH}) expected rc=1, got rc={rc} out={out[:200]} err={err[:200]}"
    print(f"PASS: {DEPTH:,}-deep term with wrong leaf strictly refused (rc=1)", flush=True)


def main():
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} CETTA_BINARY", file=sys.stderr)
        return 2
    binary = sys.argv[1]
    test_shortcuts_and_no_poison(binary)
    test_over_old_50m_cap(binary)
    test_bigint_overflow_clean(binary)
    test_deep_diagnosis_beyond_32(binary)
    test_multi_million_deep_term(binary)
    print("ALL NO-LIMITS TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
