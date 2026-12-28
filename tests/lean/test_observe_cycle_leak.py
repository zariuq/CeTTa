#!/usr/bin/env python3
"""Minimal positive cycle-leak regression for native/lean/lean_observe.c.

Constructs a small, valid Lean export whose ground observation legitimately
forms a cyclic suspension graph via memoized `shared()` closures retaining an
unmentioned local variable `#Y` while holding a heap-backed GMP `NUMBER` cell:

  #Y (READY) -> HEAD(Pair.mk, [n2 -> NUMBER(big), FUNCTION(lam, env=[#Y, #X])])
                                                                     ^
                                                                     |___ cycle

Reference-count teardown alone cannot reclaim `#Y`, so without the
`live_numbers` allocation-lifetime sweep in `lean_end_evaluation` the GMP limbs
owned by `NUMBER(big)` leak under ASan+LSan. This test verifies that the export
checks identically across serial, multi-threaded, and region modes and leaks
zero bytes when run against an ASan+LSan build.
"""
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from perf_ladder import NDJSONBuilder

BIG_NUM = (1 << 192) + 12345678901234567890123456789  # > 64 bits -> GMP heap limbs


def build_cycle_number_export(warmup_steps: int = 200) -> bytes:
    """Emit a self-contained valid Lean export triggering a retained NUMBER cycle."""
    b = NDJSONBuilder()
    b.add_eq()
    b.add_nat_like("Nat")

    u = b.lparam("u")
    l1 = b.lsucc(0)
    s1 = b.sort(l1)
    su = b.sort(u)
    nat = b.const("Nat")
    nat_zero = b.const("Nat.zero")
    nat_rec_1 = b.const("Nat.rec", [l1])
    eq_1 = b.const("Eq", [l1])
    refl_1 = b.const("Eq.refl", [l1])
    fn_ty = b.pi("z", nat, nat)

    # Inductive Pair : Type 0 | mk (fst : Nat) (snd : Nat -> Nat) : Pair
    pair = b.const("Pair")
    pair_mk = b.const("Pair.mk")
    mk_ty = b.pi("fst", nat, b.pi("snd", fn_ty, pair))
    motive_ty = b.pi("p", pair, su)
    minor_ty = b.pi(
        "fst", nat,
        b.pi("snd", fn_ty, b.app(b.bvar(2), b.apps(pair_mk, b.bvar(1), b.bvar(0)))),
    )
    rec_ty = b.pi(
        "motive", motive_ty,
        b.pi("mk", minor_ty, b.pi("t", pair, b.app(b.bvar(2), b.bvar(0)))),
        "implicit",
    )
    rec_rhs = b.lam(
        "motive", motive_ty,
        b.lam(
            "mk", minor_ty,
            b.lam("fst", nat, b.lam("snd", fn_ty, b.apps(b.bvar(2), b.bvar(1), b.bvar(0)))),
        ),
        "implicit",
    )
    b._emit({
        "inductive": {
            "ctors": [{
                "cidx": 0, "induct": b.name("Pair"), "isUnsafe": False,
                "levelParams": [], "name": b.name("Pair.mk"),
                "numFields": 2, "numParams": 0, "type": mk_ty,
            }],
            "recs": [{
                "all": [b.name("Pair")], "isUnsafe": False, "k": False,
                "levelParams": [b.name("u")], "name": b.name("Pair.rec"),
                "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 0,
                "rules": [{"ctor": b.name("Pair.mk"), "nfields": 2, "rhs": rec_rhs}],
                "type": rec_ty,
            }],
            "types": [{
                "all": [b.name("Pair")], "ctors": [b.name("Pair.mk")],
                "isRec": False, "isReflexive": False, "isUnsafe": False,
                "levelParams": [], "name": b.name("Pair"),
                "numIndices": 0, "numNested": 0, "numParams": 0, "type": s1,
            }],
        }
    })
    pair_rec_1 = b.const("Pair.rec", [l1])

    # def spin (n : Nat) (x : Nat) : Nat := Nat.rec (fun _ => Nat) x (fun _ ih => ih) n
    spin_ty = b.pi("n", nat, b.pi("x", nat, nat))
    spin_val = b.lam(
        "n", nat,
        b.lam(
            "x", nat,
            b.apps(
                nat_rec_1,
                b.lam("_", nat, nat),
                b.bvar(0),
                b.lam("_", nat, b.lam("ih", nat, b.bvar(0))),
                b.bvar(1),
            ),
        ),
    )
    b._emit({
        "def": {
            "all": [b.name("spin")], "hints": {"regular": 1},
            "levelParams": [], "name": b.name("spin"), "safety": "safe",
            "type": spin_ty, "value": spin_val,
        }
    })
    spin = b.const("spin")

    # def defaultPair : Pair := Pair.mk 0 (fun z => z)
    def_pair_val = b.apps(pair_mk, nat_zero, b.lam("z", nat, b.bvar(0)))
    b._emit({
        "def": {
            "all": [b.name("defaultPair")], "hints": {"regular": 1},
            "levelParams": [], "name": b.name("defaultPair"), "safety": "safe",
            "type": pair, "value": def_pair_val,
        }
    })
    default_pair = b.const("defaultPair")

    # def mk (x : Nat) (dummy : Pair) : Pair := Pair.mk BIG_NUM (fun z => x)
    # Inside mk: x is bvar(1), dummy is bvar(0). The lambda (fun z => bvar(2))
    # mentions only x, not dummy. When shared() caches this FUNCTION under
    # (lam, x), it retains the full lexical scope [dummy, x].
    big_lit = b.nat_val(BIG_NUM)
    mk_def_ty = b.pi("x", nat, b.pi("dummy", pair, pair))
    mk_def_val = b.lam(
        "x", nat,
        b.lam(
            "dummy", pair,
            b.apps(pair_mk, big_lit, b.lam("z", nat, b.bvar(2))),
        ),
    )
    b._emit({
        "def": {
            "all": [b.name("mk")], "hints": {"regular": 1},
            "levelParams": [], "name": b.name("mk"), "safety": "safe",
            "type": mk_def_ty, "value": mk_def_val,
        }
    })
    mk = b.const("mk")

    # def trigger (_u : Nat) : Nat :=
    #   Nat.rec (fun _ => Nat)
    #     (let x  : Nat  := 1 in
    #      let y  : Pair := mk x defaultPair in
    #      let p1 : Pair := mk x y in
    #      Pair.rec (fun _ => Nat) (fun _ _ =>
    #        Pair.rec (fun _ => Nat) (fun n2 _ => n2) y) p1)
    #     (fun _ _ => 0)
    #     (spin warmup_steps 0)
    inner_rec = b.apps(
        pair_rec_1,
        b.lam("_", pair, nat),
        b.lam("n2", nat, b.lam("f2", fn_ty, b.bvar(1))),
        b.bvar(3),
    )
    outer_rec = b.apps(
        pair_rec_1,
        b.lam("_", pair, nat),
        b.lam("n1", nat, b.lam("f1", fn_ty, inner_rec)),
        b.bvar(0),
    )
    zero_branch = b.let_e(
        "x", nat, b.nat_val(1),
        b.let_e(
            "y", pair, b.apps(mk, b.bvar(0), default_pair),
            b.let_e(
                "p1", pair, b.apps(mk, b.bvar(1), b.bvar(0)),
                outer_rec,
            ),
        ),
    )
    trigger_val = b.lam(
        "_u", nat,
        b.apps(
            nat_rec_1,
            b.lam("_", nat, nat),
            zero_branch,
            b.lam("_", nat, b.lam("_", nat, nat_zero)),
            b.apps(spin, b.nat_val(warmup_steps), nat_zero),
        ),
    )
    b._emit({
        "def": {
            "all": [b.name("trigger")], "hints": {"regular": 1},
            "levelParams": [], "name": b.name("trigger"), "safety": "safe",
            "type": b.pi("_u", nat, nat), "value": trigger_val,
        }
    })
    trigger = b.const("trigger")

    # theorem cycle_number_ok : Eq Nat (trigger 0) BIG_NUM := Eq.refl Nat BIG_NUM
    # tag(k, (trigger 0)) == L_APP opposite L_NAT -> enters lean_observe() directly.
    b._emit({
        "thm": {
            "all": [b.name("cycle_number_ok")], "levelParams": [],
            "name": b.name("cycle_number_ok"),
            "type": b.apps(eq_1, nat, b.app(trigger, nat_zero), big_lit),
            "value": b.apps(refl_1, nat, big_lit),
        }
    })
    return ("\n".join(b.lines) + "\n").encode()


def run_case(cetta: str, data: bytes, jobs: int = 1, detect_leaks: bool = True,
             env_extra=None):
    env = dict(os.environ)
    env.pop("CETTA_LEAN_THREADS", None)
    env.pop("CETTA_LEAN_REGION", None)
    env.pop("CETTA_TCALC_INDEX", None)
    if env_extra:
        env.update(env_extra)
    env["ASAN_OPTIONS"] = f"detect_leaks={'1' if detect_leaks else '0'}:halt_on_error=1"
    env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
    cmd = [cetta, "--lang", "lean", "--explain", "-j", str(jobs), "-"]
    return subprocess.run(cmd, input=data, capture_output=True, env=env, timeout=60)


def main():
    if len(sys.argv) < 2:
        print(f"usage: {sys.argv[0]} <cetta> [unpatched-asan-cetta]", file=sys.stderr)
        sys.exit(2)
    patched = sys.argv[1]
    unpatched = sys.argv[2] if len(sys.argv) > 2 else None
    data = build_cycle_number_export()

    if unpatched:
        p0 = run_case(unpatched, data, jobs=1, detect_leaks=True)
        out0 = (p0.stdout + p0.stderr).decode("utf-8", errors="replace")
        assert p0.returncode != 0 and "LeakSanitizer" in out0, (
            f"Expected unpatched ASan+LSan binary to leak on synthetic cycle test, "
            f"got rc={p0.returncode}\nstdout={p0.stdout[:400]}\nstderr={p0.stderr[:400]}"
        )
        print("CONFIRMED unpatched ASan+LSan leaks on minimal synthetic cycle export!", flush=True)

    ref = None
    configs = [(1, None), (2, None), (4, None), (1, {"CETTA_LEAN_REGION": "8"})]
    for j, env_extra in configs:
        p = run_case(patched, data, jobs=j, detect_leaks=True, env_extra=env_extra)
        assert p.returncode == 0 and not p.stderr, (
            f"Observer cycle test failed at (-j {j}, {env_extra}): rc={p.returncode}\n"
            f"stdout={p.stdout[:400]}\nstderr={p.stderr[:600]}"
        )
        expl = json.loads(p.stdout)
        assert expl["verdict"] == "accepted" and expl["checked"] == 8, expl
        if ref is None:
            ref = expl
        else:
            for k in ("verdict", "line", "checked", "decl_count", "root",
                      "root_type_hash", "root_proof_hash", "axioms"):
                assert expl[k] == ref[k], (j, env_extra, k, ref, expl)
    print(f"PASS: observer cycle lifetime regression (checked={ref['checked']}, -j 1/2/4 & region=8)", flush=True)


if __name__ == "__main__":
    main()
