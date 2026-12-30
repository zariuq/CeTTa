#!/usr/bin/env python3
"""Positive and adversarial separating-pair soundness tests for native/lean/lean_observe.c.

Exercises:
- Positive: Quot.lift, Quot.ind, Quot.mk diagonal, inductive family diagonal,
  closure pointer reflexivity, and structural closure equality across distinct
  cells (verifying acceptance, explanation replay, and serial/parallel agreement).
- Negative separating pairs (every case must reject specifically on its target
  bad_* theorem with rc=1, never falsely passing on an earlier prelude error):
  A:  open local variables inside shared() closures
  B:  universe-polymorphic closures at distinct universe instantiations
  B2: universe-polymorphic inductive families at distinct universe instantiations
  C:  stuck axiom/opaque terms in closure environments
  D:  non-Prop axiom arguments must not be erased by proof-only mentions()
  F:  distinct closed Pi/Sort type arguments in shared() closures
  G2: open closures nested inside data constructor fields
  H:  locally-nameless let-bound observation mismatch (under outer lambda)
  I:  locally-nameless let-alias of open lambda variable must stay stuck
  J:  same_data(Nat.succ t, t) compaction must not free a borrowed slot or damage
      the observation freelist for subsequent computations in the same declaration
"""
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import inductive_blocks as blocks
from perf_ladder import NDJSONBuilder


def add_prelude(b: NDJSONBuilder):
    b.add_eq()
    b.add_nat_like("Nat")
    u = b.lparam("u")
    l1 = b.lsucc(0)
    s0 = b.sort(0)
    s1 = b.sort(l1)
    su = b.sort(u)
    nat = b.const("Nat")
    nat_rec_1 = b.const("Nat.rec", [l1])

    # spin (n : Nat) (x : Nat) : Nat — warms o->reductions past SMALL_EVALUATION=512
    b._emit({
        "def": {
            "all": [b.name("spin")], "hints": {"regular": 1},
            "levelParams": [], "name": b.name("spin"), "safety": "safe",
            "type": b.pi("n", nat, b.pi("x", nat, nat)),
            "value": b.lam("n", nat, b.lam("x", nat,
                b.apps(nat_rec_1, b.lam("_", nat, nat), b.bvar(0),
                       b.lam("_", nat, b.lam("ih", nat, b.bvar(0))), b.bvar(1)))),
        }
    })

    # Inductive Pair : Type 0 | mk (fst : Nat) (snd : Nat -> Nat) : Pair
    pair = b.const("Pair")
    pair_mk = b.const("Pair.mk")
    fn_ty = b.pi("z", nat, nat)
    mk_ty = b.pi("fst", nat, b.pi("snd", fn_ty, pair))
    motive_ty = b.pi("p", pair, su)
    minor_ty = b.pi("fst", nat, b.pi("snd", fn_ty, b.app(b.bvar(2), b.apps(pair_mk, b.bvar(1), b.bvar(0)))))
    rec_ty = b.pi("motive", motive_ty, b.pi("mk", minor_ty, b.pi("t", pair, b.app(b.bvar(2), b.bvar(0)))), "implicit")
    rec_rhs = b.lam("motive", motive_ty, b.lam("mk", minor_ty,
                b.lam("fst", nat, b.lam("snd", fn_ty, b.apps(b.bvar(2), b.bvar(1), b.bvar(0))))), "implicit")
    b._emit({"inductive": {
        "ctors": [{"cidx": 0, "induct": b.name("Pair"), "isUnsafe": False, "levelParams": [],
                   "name": b.name("Pair.mk"), "numFields": 2, "numParams": 0, "type": mk_ty}],
        "recs": [{"all": [b.name("Pair")], "isUnsafe": False, "k": False, "levelParams": [b.name("u")],
                  "name": b.name("Pair.rec"), "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 0,
                  "rules": [{"ctor": b.name("Pair.mk"), "nfields": 2, "rhs": rec_rhs}], "type": rec_ty}],
        "types": [{"all": [b.name("Pair")], "ctors": [b.name("Pair.mk")], "isRec": False, "isReflexive": False,
                   "isUnsafe": False, "levelParams": [], "name": b.name("Pair"), "numIndices": 0, "numNested": 0,
                   "numParams": 0, "type": s1}],
    }})

    # Inductive Box (n : Nat) : Type 0 | mk : Box n
    box = b.const("Box")
    box_mk = b.const("Box.mk")
    bmot = b.pi("t", b.app(box, b.bvar(0)), su)
    bmin = b.app(b.bvar(0), b.app(box_mk, b.bvar(1)))
    brec_ty = b.pi("n", nat, b.pi("motive", bmot, b.pi("mk", bmin,
                   b.pi("t", b.app(box, b.bvar(2)), b.app(b.bvar(2), b.bvar(0))))), "implicit")
    brec_rhs = b.lam("n", nat, b.lam("motive", bmot, b.lam("mk", bmin, b.bvar(0))), "implicit")
    b._emit({"inductive": {
        "ctors": [{"cidx": 0, "induct": b.name("Box"), "isUnsafe": False, "levelParams": [],
                   "name": b.name("Box.mk"), "numFields": 0, "numParams": 1,
                   "type": b.pi("n", nat, b.app(box, b.bvar(0)))}],
        "recs": [{"all": [b.name("Box")], "isUnsafe": False, "k": False, "levelParams": [b.name("u")],
                  "name": b.name("Box.rec"), "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 1,
                  "rules": [{"ctor": b.name("Box.mk"), "nfields": 0, "rhs": brec_rhs}], "type": brec_ty}],
        "types": [{"all": [b.name("Box")], "ctors": [b.name("Box.mk")], "isRec": False, "isReflexive": False,
                   "isUnsafe": False, "levelParams": [], "name": b.name("Box"), "numIndices": 0, "numNested": 0,
                   "numParams": 1, "type": b.pi("n", nat, s1)}],
    }})

    # Canonical Quot
    rel_ty = b.pi("x", b.bvar(0), b.pi("y", b.bvar(1), s0))
    q_ty = b.pi("α", su, b.pi("r", rel_ty, su), "implicit")
    b._emit({"quot": {"kind": "type", "levelParams": [b.name("u")], "name": b.name("Quot"), "type": q_ty}})


def warmed(b: NDJSONBuilder, expr: int) -> int:
    """Run spin 200 0 first so o->cache is enabled before expr evaluates."""
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    nat_rec_1 = b.const("Nat.rec", [l1])
    spin = b.const("spin")
    return b.apps(
        nat_rec_1,
        b.lam("_", nat, nat),
        expr,
        b.lam("_", nat, b.lam("_", nat, b.const("Nat.zero"))),
        b.apps(spin, b.nat_val(200), b.const("Nat.zero")),
    )


def eq_rec_diag(b: NDJSONBuilder, u_ty: int, ty: int, lhs: int, rhs: int, proof: int) -> int:
    """Eq.rec.{1, u_ty} ty lhs (fun _ _ => Nat) 0 rhs proof : Nat"""
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    eq_u = b.const("Eq", [u_ty])
    eq_rec = b.const("Eq.rec", [l1, u_ty])
    motive = b.lam("b", ty, b.lam("_", b.apps(eq_u, ty, lhs, b.bvar(0)), nat))
    return b.apps(eq_rec, ty, lhs, motive, b.const("Nat.zero"), rhs, proof)


def case_positive_quot_family_fn() -> bytes:
    b = NDJSONBuilder()
    add_prelude(b)
    l1 = b.lsucc(0)
    l2 = b.lsucc(l1)
    s1 = b.sort(l1)
    nat = b.const("Nat")
    eq_1 = b.const("Eq", [l1])
    eq_2 = b.const("Eq", [l2])
    refl_1 = b.const("Eq.refl", [l1])
    quot_t = b.const("Quot", [l1])
    quot_mk = b.const("Quot.mk", [l1])
    quot_lift = b.const("Quot.lift", [l1, l1])
    quot_ind = b.const("Quot.ind", [l1])
    spin = b.const("spin")
    rel = b.lam("_", nat, b.lam("_", nat, b.apps(eq_1, nat, b.const("Nat.zero"), b.const("Nat.zero"))))
    qnat = b.apps(quot_t, nat, rel)

    # 1. Quot.lift reduction
    qlift = b.apps(
        quot_lift, nat, rel, nat,
        b.lam("_", nat, b.nat_val(7)),
        b.lam("_", nat, b.lam("_", nat, b.lam("_", b.apps(eq_1, nat, b.const("Nat.zero"), b.const("Nat.zero")),
              b.apps(refl_1, nat, b.nat_val(7))))),
        b.apps(quot_mk, nat, rel, b.nat_val(42)),
    )
    b._emit({"thm": {
        "all": [b.name("pos_quot_lift")], "levelParams": [], "name": b.name("pos_quot_lift"),
        "type": b.apps(eq_1, nat, warmed(b, qlift), b.nat_val(7)),
        "value": b.apps(refl_1, nat, b.nat_val(7)),
    }})

    # 2. Quot.ind reduction (inside Eq.rec proof major)
    qind = b.apps(
        quot_ind, nat, rel,
        b.lam("_", qnat, b.apps(eq_1, nat, b.nat_val(0), b.nat_val(0))),
        b.lam("_", nat, b.apps(refl_1, nat, b.nat_val(0))),
        b.apps(quot_mk, nat, rel, b.nat_val(5)),
    )
    b._emit({"thm": {
        "all": [b.name("pos_quot_ind")], "levelParams": [], "name": b.name("pos_quot_ind"),
        "type": b.apps(eq_1, nat, warmed(b, eq_rec_diag(b, l1, nat, b.nat_val(0), b.nat_val(0), qind)), b.nat_val(0)),
        "value": b.apps(refl_1, nat, b.nat_val(0)),
    }})

    # 3. Quot.mk diagonal congruence
    qm0 = b.apps(quot_mk, nat, rel, b.apps(spin, b.nat_val(1), b.const("Nat.zero")))
    qm1 = b.apps(quot_mk, nat, rel, b.const("Nat.zero"))
    b._emit({"axiom": {
        "isUnsafe": False, "levelParams": [], "name": b.name("h_qmk"),
        "type": b.apps(eq_1, qnat, qm0, qm1),
    }})
    b._emit({"thm": {
        "all": [b.name("pos_quot_mk_diag")], "levelParams": [], "name": b.name("pos_quot_mk_diag"),
        "type": b.apps(eq_1, nat, warmed(b, eq_rec_diag(b, l1, qnat, qm0, qm1, b.const("h_qmk"))), b.nat_val(0)),
        "value": b.apps(refl_1, nat, b.nat_val(0)),
    }})

    # 4. LD_FAMILY diagonal congruence
    box = b.const("Box")
    b0 = b.app(box, b.apps(spin, b.nat_val(1), b.const("Nat.zero")))
    b1 = b.app(box, b.const("Nat.zero"))
    b._emit({"axiom": {
        "isUnsafe": False, "levelParams": [], "name": b.name("h_box"),
        "type": b.apps(eq_2, s1, b0, b1),
    }})
    b._emit({"thm": {
        "all": [b.name("pos_family_diag")], "levelParams": [], "name": b.name("pos_family_diag"),
        "type": b.apps(eq_1, nat, warmed(b, eq_rec_diag(b, l2, s1, b0, b1, b.const("h_box"))), b.nat_val(0)),
        "value": b.apps(refl_1, nat, b.nat_val(0)),
    }})

    # 5. FUNCTION pointer reflexivity + structural closure equality across distinct cells
    fn_ty = b.pi("z", nat, nat)
    b._emit({"def": {
        "all": [b.name("constF")], "hints": {"regular": 1}, "levelParams": [],
        "name": b.name("constF"), "safety": "safe",
        "type": b.pi("x", nat, fn_ty),
        "value": b.lam("x", nat, b.lam("z", nat, b.bvar(1))),
    }})
    constf = b.const("constF")
    cf0 = b.app(constf, b.apps(spin, b.nat_val(1), b.const("Nat.zero")))
    cf1 = b.app(constf, b.const("Nat.zero"))
    b._emit({"axiom": {
        "isUnsafe": False, "levelParams": [], "name": b.name("h_fn_struct"),
        "type": b.apps(eq_1, fn_ty, cf0, cf1),
    }})
    b._emit({"thm": {
        "all": [b.name("pos_fn_struct")], "levelParams": [], "name": b.name("pos_fn_struct"),
        "type": b.apps(eq_1, nat, warmed(b, eq_rec_diag(b, l1, fn_ty, cf0, cf1, b.const("h_fn_struct"))), b.nat_val(0)),
        "value": b.apps(refl_1, nat, b.nat_val(0)),
    }})

    # 6. Locally-nameless observation under outer lambda + nested let-chain:
    #    spin 500000 0 would blow up symbolic WHNF if place_observe_ctx skipped fvars.
    let_call = b.apps(spin, b.bvar(0), b.const("Nat.zero"))
    let_body = b.let_e("a", nat, b.nat_val(500000),
               b.let_e("b", nat, b.bvar(0),
                     b.apps(eq_1, nat, let_call, b.const("Nat.zero"))))
    let_val = b.let_e("a", nat, b.nat_val(500000),
              b.let_e("b", nat, b.bvar(0),
                    b.apps(refl_1, nat, b.const("Nat.zero"))))
    b._emit({"thm": {
        "all": [b.name("pos_ln_let_observe")], "levelParams": [], "name": b.name("pos_ln_let_observe"),
        "type": b.pi("c", nat, let_body),
        "value": b.lam("c", nat, let_val),
    }})
    return ("\n".join(b.lines) + "\n").encode()


def case_pair_A_open_fn() -> bytes:
    """Pair A: open vars a, b : Nat; mkF a vs mkF b must not alias in shared()."""
    b = NDJSONBuilder()
    add_prelude(b)
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    eq_1 = b.const("Eq", [l1])
    refl_1 = b.const("Eq.refl", [l1])
    fn_ty = b.pi("_", nat, nat)
    b._emit({"def": {
        "all": [b.name("mkF")], "hints": {"regular": 1}, "levelParams": [],
        "name": b.name("mkF"), "safety": "safe",
        "type": b.pi("x", nat, fn_ty),
        "value": b.lam("x", nat, b.lam("_", nat, b.bvar(1))),
    }})
    mkf = b.const("mkF")
    lhs = b.app(mkf, b.bvar(2))
    rhs = b.app(mkf, b.bvar(1))
    thm_ty = b.pi("a", nat, b.pi("b", nat,
             b.pi("h", b.apps(eq_1, fn_ty, b.app(mkf, b.bvar(1)), b.app(mkf, b.bvar(0))),
                  b.apps(eq_1, nat, warmed(b, eq_rec_diag(b, l1, fn_ty, lhs, rhs, b.bvar(0))), b.nat_val(0)))))
    thm_val = b.lam("a", nat, b.lam("b", nat,
              b.lam("h", b.apps(eq_1, fn_ty, b.app(mkf, b.bvar(1)), b.app(mkf, b.bvar(0))),
                    b.apps(refl_1, nat, b.nat_val(0)))))
    b._emit({"thm": {"all": [b.name("bad_A")], "levelParams": [], "name": b.name("bad_A"),
                     "type": thm_ty, "value": thm_val}})
    return ("\n".join(b.lines) + "\n").encode()


def case_pair_B_poly_fn() -> bytes:
    """Pair B: universe-polymorphic closure p.{0} vs p.{1} must not alias on any Lean version."""
    b = NDJSONBuilder()
    add_prelude(b)
    u = b.lparam("u")
    l1 = b.lsucc(0)
    s0 = b.sort(0)
    su = b.sort(u)
    nat = b.const("Nat")
    eq_1 = b.const("Eq", [l1])
    eq_su = b.const("Eq", [b.lsucc(u)])
    refl_1 = b.const("Eq.refl", [l1])
    fn_ty = b.pi("_", nat, s0)
    # def p.{u} : Nat -> Prop := fun _ => ∀ (α : Sort u), Eq.{u+1} (Sort u) α α
    b._emit({"def": {
        "all": [b.name("p")], "hints": {"regular": 1}, "levelParams": [b.name("u")],
        "name": b.name("p"), "safety": "safe", "type": fn_ty,
        "value": b.lam("_", nat, b.pi("α", su, b.apps(eq_su, su, b.bvar(0), b.bvar(0)))),
    }})
    p0 = b.const("p", [0])
    p1 = b.const("p", [l1])
    b._emit({"axiom": {
        "isUnsafe": False, "levelParams": [], "name": b.name("h_poly"),
        "type": b.apps(eq_1, fn_ty, p0, p1),
    }})
    b._emit({"thm": {
        "all": [b.name("bad_B")], "levelParams": [], "name": b.name("bad_B"),
        "type": b.apps(eq_1, nat, warmed(b, eq_rec_diag(b, l1, fn_ty, p0, p1, b.const("h_poly"))), b.nat_val(0)),
        "value": b.apps(refl_1, nat, b.nat_val(0)),
    }})
    return ("\n".join(b.lines) + "\n").encode()


def case_pair_B2_poly_family() -> bytes:
    """Pair B2: universe-polymorphic inductive family Wrap.{0} vs Wrap.{1} must not match in same_data."""
    b = NDJSONBuilder()
    add_prelude(b)
    u = b.lparam("u")
    v = b.lparam("v")
    l1 = b.lsucc(0)
    l2 = b.lsucc(l1)
    l3 = b.lsucc(l2)
    s0 = b.sort(0)
    s2 = b.sort(l2)
    su = b.sort(u)
    sv = b.sort(v)
    nat = b.const("Nat")
    eq_1 = b.const("Eq", [l1])
    eq_3 = b.const("Eq", [l3])
    refl_1 = b.const("Eq.refl", [l1])
    # Inductive Wrap.{u_1} : Prop | mk : Wrap  (large elim uses "u", matching add_eq convention)
    u1 = b.lparam("u_1")
    wrap_u = b.const("Wrap", [u1])
    wrap_mk = b.const("Wrap.mk", [u1])
    wmot = b.pi("t", wrap_u, su)
    wmin = b.app(b.bvar(0), wrap_mk)
    wrec_ty = b.pi("motive", wmot, b.pi("mk", wmin, b.pi("t", wrap_u, b.app(b.bvar(2), b.bvar(0)))), "implicit")
    wrec_rhs = b.lam("motive", wmot, b.lam("mk", wmin, b.bvar(0)), "implicit")
    b._emit({"inductive": {
        "ctors": [{"cidx": 0, "induct": b.name("Wrap"), "isUnsafe": False, "levelParams": [b.name("u_1")],
                   "name": b.name("Wrap.mk"), "numFields": 0, "numParams": 0, "type": wrap_u}],
        "recs": [{"all": [b.name("Wrap")], "isUnsafe": False, "k": True, "levelParams": [b.name("u"), b.name("u_1")],
                  "name": b.name("Wrap.rec"), "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 0,
                  "rules": [{"ctor": b.name("Wrap.mk"), "nfields": 0, "rhs": wrec_rhs}], "type": wrec_ty}],
        "types": [{"all": [b.name("Wrap")], "ctors": [b.name("Wrap.mk")], "isRec": False, "isReflexive": False,
                   "isUnsafe": False, "levelParams": [b.name("u_1")], "name": b.name("Wrap"),
                   "numIndices": 0, "numNested": 0, "numParams": 0, "type": s0}],
    }})
    w0 = b.const("Wrap", [0])
    w1 = b.const("Wrap", [l1])
    b._emit({"axiom": {
        "isUnsafe": False, "levelParams": [], "name": b.name("h_wrap"),
        "type": b.apps(eq_1, s0, w0, w1),
    }})
    b._emit({"thm": {
        "all": [b.name("bad_B2")], "levelParams": [], "name": b.name("bad_B2"),
        "type": b.apps(eq_1, nat, warmed(b, eq_rec_diag(b, l1, s0, w0, w1, b.const("h_wrap"))), b.nat_val(0)),
        "value": b.apps(refl_1, nat, b.nat_val(0)),
    }})
    return ("\n".join(b.lines) + "\n").encode()


def case_pair_C_stuck_env() -> bytes:
    """Pair C: distinct axiom constants passed to a shared closure must not alias."""
    b = NDJSONBuilder()
    add_prelude(b)
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    eq_1 = b.const("Eq", [l1])
    refl_1 = b.const("Eq.refl", [l1])
    fn_ty = b.pi("_", nat, nat)
    b._emit({"axiom": {"isUnsafe": False, "levelParams": [], "name": b.name("c1"), "type": nat}})
    b._emit({"axiom": {"isUnsafe": False, "levelParams": [], "name": b.name("c2"), "type": nat}})
    b._emit({"def": {
        "all": [b.name("mkC")], "hints": {"regular": 1}, "levelParams": [],
        "name": b.name("mkC"), "safety": "safe",
        "type": b.pi("x", nat, fn_ty),
        "value": b.lam("x", nat, b.lam("_", nat, b.bvar(1))),
    }})
    lhs = b.app(b.const("mkC"), b.const("c1"))
    rhs = b.app(b.const("mkC"), b.const("c2"))
    b._emit({"axiom": {"isUnsafe": False, "levelParams": [], "name": b.name("h_c"),
                       "type": b.apps(eq_1, fn_ty, lhs, rhs)}})
    b._emit({"thm": {
        "all": [b.name("bad_C")], "levelParams": [], "name": b.name("bad_C"),
        "type": b.apps(eq_1, nat, warmed(b, eq_rec_diag(b, l1, fn_ty, lhs, rhs, b.const("h_c"))), b.nat_val(0)),
        "value": b.apps(refl_1, nat, b.nat_val(0)),
    }})
    return ("\n".join(b.lines) + "\n").encode()


def case_pair_D_axiom_erasure() -> bytes:
    """Pair D: axiom ax : Nat -> Nat; def f x := fun _ => ax x; f 0 vs f 1 must not alias."""
    b = NDJSONBuilder()
    add_prelude(b)
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    eq_1 = b.const("Eq", [l1])
    refl_1 = b.const("Eq.refl", [l1])
    fn_ty = b.pi("_", nat, nat)
    b._emit({"axiom": {"isUnsafe": False, "levelParams": [], "name": b.name("ax"), "type": fn_ty}})
    ax = b.const("ax")
    b._emit({"def": {
        "all": [b.name("f")], "hints": {"regular": 1}, "levelParams": [],
        "name": b.name("f"), "safety": "safe",
        "type": b.pi("x", nat, fn_ty),
        "value": b.lam("x", nat, b.lam("_", nat, b.app(ax, b.bvar(1)))),
    }})
    f0 = b.app(b.const("f"), b.nat_val(0))
    f1 = b.app(b.const("f"), b.nat_val(1))
    b._emit({"axiom": {"isUnsafe": False, "levelParams": [], "name": b.name("h_ax"),
                       "type": b.apps(eq_1, fn_ty, f0, f1)}})
    b._emit({"thm": {
        "all": [b.name("bad_D")], "levelParams": [], "name": b.name("bad_D"),
        "type": b.apps(eq_1, nat, warmed(b, eq_rec_diag(b, l1, fn_ty, f0, f1, b.const("h_ax"))), b.nat_val(0)),
        "value": b.apps(refl_1, nat, b.nat_val(0)),
    }})
    return ("\n".join(b.lines) + "\n").encode()


def case_pair_F_closed_pi() -> bytes:
    """Pair F: distinct closed Pi types passed to a shared closure must not alias."""
    b = NDJSONBuilder()
    add_prelude(b)
    l1 = b.lsucc(0)
    l2 = b.lsucc(l1)
    s0 = b.sort(0)
    s1 = b.sort(l1)
    nat = b.const("Nat")
    eq_1 = b.const("Eq", [l1])
    eq_2 = b.const("Eq", [l2])
    refl_1 = b.const("Eq.refl", [l1])
    fn_ty = b.pi("_", nat, s0)
    b._emit({"def": {
        "all": [b.name("g")], "hints": {"regular": 1}, "levelParams": [],
        "name": b.name("g"), "safety": "safe",
        "type": b.pi("A", s1, fn_ty),
        "value": b.lam("A", s1, b.lam("_", nat, b.apps(eq_2, s1, b.bvar(1), nat))),
    }})
    t1 = b.pi("_", nat, nat)
    t2 = b.pi("_", nat, t1)
    g1 = b.app(b.const("g"), t1)
    g2 = b.app(b.const("g"), t2)
    b._emit({"axiom": {"isUnsafe": False, "levelParams": [], "name": b.name("h_pi"),
                       "type": b.apps(eq_1, fn_ty, g1, g2)}})
    b._emit({"thm": {
        "all": [b.name("bad_F")], "levelParams": [], "name": b.name("bad_F"),
        "type": b.apps(eq_1, nat, warmed(b, eq_rec_diag(b, l1, fn_ty, g1, g2, b.const("h_pi"))), b.nat_val(0)),
        "value": b.apps(refl_1, nat, b.nat_val(0)),
    }})
    return ("\n".join(b.lines) + "\n").encode()


def case_pair_G2_pair_fn_open() -> bytes:
    """Pair G2: open closures nested inside data constructor fields must not alias."""
    b = NDJSONBuilder()
    add_prelude(b)
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    pair = b.const("Pair")
    pair_mk = b.const("Pair.mk")
    eq_1 = b.const("Eq", [l1])
    refl_1 = b.const("Eq.refl", [l1])
    b._emit({"def": {
        "all": [b.name("wrap")], "hints": {"regular": 1}, "levelParams": [],
        "name": b.name("wrap"), "safety": "safe",
        "type": b.pi("x", nat, pair),
        "value": b.lam("x", nat, b.apps(pair_mk, b.const("Nat.zero"), b.lam("_", nat, b.bvar(1)))),
    }})
    wrap = b.const("wrap")
    lhs = b.app(wrap, b.bvar(2))
    rhs = b.app(wrap, b.bvar(1))
    thm_ty = b.pi("a", nat, b.pi("b", nat,
             b.pi("h", b.apps(eq_1, pair, b.app(wrap, b.bvar(1)), b.app(wrap, b.bvar(0))),
                  b.apps(eq_1, nat, warmed(b, eq_rec_diag(b, l1, pair, lhs, rhs, b.bvar(0))), b.nat_val(0)))))
    thm_val = b.lam("a", nat, b.lam("b", nat,
              b.lam("h", b.apps(eq_1, pair, b.app(wrap, b.bvar(1)), b.app(wrap, b.bvar(0))),
                    b.apps(refl_1, nat, b.nat_val(0)))))
    b._emit({"thm": {"all": [b.name("bad_G2")], "levelParams": [], "name": b.name("bad_G2"),
                     "type": thm_ty, "value": thm_val}})
    return ("\n".join(b.lines) + "\n").encode()


def case_pair_H_ln_let_mismatch() -> bytes:
    """Pair H: locally-nameless let-bound observation yielding 1 must reject against 0."""
    b = NDJSONBuilder()
    add_prelude(b)
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    eq_1 = b.const("Eq", [l1])
    refl_1 = b.const("Eq.refl", [l1])
    spin = b.const("spin")
    let_call = b.apps(spin, b.bvar(0), b.nat_val(1))
    let_body = b.let_e("a", nat, b.nat_val(500000),
               b.let_e("b", nat, b.bvar(0),
                     b.apps(eq_1, nat, let_call, b.const("Nat.zero"))))
    let_val = b.let_e("a", nat, b.nat_val(500000),
              b.let_e("b", nat, b.bvar(0),
                    b.apps(refl_1, nat, b.const("Nat.zero"))))
    b._emit({"thm": {
        "all": [b.name("bad_H")], "levelParams": [], "name": b.name("bad_H"),
        "type": b.pi("c", nat, let_body),
        "value": b.lam("c", nat, let_val),
    }})
    return ("\n".join(b.lines) + "\n").encode()


def case_pair_I_ln_let_open_var() -> bytes:
    """Pair I: locally-nameless let-alias of an open lambda var must remain stuck."""
    b = NDJSONBuilder()
    add_prelude(b)
    l1 = b.lsucc(0)
    nat = b.const("Nat")
    eq_1 = b.const("Eq", [l1])
    refl_1 = b.const("Eq.refl", [l1])
    spin = b.const("spin")
    # fun (c : Nat) => let b := c; (Eq.refl 0 : Eq Nat (spin b 0) 0)
    # spin c 0 is stuck on neutral c and MUST NOT reduce to 0.
    let_call = b.apps(spin, b.bvar(0), b.const("Nat.zero"))
    let_body = b.let_e("b", nat, b.bvar(0), b.apps(eq_1, nat, let_call, b.const("Nat.zero")))
    let_val = b.let_e("b", nat, b.bvar(0), b.apps(refl_1, nat, b.const("Nat.zero")))
    b._emit({"thm": {
        "all": [b.name("bad_I")], "levelParams": [], "name": b.name("bad_I"),
        "type": b.pi("c", nat, let_body),
        "value": b.lam("c", nat, let_val),
    }})
    return ("\n".join(b.lines) + "\n").encode()


def _same_data_compact_doc(d: blocks.Library):
    """Build trigger_h forcing t = succ^3 0 to HEAD before Eq.rec runs same_data(succ t, t)."""
    nat, succ = blocks.NAT, blocks.const("Nat.succ")
    eq1, eq_rec, nat_rec = blocks.const("Eq", blocks.ONE), blocks.const("Eq.rec", blocks.ONE, blocks.ONE), blocks.const("Nat.rec", blocks.ONE)
    t_body = blocks.call(succ, blocks.call(succ, blocks.call(succ, blocks.const("Nat.zero"))))
    d.define(
        "trigger_h",
        blocks.every(nat, body=lambda t: blocks.arrow(blocks.call(eq1, nat, blocks.call(succ, t), t), nat)),
        blocks.fun(
            nat,
            lambda t: blocks.call(eq1, nat, blocks.call(succ, t), t),
            body=lambda t, h: blocks.call(
                nat_rec,
                blocks.fun(nat, body=lambda _: nat),
                blocks.numeral(0),
                blocks.fun(
                    nat, nat,
                    body=lambda *_: blocks.call(
                        eq_rec, nat, blocks.call(succ, t),
                        blocks.fun(nat, lambda y: blocks.call(eq1, nat, blocks.call(succ, t), y), body=lambda *_: nat),
                        blocks.numeral(0), t, h,
                    ),
                ),
                t,
            ),
        ),
    )
    return t_body


def case_positive_same_data_compact_freelist() -> bytes:
    """Zero-axiom theorem: same_data(succ t, t) followed by a 64-leaf Nat.add tree in the same decl.

    If same_data borrows b across compact(force(a)), the released HEAD cell is resurrected
    and forms a cycle in o->available; allocating the subsequent Nat.add tree then crashes
    or corrupts the observation verdict. Also checks the positive twin same_data(succ t, succ t).
    """
    nat, succ = blocks.NAT, blocks.const("Nat.succ")
    eq1, refl1 = blocks.const("Eq", blocks.ONE), blocks.const("Eq.refl", blocks.ONE)
    eq_rec, nat_rec = blocks.const("Eq.rec", blocks.ONE, blocks.ONE), blocks.const("Nat.rec", blocks.ONE)
    d = blocks.Library().need("Nat", "Bool", "Eq")
    d.define(
        "Nat.add",
        blocks.arrow(nat, nat, nat),
        blocks.fun(
            nat, nat,
            body=lambda x, y: blocks.call(
                nat_rec, blocks.fun(nat, body=lambda _: nat), x,
                blocks.fun(nat, nat, body=lambda _, r: blocks.call(succ, r)), y,
            ),
        ),
    )
    d.define(
        "spin",
        blocks.arrow(nat, nat, nat),
        blocks.fun(
            nat, nat,
            body=lambda n, x: blocks.call(
                nat_rec, blocks.fun(nat, body=lambda _: nat), x,
                blocks.fun(nat, nat, body=lambda _, ih: ih), n,
            ),
        ),
    )
    t_body = _same_data_compact_doc(d)
    d.define(
        "wrap_first",
        blocks.arrow(nat, nat, nat),
        blocks.fun(nat, nat, body=lambda x, _: blocks.call(blocks.const("Nat.add"), blocks.numeral(0), x)),
    )

    def add_tree(depth: int, seed: int):
        if depth == 0:
            val = (10**40) + seed
            return blocks.call(blocks.const("spin"), blocks.numeral(5), blocks.numeral(val)), val
        le, lv = add_tree(depth - 1, seed * 2 + 1)
        re, rv = add_tree(depth - 1, seed * 2 + 2)
        return blocks.call(blocks.const("Nat.add"), le, re), lv + rv

    tree_e, tree_v = add_tree(6, 1)
    big_lhs = blocks.call(
        blocks.const("Nat.add"),
        tree_e,
        blocks.call(blocks.const("spin"), blocks.numeral(2000), blocks.numeral(0)),
    )
    # Positive twin: same_data(succ t, succ t) succeeds and returns 42.
    d.define(
        "trigger_pos",
        blocks.every(nat, body=lambda t: blocks.arrow(blocks.call(eq1, nat, blocks.call(succ, t), blocks.call(succ, t)), nat)),
        blocks.fun(
            nat,
            lambda t: blocks.call(eq1, nat, blocks.call(succ, t), blocks.call(succ, t)),
            body=lambda t, h: blocks.call(
                nat_rec, blocks.fun(nat, body=lambda _: nat), blocks.numeral(0),
                blocks.fun(
                    nat, nat,
                    body=lambda *_: blocks.call(
                        eq_rec, nat, blocks.call(succ, t),
                        blocks.fun(nat, lambda y: blocks.call(eq1, nat, blocks.call(succ, t), y), body=lambda *_: nat),
                        blocks.numeral(42), blocks.call(succ, t), h,
                    ),
                ),
                t,
            ),
        ),
    )
    d.theorem(
        "pos_same_data_succ_eq",
        blocks.every(
            blocks.call(eq1, nat, blocks.call(succ, t_body), blocks.call(succ, t_body)),
            body=lambda h: blocks.call(eq1, nat, blocks.call(blocks.const("trigger_pos"), t_body, h), blocks.numeral(42)),
        ),
        blocks.fun(
            blocks.call(eq1, nat, blocks.call(succ, t_body), blocks.call(succ, t_body)),
            body=lambda h: blocks.call(refl1, nat, blocks.numeral(42)),
        ),
    )
    # Main freelist-preservation check: congruence runs trigger_h (arg 1) first, then wrap_first unfolds
    # and computes big_lhs (64-leaf bignum tree + 2000-step spin) in the same Observation instance.
    d.theorem(
        "pos_same_data_compact_freelist",
        blocks.every(
            blocks.call(eq1, nat, blocks.call(succ, t_body), t_body),
            body=lambda h: blocks.call(
                eq1, nat,
                blocks.call(blocks.const("wrap_first"), big_lhs, blocks.call(blocks.const("trigger_h"), t_body, h)),
                blocks.call(blocks.const("wrap_first"), blocks.numeral(tree_v), blocks.numeral(0)),
            ),
        ),
        blocks.fun(
            blocks.call(eq1, nat, blocks.call(succ, t_body), t_body),
            body=lambda h: blocks.call(
                refl1, nat, blocks.call(blocks.const("wrap_first"), blocks.numeral(tree_v), blocks.numeral(0)),
            ),
        ),
    )
    return d.encode()


def case_pair_J_same_data_compact_chain() -> bytes:
    """Pair J: zero-axiom same_data(Nat.succ t, t) on a shared successor chain must refuse cleanly."""
    nat, succ = blocks.NAT, blocks.const("Nat.succ")
    eq1, refl1 = blocks.const("Eq", blocks.ONE), blocks.const("Eq.refl", blocks.ONE)
    d = blocks.Library().need("Nat", "Eq")
    t_body = _same_data_compact_doc(d)
    d.theorem(
        "bad_J",
        blocks.every(
            blocks.call(eq1, nat, blocks.call(succ, t_body), t_body),
            body=lambda h: blocks.call(eq1, nat, blocks.call(blocks.const("trigger_h"), t_body, h), blocks.numeral(0)),
        ),
        blocks.fun(
            blocks.call(eq1, nat, blocks.call(succ, t_body), t_body),
            body=lambda h: blocks.call(refl1, nat, blocks.numeral(0)),
        ),
    )
    return d.encode()


def run_case(cetta: str, data: bytes, jobs: int = 1, explain: bool = True, env_extra=None):
    env = dict(os.environ)
    env.pop("CETTA_LEAN_THREADS", None)
    env.pop("CETTA_LEAN_REGION", None)
    env.pop("CETTA_TCALC_INDEX", None)
    if env_extra:
        env.update(env_extra)
    cmd = [cetta, "--lang", "lean", "--profile", "open", "-j", str(jobs)]
    if explain:
        cmd.append("--explain")
    cmd.append("-")
    p = subprocess.run(cmd, input=data, capture_output=True, env=env, timeout=30)
    return p.returncode, p.stdout.decode("utf-8", errors="replace").strip(), p.stderr.decode("utf-8", errors="replace").strip()


def main():
    if len(sys.argv) < 2:
        print(f"usage: {sys.argv[0]} <cetta>", file=sys.stderr)
        sys.exit(2)
    cetta = sys.argv[1]

    configs = [
        (1, True, None),
        (1, False, None),
        (4, True, None),
        (4, False, None),
        (1, True, {"CETTA_LEAN_REGION": "8"}),
        (1, False, {"CETTA_LEAN_REGION": "8", "CETTA_TCALC_INDEX": "bucket10"}),
    ]

    # Positive suite: verify serial, parallel, explain vs ordinary, and forced relocation
    pos_data = case_positive_quot_family_fn()
    ref_checked = None
    for jobs, explain, env_extra in configs:
        rc, out, err = run_case(cetta, pos_data, jobs=jobs, explain=explain, env_extra=env_extra)
        assert rc == 0 and not err, f"positive failed ({jobs}, {explain}, {env_extra}): rc={rc} out={out} err={err}"
        if explain:
            row = json.loads(out)
            assert row["verdict"] == "accepted", row
            checked = row["checked"]
        else:
            assert out.startswith("(lean:accepted "), out
            checked = int(out.split()[1])
        if ref_checked is None:
            ref_checked = checked
        else:
            assert checked == ref_checked, (ref_checked, checked)

    # Positive same_data + compact freelist preservation (serial, explain & verdict-only, forced relocation)
    freelist_data = case_positive_same_data_compact_freelist()
    for jobs, explain, env_extra in (
        (1, True, None),
        (1, False, None),
        (1, True, {"CETTA_LEAN_REGION": "8", "CETTA_TCALC_INDEX": "bucket10"}),
    ):
        rc, out, err = run_case(cetta, freelist_data, jobs=jobs, explain=explain, env_extra=env_extra)
        assert rc == 0 and not err, f"freelist positive failed ({jobs}, {explain}, {env_extra}): rc={rc} out={out} err={err}"
        if explain:
            row = json.loads(out)
            assert row["verdict"] == "accepted", row
        else:
            assert out.startswith("(lean:accepted "), out

    # Negative separating pairs: every case MUST reject specifically on its target bad_* theorem!
    # Include forced relocation (CETTA_LEAN_REGION=8 + bucket10) on open closures with identical bodies.
    neg_cases = [
        ("pair_A_open_fn", "bad_A", case_pair_A_open_fn()),
        ("pair_B_poly_fn", "bad_B", case_pair_B_poly_fn()),
        ("pair_B2_poly_family", "bad_B2", case_pair_B2_poly_family()),
        ("pair_C_stuck_env", "bad_C", case_pair_C_stuck_env()),
        ("pair_D_axiom_erasure", "bad_D", case_pair_D_axiom_erasure()),
        ("pair_F_closed_pi", "bad_F", case_pair_F_closed_pi()),
        ("pair_G2_pair_fn_open", "bad_G2", case_pair_G2_pair_fn_open()),
        ("pair_H_ln_let_mismatch", "bad_H", case_pair_H_ln_let_mismatch()),
        ("pair_I_ln_let_open_var", "bad_I", case_pair_I_ln_let_open_var()),
        ("pair_J_same_data_compact_chain", "bad_J", case_pair_J_same_data_compact_chain()),
    ]
    neg_configs = [
        (1, True, None),
        (1, False, None),
        (1, True, {"CETTA_LEAN_REGION": "8", "CETTA_TCALC_INDEX": "bucket10"}),
    ]
    for name, target_decl, data in neg_cases:
        for jobs, explain, env_extra in neg_configs:
            rc, out, err = run_case(cetta, data, jobs=jobs, explain=explain, env_extra=env_extra)
            assert rc == 1, f"{name} ({jobs}, {explain}, {env_extra}): expected rc=1, got rc={rc} out={out} err={err}"
            if explain:
                assert not err, (name, err)
                row = json.loads(out)
                assert row["verdict"] == "rejected", (name, row)
                assert row.get("attempted") == target_decl, (
                    f"{name}: expected rejection on {target_decl!r}, got {row.get('attempted')!r} (row={row})"
                )
            else:
                assert err.startswith("(lean:refused "), (name, err)

    print(f"PASS test_observe_soundness: positive (checked={ref_checked}) + {len(neg_cases)} negative separating pairs (incl. forced relocation)")


if __name__ == "__main__":
    main()
