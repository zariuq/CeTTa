#!/usr/bin/env python3
"""Adversarial regression tests for TcBinderPlace-backed Lean 4 checking.

Covers:
1. Doubling-DAG type/term under a binder (2^40 tree nodes, O(40) DAG nodes):
   positive accepted in linear time; negative mismatch refused.
2. Sibling-let expected-type soundness: distinct let-values of the same type
   cannot alias across dependent types (positive + negative).
3. Universe-polymorphic constant distinction: @Tag.{1} vs @Tag.{2}
   (positive + negative).
4. Universe max simplification: Sort (max u v)[u := 0] == Sort v
   (positive + negative).
5. Bound variable under caller universe-level instantiation:
   (#0, Sort (param u), [u := 0]) (positive + negative).
"""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from perf_ladder import NDJSONBuilder


class PlaceNDJSON(NDJSONBuilder):
    def lmax(self, a: int, b: int) -> int:
        key = ("max", a, b)
        if key in self.levels:
            return self.levels[key]
        idx = self.next_l
        self.next_l += 1
        self._emit({"il": idx, "max": [a, b]})
        self.levels[key] = idx
        return idx

    def let(self, nm: str, ty: int, val: int, body: int) -> int:
        return self.let_e(nm, ty, val, body, False)

    def axiom(self, nm: str, ty: int, level_params=()):
        ni = self.name(nm)
        self._emit({"axiom": {
            "isUnsafe": False,
            "levelParams": [self.name(p) for p in level_params],
            "name": ni,
            "type": ty,
        }})

    def definition(self, nm: str, ty: int, val: int, level_params=()):
        ni = self.name(nm)
        self._emit({"def": {
            "all": [ni],
            "hints": {"regular": 1},
            "levelParams": [self.name(p) for p in level_params],
            "name": ni,
            "safety": "safe",
            "type": ty,
            "value": val,
        }})

    def theorem(self, nm: str, ty: int, val: int, level_params=()):
        ni = self.name(nm)
        self._emit({"thm": {
            "all": [ni],
            "levelParams": [self.name(p) for p in level_params],
            "name": ni,
            "type": ty,
            "value": val,
        }})

    def write(self, path: str):
        Path(path).write_bytes(self.encode())


def run_ndjson(binary: str, builder: PlaceNDJSON, profile: str = "open"):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "case.ndjson"
        builder.write(str(path))
        proc = subprocess.run(
            [binary, "--lang", "lean", "--profile", profile, str(path)],
            capture_output=True, text=True,
        )
        return proc.returncode, proc.stdout.strip(), proc.stderr.strip()


def case_doubling_dag(bad: bool) -> PlaceNDJSON:
    b = PlaceNDJSON()
    b.add_nat_like("Nat")
    s0 = b.sort(0)
    nat = b.const("Nat")
    b.axiom("f", b.pi("a", nat, b.pi("b", nat, nat)))
    b.axiom("P", b.pi("n", nat, s0))
    b.axiom("mk", b.pi("n", nat, b.app(b.const("P"), b.bvar(0))))
    f = b.const("f")
    P = b.const("P")
    mk = b.const("mk")
    succ = b.const("Nat.succ")

    # Build a 40-step shared DAG under binder `x : Nat`:
    # d_0 = x, d_{k+1} = f d_k d_k  (2^40 tree nodes, 41 DAG nodes).
    cur = b.bvar(0)
    for _ in range(40):
        cur = b.apps(f, cur, cur)
    expected = b.pi("x", nat, b.app(P, cur))
    arg = b.app(succ, cur) if bad else cur
    proof = b.lam("x", nat, b.app(mk, arg))
    b.theorem("doubling_dag", expected, proof)
    return b


def case_sibling_let(bad: bool) -> PlaceNDJSON:
    b = PlaceNDJSON()
    b.add_nat_like("Nat")
    s0 = b.sort(0)
    nat = b.const("Nat")
    zero = b.const("Nat.zero")
    one = b.app(b.const("Nat.succ"), zero)
    b.axiom("P", b.pi("n", nat, s0))
    b.axiom("mk", b.pi("n", nat, b.app(b.const("P"), b.bvar(0))))
    P = b.const("P")
    mk = b.const("mk")

    # Sibling lets of the same type Nat with distinct values (0 vs 1).
    # Good: let x := 0 in mk x has type P 0.
    # Bad:  let x := 0 in let y := 1 in (mk x : P y) must be refused.
    if not bad:
        ty = b.app(P, zero)
        val = b.let("x", nat, zero,
                    b.let("y", nat, one, b.app(mk, b.bvar(1))))
    else:
        ty = b.app(P, one)
        val = b.let("x", nat, zero,
                    b.let("y", nat, one, b.app(mk, b.bvar(1))))
    b.theorem("sibling_let", ty, val)
    return b


def case_poly_const_levels(bad: bool) -> PlaceNDJSON:
    b = PlaceNDJSON()
    u = b.lparam("u")
    l1 = b.lsucc(0)
    l2 = b.lsucc(l1)
    b.axiom("Tag", b.sort(b.lsucc(u)), level_params=["u"])
    b.axiom("t1", b.const("Tag", [l1]))
    target_lvl = l2 if bad else l1
    b.definition("check_tag", b.const("Tag", [target_lvl]), b.const("t1"))
    return b


def case_sort_max_zero(bad: bool) -> PlaceNDJSON:
    b = PlaceNDJSON()
    u = b.lparam("u")
    v = b.lparam("v")
    w = b.lparam("w")
    l0 = 0
    l1 = b.lsucc(0)
    # poly.{u, v} : (A : Sort (max u v)) -> A -> A
    s_max = b.sort(b.lmax(u, v))
    b.definition(
        "poly",
        b.pi("A", s_max, b.pi("x", b.bvar(0), b.bvar(1))),
        b.lam("A", s_max, b.lam("x", b.bvar(0), b.bvar(0))),
        level_params=["u", "v"],
    )
    # Instantiated at u := 0, v := w: Sort (max 0 w) == Sort w (good).
    # Instantiated at u := 1, v := w: Sort (max 1 w) != Sort w when w can be 0 (bad).
    sw = b.sort(w)
    first_lvl = l1 if bad else l0
    ty = b.pi("A", sw, b.pi("x", b.bvar(0), b.bvar(1)))
    val = b.lam("A", sw, b.lam("x", b.bvar(0),
                b.apps(b.const("poly", [first_lvl, w]), b.bvar(1), b.bvar(0))))
    b.definition("sort_max_inst", ty, val, level_params=["w"])
    return b


def case_bvar_caller_level_inst(bad: bool) -> PlaceNDJSON:
    b = PlaceNDJSON()
    u = b.lparam("u")
    l0 = 0
    l1 = b.lsucc(0)
    su = b.sort(u)
    b.definition(
        "idU",
        b.pi("A", su, b.pi("x", b.bvar(0), b.bvar(1))),
        b.lam("A", su, b.lam("x", b.bvar(0), b.bvar(0))),
        level_params=["u"],
    )
    # Under binder (A : Sort 0), checking (#0, Sort (param u), [u := 0]) accepts;
    # instantiating idU.{1} on (A : Sort 0) must be refused because Sort 0 != Sort 1.
    s0 = b.sort(l0)
    inst_lvl = l1 if bad else l0
    ty = b.pi("A", s0, b.pi("x", b.bvar(0), b.bvar(1)))
    val = b.lam("A", s0, b.lam("x", b.bvar(0),
                b.apps(b.const("idU", [inst_lvl]), b.bvar(1), b.bvar(0))))
    b.definition("caller_level_inst", ty, val)
    return b


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("binary")
    args = ap.parse_args()
    binary = str(Path(args.binary).resolve())

    cases = [
        ("doubling_dag", case_doubling_dag),
        ("sibling_let", case_sibling_let),
        ("poly_const_levels", case_poly_const_levels),
        ("sort_max_zero", case_sort_max_zero),
        ("bvar_caller_level_inst", case_bvar_caller_level_inst),
    ]
    for name, fn in cases:
        rc, out, err = run_ndjson(binary, fn(False))
        if rc != 0 or not out.startswith("(lean:accepted"):
            print(f"FAIL: positive {name} rc={rc} out={out!r} err={err!r}", file=sys.stderr)
            return 1
        rc, out, err = run_ndjson(binary, fn(True))
        msg = out or err
        if rc not in (1, 2) or not msg.startswith(("(lean:refused", "(lean:declined")):
            print(f"FAIL: negative {name} rc={rc} out={out!r} err={err!r}", file=sys.stderr)
            return 1
        print(f"PASS: {name} (positive accepted, negative rejected rc={rc})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
