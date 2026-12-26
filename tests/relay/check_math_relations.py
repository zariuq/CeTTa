#!/usr/bin/env python3
"""Independent verification suite for concrete noncommutative relation rigs in Relay.

Covers:
  1. Standalone replay of examples/relay/math/relations.metta (6-element faithful
     subrig of the 2-point reflexive order; ModelStats 11 1010) using the authored
     GSLT Algebra.module StdRig and StdCommutativeMonoid presentations, checking
     4 mutually distinct results across forward/reversed steps and optional-bypass
     steps plus witness-bearing refutation controls.
  2. Full 8-element 2-point reflexive order (T2(B)) checked via real
     algebra:check-finite-model (ModelStats 11 2290), differential-checked on
     all 64 unions and all 64 compositions against an independent set-of-pairs
     Python relation oracle, plus generic FOIL proof + opp-rig transport and
     checked-carrier verification across all 64 pairs.
  3. Minimal 5-element faithful relation subrigs with diagonal unit (grounded at 0
     and step-based; ModelStats 11 607), cost ladder comparison (5 vs 6 vs 8),
     exhaustive Python verification on Rel(2) that 5 is the exact minimum size
     with diagonal unit (while relaxing One from diagonal to the idempotent
     preorder <= admits a 4-element relation rig, checked both in Python and
     Relay at ModelStats 11 330).
  4. Adversarial and wrong-law controls: Algebra.module source mutation
     injecting multiplicative commutativity, plain vs instance-scoped StdRig
     assembly, StdCommutativeMonoid refutation of relational composition,
     swapped Plus/Mult non-duality, UnionAsMult, non-closed subset, non-bit
     closure rejection, FreeRing lack of additive inverses, frozen Table
     immutability, rewrite non-derivability of Mult commutativity,
     rewrite:check-map rejection of swapped Plus/Mult, and forged map rejection.
"""

from __future__ import annotations

import argparse
import resource
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ALGEBRA_MODULE = ROOT / "langdef/relay/math/Algebra.module"
RELATIONS_EXAMPLE = ROOT / "examples/relay/math/relations.metta"

PASSED = 0


def check(condition: bool, message: str) -> None:
    global PASSED
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    PASSED += 1


def run_relay_file(
    binary: Path,
    path: Path,
    *,
    laws: Path = ALGEBRA_MODULE,
    timeout: int = 120,
) -> tuple[list[str], float]:
    t0 = time.monotonic()
    res = subprocess.run(
        [
            str(binary),
            "--quiet",
            "--lang",
            "relay",
            "--relay-text",
            "laws",
            str(laws),
            str(path),
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    dt = time.monotonic() - t0
    check(
        res.returncode == 0 and not res.stderr,
        f"{path.name}: rc={res.returncode} stderr={res.stderr}",
    )
    lines = res.stdout.splitlines()
    check(
        not any("ModuleParseFailed" in s for s in lines),
        f"{path.name}: module parse failed: {lines}",
    )
    return lines, dt


def run_relay_src(
    binary: Path,
    source: str,
    *,
    label: str,
    laws_text: str | None = None,
    timeout: int = 120,
) -> tuple[list[str], float]:
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        prog = td_path / f"{label}.metta"
        prog.write_text(source)
        laws_path = ALGEBRA_MODULE
        if laws_text is not None:
            laws_path = td_path / "MutAlgebra.module"
            laws_path.write_text(laws_text)
        return run_relay_file(binary, prog, laws=laws_path, timeout=timeout)


# Independent Python relation oracle using explicit sets of ordered pairs on {0, 1}.
ORDER_PAIRS = ((0, 0), (0, 1), (1, 1))


def bits_to_rel(bits: tuple[int, int, int]) -> frozenset[tuple[int, int]]:
    return frozenset(p for bit, p in zip(bits, ORDER_PAIRS) if bit)


def rel_to_bits(rel: frozenset[tuple[int, int]]) -> tuple[int, int, int]:
    if not rel.issubset(ORDER_PAIRS):
        raise SystemExit(f"FAIL: relation escaped reflexive order: {rel}")
    return tuple(1 if p in rel else 0 for p in ORDER_PAIRS)  # type: ignore[return-value]


def py_rel_union(
    r: frozenset[tuple[int, int]], s: frozenset[tuple[int, int]]
) -> frozenset[tuple[int, int]]:
    return r | s


def py_rel_comp(
    r: frozenset[tuple[int, int]], s: frozenset[tuple[int, int]]
) -> frozenset[tuple[int, int]]:
    return frozenset((a, c) for (a, b1) in r for (b2, c) in s if b1 == b2)


def rel_atom(bits: tuple[int, int, int]) -> str:
    return f"(Rel {bits[0]} {bits[1]} {bits[2]})"


ALL_8_BITS = [
    (0, 0, 0),
    (1, 0, 0),
    (0, 1, 0),
    (1, 1, 0),
    (0, 0, 1),
    (1, 0, 1),
    (0, 1, 1),
    (1, 1, 1),
]
DOM6_BITS = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1)]
DOM5_GROUNDED = [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1)]
DOM5_STEP = [(0, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1)]
DOM4_KAROUBI = [(0, 0, 0), (0, 1, 0), (1, 1, 0), (1, 1, 1)]


REL_CARRIER_PRELUDE = """
!(import! &self algebra)
!(import! &self rewrite)
!(bind! &mod (algebra:parse-module "Algebra" (document:text &laws)))
!(bind! &rig (algebra:instance-theory &mod "StdRig"))
!(bind! &cm  (algebra:theory &mod "StdCommutativeMonoid"))
(= (bor 0 0) 0) (= (bor 0 1) 1) (= (bor 1 0) 1) (= (bor 1 1) 1)
(= (band 0 0) 0) (= (band 0 1) 0) (= (band 1 0) 0) (= (band 1 1) 1)
(= (rel-union (Rel $a $b $c) (Rel $d $e $f))
   (Rel (bor $a $d) (bor $b $e) (bor $c $f)))
(= (rel-comp (Rel $a $b $c) (Rel $d $e $f))
   (Rel (band $a $d) (bor (band $a $e) (band $b $f)) (band $c $f)))
!(bind! &rels (Carrier "OrderRel2" &self
   (quote (("Zero" (Rel 0 0 0)) ("One" (Rel 1 0 1))
           ("Plus" rel-union) ("Mult" rel-comp)))))
"""


def verify_standalone_example(binary: Path) -> float:
    ex_lines = RELATIONS_EXAMPLE.read_text().splitlines()
    check(len(ex_lines) <= 90, f"relations.metta should stay concise (<=90L), got {len(ex_lines)}L")

    lines, dt = run_relay_file(binary, RELATIONS_EXAMPLE)
    check(len(lines) == 1, f"relations.metta expected 1 output line, got {len(lines)}: {lines}")
    expected = (
        "[(Relations (ModelStats 11 1010) "
        "(Proof 10 (MapStats 4 11 13) (TransportCost 10 12)) "
        "(Steps (Forward (Rel 0 0 0)) (Reversed (Rel 0 1 0))) "
        "(OptionalStep (Forward (Rel 1 0 0) (Rel 1 0 0)) "
        "(Reversed (Rel 1 1 0) (Rel 1 1 0))) "
        '(Controls (NoComm "Comm" (Rel 0 1 0) (Rel 0 0 0)) '
        '(BadMult "8:LeftUnit@module:6:StdRig:3:7:Algebra" (Rel 1 0 1) (Rel 0 0 0))))]'
    )
    check(lines[0] == expected, f"relations.metta output mismatch:\ngot:  {lines[0]}\nwant: {expected}")
    return dt


def verify_cost_ladder_and_full_8(binary: Path) -> tuple[float, float]:
    dom8_str = " ".join(rel_atom(b) for b in ALL_8_BITS)
    dom5_str = " ".join(rel_atom(b) for b in DOM5_GROUNDED)
    dom5_step_str = " ".join(rel_atom(b) for b in DOM5_STEP)
    dom4_str = " ".join(rel_atom(b) for b in DOM4_KAROUBI)

    union_calls = " ".join(
        f'(algebra:eval $tbl8 (quote (("x" {rel_atom(a)}) ("y" {rel_atom(b)}))) '
        f'(quote (App "Plus" ((Var "x") (Var "y")))))'
        for a in ALL_8_BITS
        for b in ALL_8_BITS
    )
    comp_calls = " ".join(
        f'(algebra:eval $tbl8 (quote (("x" {rel_atom(a)}) ("y" {rel_atom(b)}))) '
        f'(quote (App "Mult" ((Var "x") (Var "y")))))'
        for a in ALL_8_BITS
        for b in ALL_8_BITS
    )

    # Verify both minimal 5-element diagonal-unit subrigs (607 checks each) AND the
    # 4-element non-diagonal-unit Karoubi corner with One = <= (330 checks).
    lines5, dt5 = run_relay_src(
        binary,
        REL_CARRIER_PRELUDE
        + f"""
!(bind! &karoubi (Carrier "PreorderUnit4" &self
   (quote (("Zero" (Rel 0 0 0)) ("One" (Rel 1 1 1))
           ("Plus" rel-union) ("Mult" rel-comp)))))
!(let* (((CheckedFiniteModel $t $tbl $st) (algebra:check-finite-model &rig &rels (quote ({dom5_str}))))
        ((CheckedFiniteModel $ts $tbls $sts) (algebra:check-finite-model &rig &rels (quote ({dom5_step_str}))))
        ((CheckedFiniteModel $tk $tblk $stk) (algebra:check-finite-model &rig &karoubi (quote ({dom4_str}))))
        ($step-fwd (algebra:eval $tbls (quote (("x" (Rel 1 1 0)) ("y" (Rel 0 1 0))))
                     (quote (App "Mult" ((Var "x") (Var "y"))))))
        ($step-rev (algebra:eval $tbls (quote (("x" (Rel 0 1 0)) ("y" (Rel 1 1 0))))
                     (quote (App "Mult" ((Var "x") (Var "y"))))))
        ($k-fwd (algebra:eval $tblk (quote (("x" (Rel 1 1 0)) ("y" (Rel 0 1 0))))
                  (quote (App "Mult" ((Var "x") (Var "y"))))))
        ($k-rev (algebra:eval $tblk (quote (("x" (Rel 0 1 0)) ("y" (Rel 1 1 0))))
                  (quote (App "Mult" ((Var "x") (Var "y")))))))
   (Ladder $st $sts $stk (Step5 $step-fwd $step-rev) (Karoubi4 $k-fwd $k-rev)))
""",
        label="check_5_and_4_ladder",
    )
    check(
        lines5
        == [
            "[(Ladder (ModelStats 11 607) (ModelStats 11 607) (ModelStats 11 330) "
            "(Step5 (Rel 0 1 0) (Rel 0 0 0)) (Karoubi4 (Rel 0 1 0) (Rel 0 0 0)))]"
        ],
        f"5-elem/4-elem ladder mismatch: {lines5}",
    )

    # Full 8-element 2-point reflexive order + all 64 unions & 64 compositions differential check
    # + FOIL + opp-rig transport + verify-theorem-on-carrier across all 64 pairs.
    lines8, dt8 = run_relay_src(
        binary,
        REL_CARRIER_PRELUDE
        + f"""
!(bind! &dom8 (quote ({dom8_str})))
!(bind! &rules (rewrite:complete &rig 200))
!(bind! &foil (rewrite:prove-with &rules foil (quote (a b c d))
   (quote (Mult (Plus a b) (Plus c d)))
   (quote (Plus (Plus (Mult a c) (Mult a d)) (Plus (Mult b c) (Mult b d)))) 40))
!(bind! &opt-then (rewrite:prove-with &rules opt-then (quote (x y))
   (quote (Mult (Plus x One) y)) (quote (Plus (Mult x y) y)) 40))
!(bind! &opp (rewrite:check-map &rig &rig "opp-rig" (quote (("Elem" "Elem")))
   (quote ((OpImage "Zero" () (App "Zero" ()))
           (OpImage "One"  () (App "One" ()))
           (OpImage "Plus" ("x" "y") (App "Plus" ((Var "x") (Var "y"))))
           (OpImage "Mult" ("x" "y") (App "Mult" ((Var "y") (Var "x")))))) 200))

!(let* (((CheckedFiniteModel $t8 $tbl8 $st8) (algebra:check-finite-model &rig &rels &dom8))
        ((RewriteProved $fthm $fstat) &foil)
        ((RewriteProved $othm $ostat) &opt-then)
        ($fdual (algebra:transport &opp $fthm))
        ($odual (algebra:transport &opp $othm))
        ($env (quote (("a" (Rel 1 0 0)) ("b" (Rel 0 1 0))
                      ("c" (Rel 0 1 0)) ("d" (Rel 0 0 1)))))
        ($fl (algebra:eval $tbl8 $env (algebra:theorem-lhs $fthm)))
        ($fr (algebra:eval $tbl8 $env (algebra:theorem-rhs $fthm)))
        ($rl (algebra:eval-through &opp $tbl8 $env (algebra:theorem-lhs $fthm)))
        ($rr (algebra:eval $tbl8 $env (algebra:theorem-rhs $fdual)))
        ($v-opt  (algebra:verify-theorem-on-carrier $othm &rels &dom8))
        ($v-dual (algebra:verify-theorem-on-carrier $odual &rels &dom8)))
   (Full8 $st8
          (Foil (algebra:theorem-nodes $fthm) (algebra:transport-cost $fdual) $fl $fr $rl $rr)
          $v-opt $v-dual
          (Unions {union_calls})
          (Comps  {comp_calls})))
""",
        label="check_8_full",
        timeout=180,
    )
    check(len(lines8) == 1, f"full 8-element check expected 1 line, got {len(lines8)}")

    expected_unions = " ".join(
        rel_atom(rel_to_bits(py_rel_union(bits_to_rel(a), bits_to_rel(b))))
        for a in ALL_8_BITS
        for b in ALL_8_BITS
    )
    expected_comps = " ".join(
        rel_atom(rel_to_bits(py_rel_comp(bits_to_rel(a), bits_to_rel(b))))
        for a in ALL_8_BITS
        for b in ALL_8_BITS
    )
    expected_full8 = (
        "[(Full8 (ModelStats 11 2290) "
        "(Foil 16 (TransportCost 16 16) (Rel 0 1 0) (Rel 0 1 0) (Rel 0 0 0) (Rel 0 0 0)) "
        '(CarrierTested "opt-then" "OrderRel2" 64) '
        '(CarrierTested "opt-then" "OrderRel2" 64) '
        f"(Unions {expected_unions}) "
        f"(Comps {expected_comps}))]"
    )
    check(
        lines8[0] == expected_full8,
        f"full 8-element differential mismatch:\ngot:  {lines8[0][:300]}...\nwant: {expected_full8[:300]}...",
    )
    return dt5, dt8


def verify_full_relation_rig(binary: Path) -> None:
    path = RELATIONS_EXAMPLE.with_name("paths.metta")
    got, _ = run_relay_file(binary, path)
    check(got == ["[(Paths (ModelStats 11 17250) (R 1 0 0 0) (R 0 0 0 1) (R 1 0 0 1))]"],
          f"full relation rig: {got}")
    pairs = ((0, 0), (0, 1), (1, 0), (1, 1))
    rels = [frozenset(p for j, p in enumerate(pairs) if m & (8 >> j)) for m in range(16)]

    def show(s):
        return "(R " + " ".join(str(int(p in s)) for p in pairs) + ")"

    # Check the whole returned Table, including order and the two nullary rows.
    rows = []
    for const, identity, op, combine in (
        ("Zero", frozenset(), "Plus", py_rel_union),
        ("One", frozenset(((0, 0), (1, 1))), "Mult", py_rel_comp),
    ):
        rows.append(f'(("{const}" ()) {show(identity)})')
        rows.extend(f'(("{op}" ({show(x)} {show(y)})) {show(combine(x, y))})'
                    for x in rels for y in rels)
    source = path.read_text().split("!(let*")[0] + """
!(let (CheckedFiniteModel $t (Table $name $domain $rows) $stats)
    (algebra:check-finite-model &rig &model &edges) $rows)
"""
    got, _ = run_relay_src(binary, source, label="rel2")
    check(got == ["[(" + " ".join(reversed(rows)) + ")]"], "wrong operation table for Rel(2)")


def verify_minimality_in_python() -> None:
    # Exhaustive verification on all 16 relations of Rel(2):
    # - With diagonal unit One = Delta, no subset of size <= 4 is a noncommutative
    #   subrig. This enumeration alone makes no claim about larger sets.
    # - Among 5-element noncommutative subrigs of T2(B), none has a pair (x, y)
    #   where x;y, y;x, (x+1);y, y;(x+1) are all distinct; size 6 (DOM6_BITS) does.
    all_pairs = ((0, 0), (0, 1), (1, 0), (1, 1))
    zero = frozenset()
    one = frozenset(((0, 0), (1, 1)))
    universe = [
        frozenset(p for i, p in enumerate(all_pairs) if (mask >> i) & 1)
        for mask in range(16)
    ]

    def subrig_closure(seed: set[frozenset[tuple[int, int]]]) -> frozenset[frozenset[tuple[int, int]]]:
        cur = set(seed) | {zero, one}
        while True:
            nxt = set(cur)
            for a in cur:
                for b in cur:
                    nxt.add(a | b)
                    nxt.add(py_rel_comp(a, b))
            if len(nxt) == len(cur):
                return frozenset(cur)
            cur = nxt

    def is_noncomm(S: frozenset[frozenset[tuple[int, int]]]) -> bool:
        return any(py_rel_comp(a, b) != py_rel_comp(b, a) for a in S for b in S)

    seen = {subrig_closure(set())}
    queue = list(seen)
    while queue:
        S = queue.pop()
        for r in universe:
            if r not in S:
                T = subrig_closure(set(S) | {r})
                if T not in seen:
                    seen.add(T)
                    queue.append(T)

    nc_subrigs = [S for S in seen if is_noncomm(S)]
    check(len(nc_subrigs) == 65, f"expected 65 noncommutative subrigs of Rel(2), got {len(nc_subrigs)}")
    min_size = min(len(S) for S in nc_subrigs)
    check(min_size == 5, f"expected minimum diagonal-unit noncommutative subrig size 5 in Rel(2), got {min_size}")

    dom5_set = frozenset(bits_to_rel(b) for b in DOM5_GROUNDED)
    dom5_step_set = frozenset(bits_to_rel(b) for b in DOM5_STEP)
    dom6_set = frozenset(bits_to_rel(b) for b in DOM6_BITS)
    check(dom5_set in nc_subrigs, "DOM5_GROUNDED is not a noncommutative subrig of Rel(2)")
    check(dom5_step_set in nc_subrigs, "DOM5_STEP is not a noncommutative subrig of Rel(2)")
    check(dom6_set in nc_subrigs, "DOM6_BITS is not a noncommutative subrig of Rel(2)")

    # Verify that no 5-element subrig of T2(B) separates all 4 values of Steps + OptionalStep,
    # whereas DOM6_BITS separates all 4 at (step, stay0).
    t2_set = frozenset(bits_to_rel(b) for b in ALL_8_BITS)
    t2_size5 = [S for S in nc_subrigs if len(S) == 5 and S.issubset(t2_set)]
    check(len(t2_size5) == 4, f"expected 4 five-element nc subrigs in T2(B), got {len(t2_size5)}")
    for S in t2_size5:
        has_4_distinct = any(
            len({
                py_rel_comp(x, y),
                py_rel_comp(y, x),
                py_rel_comp(x | one, y),
                py_rel_comp(y, x | one),
            }) == 4
            for x in S
            for y in S
        )
        check(not has_4_distinct, f"unexpected 4-distinct witness in 5-elem subrig {S}")

    step_r = bits_to_rel((0, 1, 0))
    stay0_r = bits_to_rel((1, 0, 0))
    four_vals = {
        py_rel_comp(step_r, stay0_r),
        py_rel_comp(stay0_r, step_r),
        py_rel_comp(step_r | one, stay0_r),
        py_rel_comp(stay0_r, step_r | one),
    }
    check(len(four_vals) == 4, f"expected 4 distinct values on DOM6_BITS, got {four_vals}")


def verify_adversarial_and_controls(binary: Path) -> None:
    alg_text = ALGEBRA_MODULE.read_text()
    dom5_str = " ".join(rel_atom(b) for b in DOM5_GROUNDED)

    # 1. Source mutation: inject multiplicative commutativity into Rig in Algebra.module
    annihil_line = '"AnnihilR" . x:Elem |- "Mult"(x, "Zero"()) = "Zero"();'
    check(annihil_line in alg_text, "expected AnnihilR line in Algebra.module")
    mut_alg = alg_text.replace(
        annihil_line,
        annihil_line + '\n      "ExtraMultComm" . x:Elem, y:Elem |- "Mult"(x, y) = "Mult"(y, x);',
    )
    mut_lines, _ = run_relay_src(
        binary,
        REL_CARRIER_PRELUDE
        + f"""
!(let $r (algebra:check-finite-model &rig &rels (quote ({dom5_str})))
   (MutCheck (size-atom (algebra:theory-eqs &rig)) (car-atom $r) (index-atom $r 3) (index-atom $r 5) (index-atom $r 6)))
""",
        label="mut_mult_comm",
        laws_text=mut_alg,
    )
    check(
        mut_lines
        == [
            '[(MutCheck 12 ModelRefuted "13:ExtraMultComm@module:6:StdRig:5:7:Algebra" '
            "(Rel 1 1 0) (Rel 1 0 0))]"
        ],
        f"source-mutation ExtraMultComm exact mismatch: {mut_lines}",
    )

    # 2. Comprehensive negative & boundary controls on unmodified Algebra.module
    ctrl_lines, _ = run_relay_src(
        binary,
        REL_CARRIER_PRELUDE
        + f"""
!(bind! &dom5 (quote ({dom5_str})))
!(bind! &ring (algebra:instance-theory &mod "FreeRing"))
!(bind! &plain-rig (algebra:theory &mod "StdRig"))

; Swapping Plus and Mult fails Plus Comm (unlike Boolean algebras where union/inter are dual).
!(bind! &swapped (Carrier "SwappedOps" &self
   (quote (("Zero" (Rel 1 0 1)) ("One" (Rel 0 0 0))
           ("Plus" rel-comp) ("Mult" rel-union)))))
!(bind! &comp-as-comm (Carrier "RelCompAsComm" &self
   (quote (("Zero" (Rel 1 0 1)) ("Plus" rel-comp)))))
!(bind! &union-as-mult (Carrier "UnionAsMult" &self
   (quote (("Zero" (Rel 0 0 0)) ("One" (Rel 1 0 1))
           ("Plus" rel-union) ("Mult" rel-union)))))

; Relations are a rig (ring without negatives): identity cannot invert union.
(= (bad-neg $x) $x)
!(bind! &not-ring (Carrier "RelNotRing" &self
   (quote (("Zero" (Rel 0 0 0)) ("One" (Rel 1 0 1))
           ("Plus" rel-union) ("Mult" rel-comp) ("Neg" bad-neg)))))

!(bind! &rules (rewrite:complete &rig 200))
!(bind! &bad-comm-pf
   (rewrite:prove-with &rules bad-comm (quote (x y)) (quote (Mult x y)) (quote (Mult y x)) 40))

; Invalid map swapping Plus and Mult must be rejected by rewrite:check-map.
!(bind! &bad-swap-map
   (rewrite:check-map &rig &rig "bad-swap" (quote (("Elem" "Elem")))
     (quote ((OpImage "Zero" () (App "One" ()))
             (OpImage "One"  () (App "Zero" ()))
             (OpImage "Plus" ("x" "y") (App "Mult" ((Var "x") (Var "y"))))
             (OpImage "Mult" ("x" "y") (App "Plus" ((Var "x") (Var "y")))))) 200))

; Forged opp-rig CheckedMap with empty obligations must be rejected by transport & eval-through.
!(bind! &forged-opp
   (CheckedMap "forged-opp" &rig &rig (quote (("Elem" "Elem")))
     (quote ((OpImage "Zero" () (App "Zero" ()))
             (OpImage "One"  () (App "One" ()))
             (OpImage "Plus" ("x" "y") (App "Plus" ((Var "x") (Var "y"))))
             (OpImage "Mult" ("x" "y") (App "Mult" ((Var "y") (Var "x"))))))
     (quote ()) (MapStats 4 11 0)))
!(bind! &refl-x
   (algebra:prove &rig "refl-x" (quote (("x" "Elem"))) (quote (Var "x")) (quote (Var "x")) (quote (Refl (Var "x")))))

; Frozen Table immutability: mutating a carrier space after check-finite-model cannot alter Table.
!(new $mut-sp
   (let* (($_ (add-atom $mut-sp (quote (= (b-or 0 0) 0))))
          ($_ (add-atom $mut-sp (quote (= (b-or 0 1) 1))))
          ($_ (add-atom $mut-sp (quote (= (b-or 1 0) 1))))
          ($_ (add-atom $mut-sp (quote (= (b-or 1 1) 1))))
          ($_ (add-atom $mut-sp (quote (= (b-and 0 0) 0))))
          ($_ (add-atom $mut-sp (quote (= (b-and 0 1) 0))))
          ($_ (add-atom $mut-sp (quote (= (b-and 1 0) 0))))
          ($_ (add-atom $mut-sp (quote (= (b-and 1 1) 1))))
          ($_ (add-atom $mut-sp (quote (= (ru (Rel $a $b $c) (Rel $d $e $f)) (Rel (b-or $a $d) (b-or $b $e) (b-or $c $f))))))
          ($_ (add-atom $mut-sp (quote (= (rc (Rel $a $b $c) (Rel $d $e $f)) (Rel (b-and $a $d) (b-or (b-and $a $e) (b-and $b $f)) (b-and $c $f))))))
          ($mc (Carrier "MutRel" $mut-sp (quote (("Zero" (Rel 0 0 0)) ("One" (Rel 1 0 1)) ("Plus" ru) ("Mult" rc)))))
          ((CheckedFiniteModel $mt $mtbl $mst) (algebra:check-finite-model &rig $mc &dom5))
          ($_ (remove-atom $mut-sp (quote (= (rc (Rel $a $b $c) (Rel $d $e $f)) (Rel (b-and $a $d) (b-or (b-and $a $e) (b-and $b $f)) (b-and $c $f))))))
          ($_ (add-atom $mut-sp (quote (= (rc $u $v) (Rel 0 0 0)))))
          ($env (quote (("x" (Rel 1 0 0)) ("y" (Rel 1 1 0)))))
          ($q (quote (App "Mult" ((Var "x") (Var "y")))))
          ($from-tbl (algebra:eval $mtbl $env $q))
          ($from-live (algebra:eval $mc $env $q))
          ($c-swap (algebra:check-finite-model &rig &swapped &dom5))
          ($c-comm (algebra:check-finite-model &cm &comp-as-comm &dom5))
          ($c-um   (algebra:check-finite-model &rig &union-as-mult &dom5))
          ($c-ncl  (algebra:check-finite-model &rig &rels (quote ((Rel 0 0 0) (Rel 1 0 0) (Rel 1 1 0) (Rel 1 0 1)))))
          ($c-nbit (algebra:check-finite-model &rig &rels (quote ((Rel 0 0 0) (Rel 1 0 1) (Rel 2 0 0)))))
          ($c-ring (algebra:check-finite-model &ring &not-ring &dom5)))
     (Controls
       (PlainRig (car-atom &plain-rig) (index-atom (index-atom &plain-rig 2) 1))
       (InstRig  (car-atom &rig) (size-atom (algebra:theory-ops &rig)) (size-atom (algebra:theory-eqs &rig)))
       (Swapped  (car-atom $c-swap) (index-atom $c-swap 3))
       (NoComm   (car-atom $c-comm) (index-atom $c-comm 3) (index-atom $c-comm 5) (index-atom $c-comm 6))
       (BadMult  (car-atom $c-um)   (index-atom $c-um 3))
       (NotClos  (car-atom $c-ncl)  (index-atom $c-ncl 3))
       (BadBit   (car-atom $c-nbit) (index-atom $c-nbit 3))
       (NotRing  (car-atom $c-ring) (index-atom $c-ring 3))
       (NoProof  (car-atom &bad-comm-pf))
       (BadMap   (car-atom &bad-swap-map))
       (ForgeTr  (car-atom (algebra:transport &forged-opp &refl-x)))
       (ForgeEv  (car-atom (algebra:eval-through &forged-opp $mtbl (quote (("x" (Rel 1 0 0)))) (quote (Var "x")))))
       (Frozen   $from-tbl $from-live))))
""",
        label="controls",
    )
    expected_controls = "[(Controls " + " ".join([
        "(PlainRig TheoryRefused declaration-conflict)",
        "(InstRig Theory 4 11)",
        '(Swapped ModelRefuted "4:Comm@module:6:StdRig:4:7:Algebra")',
        '(NoComm ModelRefuted "Comm" (Rel 1 1 0) (Rel 1 0 0))',
        '(BadMult ModelRefuted "8:LeftUnit@module:6:StdRig:3:7:Algebra")',
        '(NotClos ModelNotClosed "Plus")',
        '(BadBit ModelNotClosed "Plus")',
        '(NotRing ModelRefuted "7:LeftInv@module:8:FreeRing:5:7:Algebra")',
        "(NoProof NotJoined)",
        "(BadMap OblSynthFailed)",
        "(ForgeTr TransportError)",
        "(ForgeEv EvalError)",
        "(Frozen (Rel 1 1 0) (Rel 0 0 0))",
    ]) + ")]"
    check(
        ctrl_lines == [expected_controls],
        f"controls exact mismatch:\ngot:  {ctrl_lines}\nwant: {[expected_controls]}",
    )


def verify_source_hygiene() -> None:
    src = Path(__file__).read_text()
    ex = RELATIONS_EXAMPLE.read_text()
    assert_lines = [
        line for line in src.splitlines()
        if line.lstrip().startswith(("assert ", "assert("))
    ]
    check(not assert_lines, f"Python assert found in test suite: {assert_lines}")
    leaks = [
        (name, forbidden)
        for name, text in [("relations.metta", ex), ("check_math_relations.py", src)]
        for forbidden in ("/" + "home/", "/" + "tmp/", "u" + "limit")
        if forbidden in text
    ]
    check(not leaks, f"unexpected host-specific string(s) found: {leaks}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    dt_ex = verify_standalone_example(binary)
    dt5, dt8 = verify_cost_ladder_and_full_8(binary)
    verify_full_relation_rig(binary)
    verify_minimality_in_python()
    verify_adversarial_and_controls(binary)
    verify_source_hygiene()
    elapsed = time.monotonic() - t0

    peak_mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0
    ex_loc = len(RELATIONS_EXAMPLE.read_text().splitlines())
    print(
        f"PASS: math_relations ({PASSED} checks in {elapsed:.2f}s; "
        f"relations.metta={ex_loc}L ({dt_ex:.2f}s), "
        f"ladder_4_5={dt5:.2f}s, 8-elem_full={dt8:.2f}s, peak_child_rss={peak_mb:.1f}MiB)"
    )


if __name__ == "__main__":
    main()
