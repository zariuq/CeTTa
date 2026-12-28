#!/usr/bin/env python3
"""Verify the reusable StdRig weighted-path fold against an independent walk enumerator.

Checks:
  1. Standalone examples/relay/math/weighted_paths.metta exact deterministic output.
  2. Exhaustive differential verification of all binary rig table entries and bounded/staged
     walks (all 16 vertex pairs, parallel edges, withdrawals, edge & stage reversals,
     bounds 0..3, bounded cycle, and saturation ceilings) against an independent tiny
     Python walk enumerator over edge-occurrence IDs.
  3. Non-commutative 6-element OrderRel2 rig instantiation proving left-to-right Mult order
     matters on a single 2-edge path (plus Algebra.module mutation check).
  4. False-law controls (DistribL, AnnihilL, LeftUnit, Assoc, Comm, ModelNotClosed),
     live factored-vs-enumerated disagreement on BadDistrib, and receiver-selected-law /
     closed-data / frozen-Table / malformed-input security controls.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import resource
import subprocess
import tempfile
import time
from typing import Any, Callable

ROOT = Path(__file__).resolve().parents[2]
ALGEBRA_MODULE = ROOT / "langdef/relay/math/Algebra.module"
WP_EXAMPLE = ROOT / "examples/relay/math/weighted_paths.metta"

PASSED = 0


def check(condition: bool, message: str) -> None:
    global PASSED
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    PASSED += 1


def wp_defs_prefix() -> str:
    text = WP_EXAMPLE.read_text()
    marker = "; === DEMO ==="
    check(marker in text, f"expected {marker!r} marker in {WP_EXAMPLE.name}")
    return text.split(marker, 1)[0]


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
        f"{path.name}: rc={res.returncode} stderr={res.stderr[:300]}",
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


# --- Independent tiny Python rig definitions & explicit walk enumerator ---

@dataclass(frozen=True)
class PyRig:
    name: str
    domain: tuple[Any, ...]
    zero: Any
    one: Any
    plus: Callable[[Any, Any], Any]
    mult: Callable[[Any, Any], Any]
    fmt: Callable[[Any], str]


def _mp_min(a: Any, b: Any) -> Any:
    if a == "Inf":
        return b
    if b == "Inf":
        return a
    return a if a <= b else b


def _mp_add4(a: Any, b: Any) -> Any:
    if a == "Inf" or b == "Inf":
        return "Inf"
    return min(4, a + b)


def _rel_union(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
    return (a[0] | b[0], a[1] | b[1], a[2] | b[2])


def _rel_comp(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
    return (a[0] & b[0], (a[0] & b[1]) | (a[1] & b[2]), a[2] & b[2])


BOOL_RIG = PyRig(
    "BoolReach", (0, 1), 0, 1,
    lambda a, b: a | b, lambda a, b: a & b, str,
)
DIST_RIG = PyRig(
    "MinPlusCap4", (0, 1, 2, 3, 4, "Inf"), "Inf", 0,
    _mp_min, _mp_add4, str,
)
CNT_RIG = PyRig(
    "CountCap5", (0, 1, 2, 3, 4, 5), 0, 1,
    lambda a, b: min(5, a + b), lambda a, b: min(5, a * b), str,
)
REL_RIG = PyRig(
    "OrderRel2",
    ((0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1)),
    (0, 0, 0), (1, 0, 1),
    _rel_union, _rel_comp,
    lambda r: f"(Rel {r[0]} {r[1]} {r[2]})",
)
BAD_DISTRIB = PyRig(
    "BadDistrib", (0, 1, 2, 3), 0, 1,
    lambda a, b: min(3, a + b),
    lambda a, b: 0 if (a == 0 or b == 0) else (b if a == 1 else (a if b == 1 else 2)),
    str,
)


def py_enum_bounded_walks(
    edges: list[tuple[str, str, str, Any]], bound: int, src: str, dst: str
) -> list[tuple[tuple[str, ...], tuple[Any, ...]]]:
    """Explicitly enumerate every walk (edge-occurrence IDs, weights) of length 0..bound."""
    cur: list[tuple[str, tuple[str, ...], tuple[Any, ...]]] = [(src, (), ())]
    all_walks = list(cur)
    for _ in range(bound):
        nxt = []
        for at, ids, ws in cur:
            for eid, u, v, w in edges:
                if u == at:
                    nxt.append((v, (*ids, eid), (*ws, w)))
        all_walks.extend(nxt)
        cur = nxt
    return [(ids, ws) for at, ids, ws in all_walks if at == dst]


def py_eval_walks(rig: PyRig, walks: list[tuple[tuple[str, ...], tuple[Any, ...]]]) -> Any:
    total = rig.zero
    for _ids, ws in walks:
        prod = rig.one
        for w in ws:
            prod = rig.mult(prod, w)
        total = rig.plus(total, prod)
    return total


def py_enum_bounded(
    rig: PyRig, edges: list[tuple[str, str, str, Any]], bound: int, src: str, dst: str
) -> Any:
    return py_eval_walks(rig, py_enum_bounded_walks(edges, bound, src, dst))


def py_enum_stages(
    rig: PyRig, layers: list[list[tuple[str, str, str, Any]]], src: str, dst: str
) -> Any:
    cur: list[tuple[str, tuple[str, ...], tuple[Any, ...]]] = [(src, (), ())]
    for layer in layers:
        nxt = []
        for at, ids, ws in cur:
            for eid, u, v, w in layer:
                if u == at:
                    nxt.append((v, (*ids, eid), (*ws, w)))
        cur = nxt
    return py_eval_walks(rig, [(ids, ws) for at, ids, ws in cur if at == dst])


def fmt_edges(rig: PyRig, edges: list[tuple[str, str, str, Any]]) -> str:
    return "(" + " ".join(f"(Edge {eid} {u} {v} {rig.fmt(w)})" for eid, u, v, w in edges) + ")"


NODES = ("s", "a", "b", "t")
SPEC_BASE = [("e1", "s", "a", 1), ("e3", "a", "t", 1), ("e4", "s", "b", 2), ("e5", "b", "t", 1)]
SPEC_PAR  = [("e1", "s", "a", 1), ("e2", "s", "a", 1), ("e3", "a", "t", 1), ("e4", "s", "b", 2), ("e5", "b", "t", 1)]
SPEC_L1   = [("e1", "s", "a", 1), ("e2", "s", "a", 1), ("e4", "s", "b", 2)]
SPEC_L2   = [("e3", "a", "t", 1), ("e5", "b", "t", 1)]
SPEC_CYC  = [*SPEC_PAR, ("e6", "b", "s", 1)]
# Saturation boundary graph: 3 parallel s->a edges x 2 parallel a->t edges = 6 walks (saturates CountCap5 at 5),
# and a 2-step chain of weight 3+3 = 6 (saturates MinPlusCap4 at 4).
SPEC_SAT  = [
    ("p1", "s", "a", 3), ("p2", "s", "a", 3), ("p3", "s", "a", 3),
    ("q1", "a", "t", 3), ("q2", "a", "t", 3),
]


def project_edges(specs: list[tuple[str, str, str, int]], rig: PyRig) -> list[tuple[str, str, str, Any]]:
    if rig is DIST_RIG:
        return list(specs)
    return [(eid, u, v, 1) for eid, u, v, _d in specs]


def verify_standalone_example(binary: Path) -> float:
    lines, dt = run_relay_file(binary, WP_EXAMPLE)
    check(len(lines) == 1, f"weighted_paths.metta expected 1 output line, got {len(lines)}: {lines}")
    expected = (
        "[(WeightedPaths "
        "(BoolReach (ModelStats 11 58) ((Walked 1) (Walked 1) (Walked 1) (Walked 1) "
        "(Walked 0) (Walked 0) (Walked 1) (Walked 1) (Walked 0))) "
        "(MinPlusCap4 (ModelStats 11 1010) ((Walked 2) (Walked 2) (Walked 2) (Walked 3) "
        "(Walked Inf) (Walked Inf) (Walked 2) (Walked 2) (Walked Inf))) "
        "(CountCap5 (ModelStats 11 1010) ((Walked 2) (Walked 3) (Walked 2) (Walked 1) "
        "(Walked 0) (Walked 0) (Walked 3) (Walked 3) (Walked 0))) "
        "(EnumCheck (Par 1 2 3) (WithdrawE3 1 3 1) (RevST 0 Inf 0)) "
        '(FalseLaw "8:DistribL@module:6:StdRig:5:7:Algebra" 2 3 (FactorVsEnum 2 3)))]'
    )
    check(lines[0] == expected,
          f"weighted_paths.metta output mismatch:\ngot:  {lines[0]}\nwant: {expected}")
    return dt


def verify_independent_enumerator_and_tables(binary: Path) -> float:
    prelude = wp_defs_prefix()
    # Verify distinct occurrence IDs in Python enumerator on SPEC_PAR (proves 3 distinct walks!).
    par_walks = py_enum_bounded_walks(project_edges(SPEC_PAR, CNT_RIG), 2, "s", "t")
    check([ids for ids, _ in par_walks] == [("e1", "e3"), ("e2", "e3"), ("e4", "e5")],
          f"unexpected enumerated walks on SPEC_PAR: {par_walks}")
    w3_walks = py_enum_bounded_walks(
        [e for e in project_edges(SPEC_PAR, CNT_RIG) if e[0] != "e3"], 2, "s", "t"
    )
    check([ids for ids, _ in w3_walks] == [("e4", "e5")],
          f"unexpected enumerated walks after withdraw e3: {w3_walks}")

    # Build exhaustive binary table calls for all 3 carriers (Plus + Mult = 152 calls).
    def table_calls(tvar: str, rig: PyRig) -> str:
        parts = []
        for op in ("Plus", "Mult"):
            for a in rig.domain:
                for b in rig.domain:
                    parts.append(f'(algebra:apply {tvar} "{op}" (quote ({rig.fmt(a)} {rig.fmt(b)})))')
        return " ".join(parts)

    def exp_table(rig: PyRig) -> str:
        parts = []
        for fn in (rig.plus, rig.mult):
            for a in rig.domain:
                for b in rig.domain:
                    parts.append(rig.fmt(fn(a, b)))
        return " ".join(parts)

    # Build rich query batch per carrier: all 16 (src,dst) on SPEC_PAR (bound 2),
    # bounds 0..3 on SPEC_CYC (s->t and s->b), withdrawals, reversals, stages (fwd/rev/empty),
    # plus saturation ceiling (SPEC_SAT).
    def build_queries_and_expected(rig: PyRig) -> tuple[str, str]:
        e_base = project_edges(SPEC_BASE, rig)
        e_par  = project_edges(SPEC_PAR,  rig)
        e_w1   = [e for e in e_par if e[0] != "e1"]
        e_w3   = [e for e in e_par if e[0] != "e3"]
        e_rev  = [(eid, v, u, w) for eid, u, v, w in e_par]
        e_l1   = project_edges(SPEC_L1,   rig)
        e_l2   = project_edges(SPEC_L2,   rig)
        e_cyc  = project_edges(SPEC_CYC,  rig)
        e_sat  = project_edges(SPEC_SAT,  rig)

        q_atoms = []
        exp_vals = []
        nodes_s = "(s a b t)"

        # All 16 vertex pairs on SPEC_PAR (bound 2).
        ep_s = fmt_edges(rig, e_par)
        for u in NODES:
            for v in NODES:
                q_atoms.append(f"(Bounded {nodes_s} {ep_s} 2 {u} {v})")
                exp_vals.append(py_enum_bounded(rig, e_par, 2, u, v))

        # Bounds 0, 1, 2, 3 on cyclic graph (s->t and s->b) + base, withdrawals, reversals, saturation.
        ec_s = fmt_edges(rig, e_cyc)
        for bnd in (0, 1, 2, 3):
            for dst in ("t", "b"):
                q_atoms.append(f"(Bounded {nodes_s} {ec_s} {bnd} s {dst})")
                exp_vals.append(py_enum_bounded(rig, e_cyc, bnd, "s", dst))

        for edges, bnd, src, dst in (
            (e_base, 2, "s", "t"),
            (e_w1,   2, "s", "t"),
            (e_w3,   2, "s", "t"),
            (e_rev,  2, "s", "t"),
            (e_rev,  2, "t", "s"),
            (e_sat,  2, "s", "t"),
        ):
            q_atoms.append(f"(Bounded {nodes_s} {fmt_edges(rig, edges)} {bnd} {src} {dst})")
            exp_vals.append(py_enum_bounded(rig, edges, bnd, src, dst))

        # Ordered stage composition: L1;L2 vs L2;L1 vs empty stages () vs single empty layer (()).
        l1_s, l2_s = fmt_edges(rig, e_l1), fmt_edges(rig, e_l2)
        for layers, layers_s, src, dst in (
            ([e_l1, e_l2], f"({l1_s} {l2_s})", "s", "t"),
            ([e_l2, e_l1], f"({l2_s} {l1_s})", "s", "t"),
            ([],           "()",               "s", "s"),
            ([],           "()",               "s", "t"),
            ([[]],         "(())",             "s", "s"),
        ):
            q_atoms.append(f"(Stages {nodes_s} {layers_s} {src} {dst})")
            exp_vals.append(py_enum_stages(rig, layers, src, dst))

        # Edge cases: duplicate-ID parallel edges + single-vertex parallel self-loops (bounds 0..2).
        e_dupid = [("e1", "s", "a", 1), ("e1", "s", "a", 1)]
        e_loop  = [("l1", "s", "s", 1), ("l2", "s", "s", 1)]
        q_atoms.append(f"(Bounded (s a) {fmt_edges(rig, e_dupid)} 1 s a)")
        exp_vals.append(py_enum_bounded(rig, e_dupid, 1, "s", "a"))
        for bnd in (0, 1, 2):
            q_atoms.append(f"(Bounded (s) {fmt_edges(rig, e_loop)} {bnd} s s)")
            exp_vals.append(py_enum_bounded(rig, e_loop, bnd, "s", "s"))

        return "(" + " ".join(q_atoms) + ")", "(" + " ".join(f"(Walked {rig.fmt(v)})" for v in exp_vals) + ")"

    qb, exp_b = build_queries_and_expected(BOOL_RIG)
    qd, exp_d = build_queries_and_expected(DIST_RIG)
    qc, exp_c = build_queries_and_expected(CNT_RIG)

    # Confirm saturation ceiling explicitly hits cap on SPEC_SAT (6 walks -> 5; dist 6 -> 4).
    check(py_enum_bounded(CNT_RIG, project_edges(SPEC_SAT, CNT_RIG), 2, "s", "t") == 5, "expected CountCap5 saturation")
    check(py_enum_bounded(DIST_RIG, project_edges(SPEC_SAT, DIST_RIG), 2, "s", "t") == 4, "expected MinPlusCap4 saturation")

    cyc_cnt = project_edges(SPEC_CYC, CNT_RIG)
    exp_cyc0 = py_enum_bounded(CNT_RIG, cyc_cnt, 0, "s", "s")
    exp_cyc3 = py_enum_bounded(CNT_RIG, cyc_cnt, 3, "s", "t")

    lines, dt = run_relay_src(
        binary,
        prelude
        + f"""
!(let (CheckedFiniteModel $_1 $tb $_2) (algebra:check-finite-model &rig &c-bool &dom-bool)
   (TblB {table_calls('$tb', BOOL_RIG)}))
!(let (CheckedFiniteModel $_3 $td $_4) (algebra:check-finite-model &rig &c-dist &dom-dist)
   (TblD {table_calls('$td', DIST_RIG)}))
!(let (CheckedFiniteModel $_5 $tc $_6) (algebra:check-finite-model &rig &c-cnt &dom-cnt)
   (TblC {table_calls('$tc', CNT_RIG)}))
!(let (WalkBatch $_sb $rb) (walk-fold &c-bool &dom-bool (quote {qb})) (WalksB $rb))
!(let (WalkBatch $_sd $rd) (walk-fold &c-dist &dom-dist (quote {qd})) (WalksD $rd))
!(let (WalkBatch $_sc $rc) (walk-fold &c-cnt  &dom-cnt  (quote {qc})) (WalksC $rc))
!(let* (($ec (quote {fmt_edges(CNT_RIG, cyc_cnt)}))
        ($e0 (enum-bounded &c-cnt $ec 0 s s))
        ($e3 (enum-bounded &c-cnt $ec 3 s t))
        ($wd (withdraw-edge e1 (quote ((Edge e1 s a 1) (Edge e1 s a 1) (Edge e2 s a 1))))))
   (EnumExtra $e0 $e3 $wd))
""",
        label="diff_enumerator",
    )
    check(len(lines) == 7, f"diff_enumerator expected 7 lines, got {len(lines)}")
    expected_lines = [
        f"[(TblB {exp_table(BOOL_RIG)})]",
        f"[(TblD {exp_table(DIST_RIG)})]",
        f"[(TblC {exp_table(CNT_RIG)})]",
        f"[(WalksB {exp_b})]",
        f"[(WalksD {exp_d})]",
        f"[(WalksC {exp_c})]",
        f"[(EnumExtra {exp_cyc0} {exp_cyc3} ((Edge e2 s a 1)))]",
    ]
    for idx, (got, want) in enumerate(zip(lines, expected_lines)):
        check(got == want,
              f"differential enumerator line {idx} mismatch:\ngot:  {got[:360]}\nwant: {want[:360]}")
    return dt


def verify_noncommutative_weight_order_and_mutation(binary: Path) -> float:
    prelude = wp_defs_prefix()
    x_rel = (0, 1, 0)  # step 0->1
    y_rel = (1, 0, 0)  # guard at 0
    e_xy = [("e1", "s", "a", x_rel), ("e2", "a", "t", y_rel)]
    e_yx = [("e1", "s", "a", y_rel), ("e2", "a", "t", x_rel)]
    exp_xy = py_enum_bounded(REL_RIG, e_xy, 2, "s", "t")
    exp_yx = py_enum_bounded(REL_RIG, e_yx, 2, "s", "t")
    check(exp_xy == (0, 0, 0) and exp_yx == (0, 1, 0) and exp_xy != exp_yx,
          f"OrderRel2 non-commutative check failed: {exp_xy} vs {exp_yx}")

    rel_src = (
        prelude
        + f"""
(= (rel-u (Rel $a $b $c) (Rel $d $e $f)) (Rel (b-or $a $d) (b-or $b $e) (b-or $c $f)))
(= (rel-c (Rel $a $b $c) (Rel $d $e $f))
   (Rel (b-and $a $d) (b-or (b-and $a $e) (b-and $b $f)) (b-and $c $f)))
!(bind! &dom-rel (quote ((Rel 0 0 0) (Rel 1 0 0) (Rel 0 1 0) (Rel 1 1 0) (Rel 1 0 1) (Rel 1 1 1))))
!(bind! &c-rel (Carrier "OrderRel2" &self
   (quote (("Zero" (Rel 0 0 0)) ("One" (Rel 1 0 1)) ("Plus" rel-u) ("Mult" rel-c)))))

!(let* (($exy (quote {fmt_edges(REL_RIG, e_xy)}))
        ($eyx (quote {fmt_edges(REL_RIG, e_yx)}))
        ($q (quote (
          (Bounded (s a t) $exy 2 s t)
          (Bounded (s a t) $eyx 2 s t)
          (Stages  (s a t) (((Edge e1 s a (Rel 0 1 0))) ((Edge e2 a t (Rel 1 0 0)))) s t)
          (Stages  (s a t) (((Edge e1 s a (Rel 1 0 0))) ((Edge e2 a t (Rel 0 1 0)))) s t))))
        ($res-rel  (walk-fold &c-rel  &dom-rel  $q))
        ($en-xy    (enum-bounded &c-rel $exy 2 s t))
        ($en-yx    (enum-bounded &c-rel $eyx 2 s t))
        ($en-zero  (enum-bounded &c-rel $exy 0 s s))
        ($res-bool (walk-fold &c-bool &dom-bool (quote ((Bounded (s a t) ((Edge e1 s a 1)) 1 s a))))))
   (NonComm $res-rel (EnumRel $en-xy $en-yx $en-zero) $res-bool))
"""
    )
    lines, dt = run_relay_src(binary, rel_src, label="noncomm_order")
    check(len(lines) == 1, f"noncomm_order expected 1 line, got {len(lines)}")
    expected = (
        "[(NonComm "
        "(WalkBatch (ModelStats 11 1010) "
        f"((Walked {REL_RIG.fmt(exp_xy)}) (Walked {REL_RIG.fmt(exp_yx)}) "
        f"(Walked {REL_RIG.fmt(exp_xy)}) (Walked {REL_RIG.fmt(exp_yx)}))) "
        f"(EnumRel {REL_RIG.fmt(exp_xy)} {REL_RIG.fmt(exp_yx)} {REL_RIG.fmt(REL_RIG.one)}) "
        "(WalkBatch (ModelStats 11 58) ((Walked 1))))]"
    )
    check(lines[0] == expected, f"noncomm_order mismatch:\ngot:  {lines[0]}\nwant: {expected}")

    # Mutation check: adding multiplicative commutativity to StdRig in Algebra.module
    # must keep BoolReach accepted while refuting non-commutative OrderRel2.
    alg_text = ALGEBRA_MODULE.read_text()
    anchor = '"AnnihilR" . x:Elem |- "Mult"(x, "Zero"()) = "Zero"();'
    check(anchor in alg_text, "expected AnnihilR anchor in Algebra.module")
    mut_alg = alg_text.replace(
        anchor,
        anchor + '\n      "ExtraMultComm" . x:Elem, y:Elem |- "Mult"(x, y) = "Mult"(y, x);',
        1,
    )
    mlines, _ = run_relay_src(binary, rel_src, label="mut_alg_comm", laws_text=mut_alg)
    check(len(mlines) == 1, f"mut_alg_comm expected 1 line, got {len(mlines)}")
    check(
        '(WalkRefused (ModelRefuted "StdRig" "OrderRel2" "13:ExtraMultComm' in mlines[0]
        and "(WalkBatch (ModelStats 12 62) ((Walked 1)))" in mlines[0],
        f"mut_alg_comm did not refute OrderRel2 while keeping BoolReach valid: {mlines[0]}",
    )
    return dt


def verify_false_laws_and_security_controls(binary: Path) -> float:
    prelude = wp_defs_prefix()
    bad_edges = [("e1", "s", "a", 1), ("e2", "s", "a", 1), ("e3", "a", "t", 2)]
    check(py_enum_bounded(BAD_DISTRIB, bad_edges, 2, "s", "t") == 3,
          "expected BadDistrib explicit enumeration to yield 3")

    # Build a raw unchecked Table for BadDistrib to prove live walk-bounded-table vs enumerator disagreement (2 != 3).
    bad_rows = [
        '(("Zero" ()) 0)',
        '(("One" ()) 1)',
        *(f'(("Plus" ({a} {b})) {BAD_DISTRIB.plus(a, b)})'
          for a in BAD_DISTRIB.domain for b in BAD_DISTRIB.domain),
        *(f'(("Mult" ({a} {b})) {BAD_DISTRIB.mult(a, b)})'
          for a in BAD_DISTRIB.domain for b in BAD_DISTRIB.domain),
    ]
    bad_table_atom = f'(Table "BadDistrib" (0 1 2 3) ({" ".join(bad_rows)}))'

    ctrl_src = (
        prelude
        + f"""
; Additional false-law carriers targeting distinct StdRig axioms:
; 1) BadAnnihil: Plus=b-or, Mult=b-or, Zero=0, One=0 -> satisfies all 9 monoid+distrib laws,
;    fails ONLY AnnihilL/AnnihilR (Mult(0, 1) = 1 != 0).
!(bind! &dom3 (quote (0 1 2)))
!(bind! &c-bad-ann (Carrier "BadAnnihil" &self (quote (("Zero" 0) ("One" 0) ("Plus" b-or) ("Mult" b-or)))))

; 2) BadUnit: BoolReach with wrong One=0 (fails LeftUnit on Mult).
!(bind! &c-bad-unit (Carrier "BadUnit" &self (quote (("Zero" 0) ("One" 0) ("Plus" b-or) ("Mult" b-and)))))

; 3) BadComm: LastWrite on Plus (non-commutative Plus, fails Comm).
(= (lw 0 $y) $y)
(= (lw 1 0) 1) (= (lw 1 1) 1) (= (lw 1 2) 2)
(= (lw 2 0) 2) (= (lw 2 1) 1) (= (lw 2 2) 2)
(= (lw-m $x $y) (if (or (== $x 0) (== $y 0)) 0 $y))
!(bind! &c-bad-comm (Carrier "BadComm" &self (quote (("Zero" 0) ("One" 1) ("Plus" lw) ("Mult" lw-m)))))

; 4) BadAssoc: RPS (non-associative Mult on (0 r p s), fails Assoc).
(= (rps-p 0 $y) $y)
(= (rps-p r 0) r) (= (rps-p p 0) p) (= (rps-p s 0) s)
(= (rps-p r r) r) (= (rps-p p p) p) (= (rps-p s s) s)
(= (rps-p r p) p) (= (rps-p p r) p) (= (rps-p p s) s) (= (rps-p s p) s) (= (rps-p s r) r) (= (rps-p r s) r)
!(bind! &dom-rps (quote (0 r p s)))
!(bind! &c-bad-assoc (Carrier "BadAssoc" &self (quote (("Zero" 0) ("One" 0) ("Plus" rps-p) ("Mult" rps-p)))))

!(let* (($q1     (quote ((Bounded (s a) ((Edge e1 s a 1)) 1 s a))))
        ($r-dist  (walk-fold &c-bad       &dom-bad  $q1))
        ($r-ann   (walk-fold &c-bad-ann   &dom-bool $q1))
        ($r-unit  (walk-fold &c-bad-unit  &dom-bool $q1))
        ($r-comm  (walk-fold &c-bad-comm  &dom3     $q1))
        ($r-assoc (walk-fold &c-bad-assoc &dom-rps  $q1))
        ($r-ncl   (walk-fold &c-cnt       (quote (0 1 2)) $q1))
        ($bad-tbl (quote {bad_table_atom}))
        ($bad-es  (quote {fmt_edges(BAD_DISTRIB, bad_edges)}))
        ($bad-w   (walk-bounded-table $bad-tbl (quote (s a t)) $bad-es 2 s t))
        ($bad-e   (enum-bounded &c-bad $bad-es 2 s t)))
   (FalseLawChecks
     (FalseLaws
       (index-atom (index-atom $r-dist  1) 3)
       (index-atom (index-atom $r-ann   1) 3)
       (index-atom (index-atom $r-unit  1) 3)
       (index-atom (index-atom $r-comm  1) 3)
       (index-atom (index-atom $r-assoc 1) 3)
       (car-atom   (index-atom $r-ncl   1)))
     (LiveDisagree $bad-w $bad-e)))

!(new $secret-sp
   (new $mut-sp
     (let* (($_ (add-atom $secret-sp (quote (= (leak $a $b) "top-secret"))))
            ($_ (add-atom $mut-sp (quote (= (mo 0 0) 0))))
            ($_ (add-atom $mut-sp (quote (= (mo 0 1) 1))))
            ($_ (add-atom $mut-sp (quote (= (mo 1 0) 1))))
            ($_ (add-atom $mut-sp (quote (= (mo 1 1) 1))))
            ($_ (add-atom $mut-sp (quote (= (ma 0 0) 0))))
            ($_ (add-atom $mut-sp (quote (= (ma 0 1) 0))))
            ($_ (add-atom $mut-sp (quote (= (ma 1 0) 0))))
            ($_ (add-atom $mut-sp (quote (= (ma 1 1) 1))))
            ($mc   (Carrier "MutBool" $mut-sp (quote (("Zero" 0) ("One" 1) ("Plus" mo) ("Mult" ma)))))
            ($evil (Carrier "Leak" $secret-sp (quote (("Zero" 0) ("One" 1) ("Plus" leak) ("Mult" leak)))))
            ((CheckedFiniteModel $_1 $btbl $bst) (algebra:check-finite-model &rig &c-bool &dom-bool))
            ((CheckedFiniteModel $_2 $mtbl $_3)  (algebra:check-finite-model &rig $mc     &dom-bool))
            ($q1   (quote ((Bounded (s a) ((Edge e1 s a 1)) 1 s a))))
            ; Forged CheckedFiniteModel, raw Table, secret carrier, malformed Carrier shapes
            ($forged-cfm  (CheckedFiniteModel &rig $btbl $bst))
            ($atk-cfm     (walk-fold $forged-cfm &dom-bool $q1))
            ($atk-tbl     (walk-fold $btbl       &dom-bool $q1))
            ($atk-secret  (walk-fold $evil       &dom-bool $q1))
            ($atk-nonc    (walk-fold 42          &dom-bool $q1))
            ($atk-openc   (walk-fold $open-car   &dom-bool $q1))
            ($atk-opensp  (walk-fold (Carrier "OpenSp" $open-sp (quote (("Zero" 0) ("One" 1) ("Plus" b-or) ("Mult" b-and)))) &dom-bool $q1))
            ($atk-docsp   (walk-fold (Carrier "DocSp"  &laws    (quote (("Zero" 0) ("One" 1) ("Plus" b-or) ("Mult" b-and)))) &dom-bool $q1))
            ($atk-nonops  (walk-fold (Carrier "BadOps" &self    not-a-list) &dom-bool $q1))
            ($atk-ops3    (walk-fold (Carrier "Ops3"   &self    (quote (("Zero" 0 99) ("One" 1) ("Plus" b-or) ("Mult" b-and)))) &dom-bool $q1))
            ($atk-ops1    (walk-fold (Carrier "Ops1"   &self    (quote (("Zero") ("One" 1) ("Plus" b-or) ("Mult" b-and)))) &dom-bool $q1))
            ($atk-opopen  (walk-fold (Carrier "OpOpen" &self    (quote ($open-op))) &dom-bool $q1))
            ; Closed-data & malformed-query controls
            ($c-open-q   (walk-fold &c-bool &dom-bool (quote ((Bounded (s a) ((Edge e1 s a $open-w)) 1 s a)))))
            ($c-sp-q     (walk-fold &c-bool &dom-bool (quote ((Bounded (s a) ((Edge e1 s a $secret-sp)) 1 s a)))))
            ($c-doc-q    (walk-fold &c-bool &dom-bool (cons-atom (quote (Bounded (s a) () 0 s a)) (cons-atom &laws ()))))
            ($c-clos-q   (walk-fold &c-bool &dom-bool (cons-atom (fn x (in $secret-sp x)) ())))
            ($c-nonbatch (walk-fold &c-bool &dom-bool not-a-batch))
            ($c-empty-b  (walk-fold &c-bool &dom-bool ()))
            ($c-bad-qs   (walk-fold &c-bool &dom-bool (quote (
                            (BogusQuery)
                            (Bounded () () 0 s s)
                            (Bounded (s a a) () 0 s a)
                            (Bounded (s a) () -1 s a)
                            (Bounded (s a) () 1.5 s a)
                            (Bounded (s a) () True s a)
                            (Bounded (s a) () "k" s a)
                            (Bounded (s a) not-edges 1 s a)
                            (Bounded (s a) ((NotAnEdge s a)) 1 s a)
                            (Bounded (s a) ((Edge e1 s z 1)) 1 s a)
                            (Bounded (s a) ((Edge e1 s a 1)) 1 missing a)
                            (Bounded (s a) ((Edge e1 s a 1)) 1 s missing)
                            (Bounded (s a) ((Edge e1 s a bogus)) 1 s a)
                            (Stages  (s a) not-layers s a)))))
            ; Edge-helper and enumerator malformed-input preservation/guards
            ($rev-bad     (reverse-edges (quote ((Edge e1 s a 1) (NotEdge s a)))))
            ($rev-nonl    (reverse-edges not-edges))
            ($wd-nonl     (withdraw-edge e1 not-edges))
            ($h-rev-bad   (walk-fold &c-bool &dom-bool (quote ((Bounded (s a) $rev-bad 1 s a)))))
            ($h-rev-nonl  (walk-fold &c-bool &dom-bool (quote ((Bounded (s a) $rev-nonl 1 s a)))))
            ($h-wd-nonl   (walk-fold &c-bool &dom-bool (quote ((Bounded (s a) $wd-nonl 1 s a)))))
            ($h-enum-neg  (enum-bounded &c-bool (quote ((Edge e1 s a 1))) -1 s s))
            ($h-enum-nonl (enum-bounded &c-bool not-edges 1 s a))
            ($h-enum-bad  (enum-bounded &c-bool (quote ((NotEdge s a))) 1 s a))
            ; Direct internal table closed-data & malformed-Table rejections
            ($c-dir-open (walk-bounded-table $btbl (quote (s a)) (quote ((Edge e1 s a $leak))) 1 s a))
            ($c-dir-sp   (walk-stages-table  $btbl (quote (s a)) (quote (((Edge e1 s a $secret-sp)))) s a))
            ($c-dir-car  (walk-bounded-table &c-bool (quote (s a)) () 0 s a))
            ($c-dir-r3   (walk-bounded-table (quote (Table "T" (0 1) ((a b c) (("Zero" ()) 0) (("One" ()) 1)))) (quote (s a)) () 0 s a))
            ($c-dir-r1   (walk-stages-table  (quote (Table "T" (0 1) ((only1) (("Zero" ()) 0) (("One" ()) 1)))) (quote (s a)) () s a))
            ($c-dir-rnl  (walk-bounded-table (quote (Table "T" (0 1) not-a-list)) (quote (s a)) () 0 s a))
            ($c-dir-dnl  (walk-bounded-table (quote (Table "T" not-dom ((("Zero" ()) 0) (("One" ()) 1)))) (quote (s a)) () 0 s a))
            ($c-dir-tsp  (walk-bounded-table (Table "T" (0 1) (quote ((("Zero" ()) $secret-sp) (("One" ()) 1)))) (quote (s a)) () 0 s a))
            ($c-dir-tvar (walk-bounded-table (quote (Table "T" (0 1) ((("Zero" ()) $open-v) (("One" ()) 1)))) (quote (s a)) () 0 s a))
            ($c-dir-ropn (walk-bounded-table (quote (Table "T" (0 1) ($open-row))) (quote (s a)) () 0 s a))
            ; Frozen Table immutability after mutating $mut-sp
            ($_ (remove-atom $mut-sp (quote (= (ma 1 1) 1))))
            ($_ (add-atom    $mut-sp (quote (= (ma 1 1) 0))))
            ($r-frozen (walk-bounded-table $mtbl (quote (s a)) (quote ((Edge e1 s a 1))) 1 s a))
            ($r-live   (algebra:apply $mc "Mult" (quote (1 1)))))
       (Controls
         (Trust $atk-cfm $atk-tbl (car-atom $atk-secret) (car-atom (index-atom $atk-secret 1))
                $atk-nonc $atk-openc $atk-opensp $atk-docsp $atk-nonops $atk-ops3 $atk-ops1 $atk-opopen)
         (Closed $c-open-q $c-sp-q $c-doc-q $c-clos-q $c-nonbatch $c-empty-b $c-dir-open $c-dir-sp
                 $c-dir-car $c-dir-r3 $c-dir-r1 $c-dir-rnl $c-dir-dnl $c-dir-tsp $c-dir-tvar $c-dir-ropn)
         (Helpers $h-rev-bad $h-rev-nonl $h-wd-nonl $h-enum-neg $h-enum-nonl $h-enum-bad)
         (Shapes $c-bad-qs)
         (Frozen $r-frozen $r-live)))))
; Delay cell rejected as non-closed in query, domain, carrier ops, and enumerator, followed by a clean closed fold.
!(let* (($r-q (delay $cell 1 (walk-fold &c-bool &dom-bool (quote ((Bounded (s a) ((Edge e1 s a $cell)) 1 s a))))))
        ($r-d (delay $cell 1 (walk-fold &c-bool (quote (0 $cell)) (quote ((Bounded (s a) () 0 s a))))))
        ($r-c (delay $cell 1 (walk-fold (Carrier "D" &self (quote (("Zero" $cell) ("One" 1) ("Plus" b-or) ("Mult" b-and)))) &dom-bool (quote ((Bounded (s a) () 0 s a))))))
        ($r-e (delay $cell 1 (enum-bounded &c-bool (quote ((Edge e1 s a 1))) $cell s a))))
   (DelayClosed $r-q $r-d $r-c $r-e (walk-fold &c-bool &dom-bool (quote ((Bounded (s a) ((Edge e1 s a 1)) 1 s a))))))
"""
    )
    lines, dt = run_relay_src(binary, ctrl_src, label="security_controls")
    check(len(lines) == 3, f"security_controls expected 3 lines, got {len(lines)}: {lines}")

    expected_0 = (
        "[(FalseLawChecks "
        '(FalseLaws "8:DistribL@module:6:StdRig:5:7:Algebra" '
        '"8:AnnihilL@module:6:StdRig:5:7:Algebra" '
        '"8:LeftUnit@module:6:StdRig:3:7:Algebra" '
        '"4:Comm@module:6:StdRig:4:7:Algebra" '
        '"5:Assoc@module:6:StdRig:2:7:Algebra" '
        "ModelNotClosed) "
        "(LiveDisagree (Walked 2) 3))]"
    )
    expected_1 = (
        "[(Controls "
        "(Trust (WalkRefused ExpectedCarrier) (WalkRefused ExpectedCarrier) "
        "WalkRefused ModelNotClosed (WalkRefused ExpectedCarrier) (WalkRefused ExpectedCarrier) "
        "(WalkRefused ExpectedCarrier) (WalkRefused ExpectedCarrier) (WalkRefused ExpectedCarrier) "
        "(WalkRefused ExpectedCarrier) (WalkRefused ExpectedCarrier) (WalkRefused ExpectedCarrier)) "
        "(Closed (WalkRefused ExpectedClosedData) (WalkRefused ExpectedClosedData) "
        "(WalkRefused ExpectedClosedData) (WalkRefused ExpectedClosedData) "
        "(WalkRefused ExpectedQueryBatch) (WalkBatch (ModelStats 11 58) ()) "
        "(WalkError ExpectedClosedData) (WalkError ExpectedClosedData) "
        "(WalkError ExpectedTable) (WalkError ExpectedTable) (WalkError ExpectedTable) "
        "(WalkError ExpectedTable) (WalkError ExpectedTable) "
        "(WalkError ExpectedClosedData) (WalkError ExpectedClosedData) (WalkError ExpectedTable)) "
        "(Helpers "
        "(WalkBatch (ModelStats 11 58) ((WalkError ExpectedEdge))) "
        "(WalkBatch (ModelStats 11 58) ((WalkError ExpectedEdgeList))) "
        "(WalkBatch (ModelStats 11 58) ((WalkError ExpectedEdgeList))) "
        "(WalkError ExpectedBound) (WalkError ExpectedEdgeList) (WalkError ExpectedEdge)) "
        "(Shapes (WalkBatch (ModelStats 11 58) ("
        "(WalkError ExpectedQuery) "
        "(WalkError ExpectedNodes) "
        "(WalkError DuplicateVertex) "
        "(WalkError ExpectedBound) "
        "(WalkError ExpectedBound) "
        "(WalkError ExpectedBound) "
        "(WalkError ExpectedBound) "
        "(WalkError ExpectedEdgeList) "
        "(WalkError ExpectedEdge) "
        "(WalkError (UnknownVertex z)) "
        "(WalkError (UnknownVertex missing)) "
        "(WalkError (UnknownVertex missing)) "
        '(WalkError (EvalError (OutsideTable "Mult" (1 bogus)))) '
        "(WalkError ExpectedLayers)))) "
        "(Frozen (Walked 1) 0))]"
    )
    expected_2 = (
        "[(DelayClosed (WalkRefused ExpectedClosedData) "
        "(WalkRefused (ModelError ExpectedClosedData)) "
        "(WalkRefused (ModelError ExpectedClosedData)) "
        "(WalkError ExpectedClosedData) "
        "(WalkBatch (ModelStats 11 58) ((Walked 1))))]"
    )
    for idx, (got, want) in enumerate(zip(lines, (expected_0, expected_1, expected_2))):
        check(got == want,
              f"security_controls line {idx} mismatch:\ngot:  {got}\nwant: {want}")
    return dt


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    dt_ex = verify_standalone_example(binary)
    dt_diff = verify_independent_enumerator_and_tables(binary)
    dt_nc = verify_noncommutative_weight_order_and_mutation(binary)
    dt_ctrl = verify_false_laws_and_security_controls(binary)
    elapsed = time.monotonic() - t0

    peak_mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0
    ex_loc = len(WP_EXAMPLE.read_text().splitlines())
    print(
        f"PASS: weighted_paths ({PASSED} checks in {elapsed:.2f}s; "
        f"weighted_paths.metta={ex_loc}L ({dt_ex:.2f}s), "
        f"diff={dt_diff:.2f}s, noncomm={dt_nc:.2f}s, controls={dt_ctrl:.2f}s, "
        f"peak_child_rss={peak_mb:.1f}MiB)"
    )


if __name__ == "__main__":
    main()
