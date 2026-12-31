"""Compare separate parses and a shared book, including ordinary Relay guest
sessions and an optional full multi-clause pattern workload.

Default mode benchmarks RelayWorkshop.module compilation (fresh vs shared book).
`--ordinary` runs the quick two-entry own_programs.metta session (fresh vs shared).
`--ordinary --full` runs the full workload over langdef/definitions/Relay.module
against Ordinary and ArgumentFirst, measuring:
  1. Stage breakdown isolating source translation, book parse, compilation,
     service open, proof discovery, exact positive replay, and altered-claim
     rejection.
  2. Fresh vs reused service sessions at N = 1, 4, 8 real queries covering
     nested boolean/pair/nat patterns, overlapping multi-route equations with
     multiplicities, mutual recursion, partial held calls vs explicit case,
     scoped binder shadowing, and AskFor/Wait/revisit suspension/resumption.

Every measured run verifies its exact parsed output independently (against an
independent Python operational oracle and direct ordinary Relay) before
crediting any cost.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests/relay"))
from relay_theories import compile_sources
import ordinary_guest as _oracle
from ordinary_checks import datum_key, multiset, nat_sexp, parse_sexps


RELAY_MODULE = Path("langdef/definitions/Relay.module")
RELAY_MODULE_ABS = ROOT / RELAY_MODULE
BUDGET = 600000


class BenchmarkError(RuntimeError):
    """Raised when a measured workload fails output or counter verification."""


# ---------------------------------------------------------------------------
# Existing RelayWorkshop.module and quick --ordinary benchmark (preserved)
# ---------------------------------------------------------------------------

def workload(entries, shared):
    rows = " ".join(json.dumps(s) for s in entries)
    setup = "((Book $pick) (guest:book $text))" if shared else ""
    build = "($pick (quote (Compile $entry)))" if shared else "(guest:compile $text $entry)"
    return f"""!(import! &self guest)
!(let* (($text (document:text &source)) {setup})
    (map-atom (quote ({rows})) $entry
        (let (Compiled $n $f $code) {build} $code)))"""


def process(binary, path, program, *, timeout=180):
    cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "--", "/usr/bin/time", "-f",
           "%M,RSS,", str(binary), "--quiet", "--lang", "relay", "--relay-text", "source",
           str(path), "-e", program]
    start = perf_counter()
    p = subprocess.run(cmd, text=True, capture_output=True, check=True, cwd=ROOT, timeout=timeout)
    secs = perf_counter() - start
    ins, = [int(s.split(",")[0]) for s in p.stderr.splitlines() if ",instructions:u," in s]
    rss, = [int(s.split(",")[0]) for s in p.stderr.splitlines() if ",RSS," in s]
    return p.stdout, (ins, rss, secs)


def process_file(binary: Path, module_path: Path, program: str, *, timeout: int = 240) -> tuple[str, tuple[int, int, float]]:
    """Run a Relay program from a temporary file so large sessions work from any cwd."""
    with tempfile.TemporaryDirectory() as work:
        prog_path = Path(work) / "bench.metta"
        prog_path.write_text(program, encoding="utf-8")
        cmd = [
            "perf", "stat", "-x,", "-e", "instructions:u", "--",
            "/usr/bin/time", "-f", "%M,RSS,",
            str(binary), "--quiet", "--lang", "relay",
            "--relay-text", "source", str(module_path.resolve()),
            str(prog_path),
        ]
        start = perf_counter()
        p = subprocess.run(cmd, text=True, capture_output=True, check=False, cwd=work, timeout=timeout)
        secs = perf_counter() - start
        if p.returncode != 0:
            raise BenchmarkError(
                f"cetta exited with {p.returncode}\nstdout: {p.stdout[:300]!r}\nstderr: {p.stderr[:400]!r}"
            )
        ins_vals = [int(s.split(",")[0]) for s in p.stderr.splitlines() if ",instructions:u," in s]
        rss_vals = [int(s.split(",")[0]) for s in p.stderr.splitlines() if ",RSS," in s]
        if len(ins_vals) != 1 or len(rss_vals) != 1:
            raise BenchmarkError(f"unexpected perf/time stderr: {p.stderr[:400]!r}")
        return p.stdout, (ins_vals[0], rss_vals[0], secs)


def measure(binary, path, entries, shared):
    stdout, measures = process(binary, path, workload(entries, shared))
    if not stdout.startswith("[(") or not stdout.rstrip().endswith(")]"):
        raise ValueError(stdout[:250])
    out = stdout.strip()[2:-2].lstrip()
    decoder = json.JSONDecoder(strict=False)
    for name, reference in entries.items():
        result, end = decoder.raw_decode(out)
        if result != reference:
            raise ValueError(f"{name}: compiled program differs")
        out = out[end:].lstrip()
    if out:
        raise ValueError(f"unrequested compiler output: {out[:250]}")
    return measures


def ordinary(binary, runs):
    path = RELAY_MODULE
    shared = (ROOT / "examples/relay/own_programs.metta").read_text()
    parse = "(guest:book (document:text &source))"
    setup = f"!(bind! &book {parse})"
    if shared.count(setup) != 1 or shared.count("&book") != 3:
        raise ValueError("the two entry selections have changed")
    fresh = shared.replace(setup, "").replace("&book", parse)
    modes = [("fresh", fresh), ("shared", shared)]
    samples = {name: [] for name, _ in modes}
    expected = None
    for i in range(runs):
        for mode, source in (modes if i % 2 == 0 else reversed(modes)):
            out, measures = process(binary, path, source)
            if (len(out.splitlines()) != 13 or out.count("(Rejected article)") != 6 or
                    "[(Resumed Wait (Answer (succ (succ zero)) (Read zero (succ zero) Start)) True)]" not in out or
                    "[(Order 2 1 (Rejected article) True (Both (Answer (succ zero) Start) " not in out):
                raise ValueError(f"{mode}: expected recursion, suspension and replay controls: {out[:250]}")
            if expected is not None and out != expected:
                raise ValueError("guest observations changed between runs")
            expected = out
            samples[mode].append(measures)
    print("session mode instructions:u RSS(KiB) seconds")
    for mode, rows in samples.items():
        ins, rss, sec = map(median, zip(*rows))
        print("ordinary", mode, ins, rss, f"{sec:.4f}")


# ---------------------------------------------------------------------------
# Full --ordinary --full Workload: 8 Real Multi-Clause Pattern Queries
# ---------------------------------------------------------------------------
# Each query translates real source equations via guest:program, discovers a
# proof against Ordinary or ArgumentFirst, replays the exact claim, and checks
# rejection of an altered claim, emitting actual Frontiers / Wait keys / Reads
# for independent Python verification.

QUERY_NAMES: tuple[str, ...] = (
    "nested_deep_route",
    "overlap_split_mult",
    "mutual_pair_bool_nat",
    "suspend_resume_combine",
    "nested_held_vs_case",
    "overlap_order_demand",
    "shadow_and_case_commit",
    "suspend_overlap_rev",
)

# Shared equation sources used both by the independent pre-credit oracle check
# and inside each query's source translation step.
EQ_Q1 = """(quote (
  (= (deep (Pair (Pair True (succ (succ $k))) (Pair False (Pair $a $b)))) (Pair $k (Pair $b $a)))
  (= (route True (Pair $a $b) zero) $a)
  (= (route True (Pair $a $b) (succ $k)) (route False (Pair $b $a) $k))
  (= (route False (Pair $a $b) zero) $b)
  (= (route False (Pair $a $b) (succ $k)) (route True (Pair $a $b) $k))))"""
GOAL_Q1 = "(quote (Pair (deep (Pair (Pair True (succ (succ zero))) (Pair False (Pair (succ zero) True)))) (route True (Pair zero True) (succ (succ zero)))))"

EQ_Q2 = """(quote (
  (= (split zero) zero)
  (= (split (succ $k)) (split $k))
  (= (split (succ $k)) (succ (split $k)))))"""
GOAL_Q2 = "(quote (split (succ (succ zero))))"

EQ_Q3 = """(quote (
  (= (ping (Pair True zero)) True)
  (= (ping (Pair True (succ $k))) (pong (Pair False $k)))
  (= (pong (Pair False zero)) False)
  (= (pong (Pair False (succ $k))) (ping (Pair True $k)))))"""
GOAL_Q3 = "(quote (Pair (ping (Pair True (succ (succ zero)))) (ping (Pair True (succ (succ (succ zero)))))))"

EQ_Q4 = """(quote (
  (= (combine True zero) zero)
  (= (combine True (succ $k)) $k)
  (= (combine False (Pair $a $b)) (Pair $b $a))))"""

EQ_Q5 = """(quote (
  (= (nested (Pair True (succ $k))) $k)
  (= (nested (Pair False $x)) (Pair $x zero))))"""
GOAL_Q5_HELD = "(quote (nested (Pair True zero)))"
GOAL_Q5_CASE = "(quote (case (Pair True zero) (((Pair True (succ $k)) $k) ((Pair False $x) $x))))"

EQ_Q6 = """(quote (
  (= (ov $x True) (Pair zero $x))
  (= (ov zero $y) (Pair (succ zero) $y))))"""
GOAL_Q6_BOTH = "(quote (ov zero True))"
GOAL_Q6_ORD = "(quote (ov (amb zero (succ zero)) (empty)))"

EQ_Q7 = """(quote (
  (= (sh-nest (Pair $a (succ $b))) (let $a (succ $a) (App (fn sh-nest (sh-nest $b)) (fn v (Pair $a v)))))))"""
GOAL_Q7_SH = "(quote (sh-nest (Pair zero (succ zero))))"
GOAL_Q7_CC = "(quote (case zero ((zero (empty)) ($x (succ $x)))))"


def query_expr(index: int, entry: str) -> str:
    """Return the MeTTa expression for query index (0..7) assuming $id and $ask
    are bound to the active Guest service."""
    b = BUDGET
    if index == 0:
        return f"""(let* (((Program $p) (guest:program (Equations {EQ_Q1}) {GOAL_Q1}))
        ((Inferred $k (run $w $r $c $ans) $art) ($ask (quote (Query Infer (run EmptyTable Start $p) {b}))))
        ($pos (== ($ask (quote (Query (Replay $art) (run EmptyTable Start $p $ans) {b}))) (Checked $id)))
        ($neg ($ask (quote (Query (Replay $art) (run EmptyTable Start $p (Answer (Pair (Pair zero (Pair True (succ zero))) False) Start)) {b})))))
   (Q1 $ans $pos $neg))"""
    if index == 1:
        return f"""(let* (((Program $p) (guest:program (Equations {EQ_Q2}) {GOAL_Q2}))
        ((Inferred $k (run $w $r $c $ans) $art) ($ask (quote (Query Infer (run EmptyTable Start $p) {b}))))
        ($pos (== ($ask (quote (Query (Replay $art) (run EmptyTable Start $p $ans) {b}))) (Checked $id)))
        ($neg ($ask (quote (Query (Replay $art) (run EmptyTable Start $p (Both (Answer zero Start) (Answer (succ zero) Start))) {b})))))
   (Q2 $ans $pos $neg))"""
    if index == 2:
        return f"""(let* (((Program $p) (guest:program (Equations {EQ_Q3}) {GOAL_Q3}))
        ((Inferred $k (run $w $r $c $ans) $art) ($ask (quote (Query Infer (run EmptyTable Start $p) {b}))))
        ($pos (== ($ask (quote (Query (Replay $art) (run EmptyTable Start $p $ans) {b}))) (Checked $id)))
        ($neg ($ask (quote (Query (Replay $art) (run EmptyTable Start $p (Answer (Pair False True) Start)) {b})))))
   (Q3 $ans $pos $neg))"""
    if index == 3:
        return f"""(let* (((Program (LetValue $fn $ig)) (guest:program (Equations {EQ_Q4}) (quote zero)))
        ($prog (quote (Call (Call $fn (AskFor zero (fn a (Return a)))) (AskFor (succ zero) (fn b (Return b))))))
        ((Inferred $k1 (run $w1 Start $c1 $wait) $wpr) ($ask (quote (Query Infer (run EmptyTable Start $prog) {b}))))
        ($fresh (quote (Bind zero False (Bind (succ zero) (Pair zero True) EmptyTable))))
        ($stale (quote (Bind zero True (Bind (succ zero) (Pair zero True) EmptyTable))))
        ((Inferred $k2 $rgoal $rpr) ($ask (quote (Query Infer (revisit EmptyTable $prog $wait $fresh) {b}))))
        ($rans (index-atom $rgoal 5))
        ($pos (== ($ask (quote (Query (Replay $rpr) $rgoal {b}))) (Checked $id)))
        ($neg ($ask (quote (Query (Replay $rpr) (revisit EmptyTable $prog $wait $stale $rans) {b})))))
   (Q4 (index-atom $wait 1) $rans $pos $neg))"""
    if index == 4:
        return f"""(let* (((Program $p1) (guest:program (Equations {EQ_Q5}) {GOAL_Q5_HELD}))
        ((Program $p2) (guest:program {GOAL_Q5_CASE}))
        ((Inferred $k1 (run $w1 $r1 $c1 $a1) $pr1) ($ask (quote (Query Infer (run EmptyTable Start $p1) {b}))))
        ((Inferred $k2 (run $w2 $r2 $c2 $a2) $pr2) ($ask (quote (Query Infer (run EmptyTable Start $p2) {b}))))
        ($pos1 (== ($ask (quote (Query (Replay $pr1) (run EmptyTable Start $p1 $a1) {b}))) (Checked $id)))
        ($pos2 (== ($ask (quote (Query (Replay $pr2) (run EmptyTable Start $p2 $a2) {b}))) (Checked $id)))
        ($neg1 ($ask (quote (Query (Replay $pr1) (run EmptyTable Start $p1 (NoneLeft Start)) {b}))))
        ($neg2 ($ask (quote (Query (Replay $pr2) (run EmptyTable Start $p2 (Answer zero Start)) {b})))))
   (Q5 $a1 $a2 (Pair $pos1 $pos2) (Pair $neg1 $neg2)))"""
    if index == 5:
        wrong_ord = "(NoneLeft Start)" if entry == "Ordinary" else "(Both (NoneLeft Start) (NoneLeft Start))"
        return f"""(let* (((Program $p1) (guest:program (Equations {EQ_Q6}) {GOAL_Q6_BOTH}))
        ((Program $p2) (guest:program (Equations {EQ_Q6}) {GOAL_Q6_ORD}))
        ((Inferred $k1 (run $w1 $r1 $c1 $a1) $pr1) ($ask (quote (Query Infer (run EmptyTable Start $p1) {b}))))
        ((Inferred $k2 (run $w2 $r2 $c2 $a2) $pr2) ($ask (quote (Query Infer (run EmptyTable Start $p2) {b}))))
        ($pos1 (== ($ask (quote (Query (Replay $pr1) (run EmptyTable Start $p1 $a1) {b}))) (Checked $id)))
        ($pos2 (== ($ask (quote (Query (Replay $pr2) (run EmptyTable Start $p2 $a2) {b}))) (Checked $id)))
        ($neg1 ($ask (quote (Query (Replay $pr1) (run EmptyTable Start $p1 (Both (Answer (Pair (succ zero) True) Start) (Answer (Pair zero zero) Start))) {b}))))
        ($neg2 ($ask (quote (Query (Replay $pr2) (run EmptyTable Start $p2 {wrong_ord}) {b})))))
   (Q6 $a1 $a2 (Pair $pos1 $pos2) (Pair $neg1 $neg2)))"""
    if index == 6:
        return f"""(let* (((Program $p1) (guest:program (Equations {EQ_Q7}) {GOAL_Q7_SH}))
        ((Program $p2) (guest:program {GOAL_Q7_CC}))
        ((Inferred $k1 (run $w1 $r1 $c1 $a1) $pr1) ($ask (quote (Query Infer (run EmptyTable Start $p1) {b}))))
        ((Inferred $k2 (run $w2 $r2 $c2 $a2) $pr2) ($ask (quote (Query Infer (run EmptyTable Start $p2) {b}))))
        ($pos1 (== ($ask (quote (Query (Replay $pr1) (run EmptyTable Start $p1 $a1) {b}))) (Checked $id)))
        ($pos2 (== ($ask (quote (Query (Replay $pr2) (run EmptyTable Start $p2 $a2) {b}))) (Checked $id)))
        ($neg1 ($ask (quote (Query (Replay $pr1) (run EmptyTable Start $p1 (Answer (Pair zero (succ zero)) Start)) {b}))))
        ($neg2 ($ask (quote (Query (Replay $pr2) (run EmptyTable Start $p2 (Answer (succ zero) Start)) {b})))))
   (Q7 $a1 $a2 (Pair $pos1 $pos2) (Pair $neg1 $neg2)))"""
    if index == 7:
        return f"""(let* (((Program (LetValue $fn $ig)) (guest:program (Equations {EQ_Q6}) (quote zero)))
        ($prog (quote (Call (Call $fn (AskFor zero (fn a (Return a)))) (AskFor (succ zero) (fn b (Return b))))))
        ((Inferred $k1 (run $w1 Start $c1 $wait) $wpr) ($ask (quote (Query Infer (run EmptyTable Start $prog) {b}))))
        ($fresh (quote (Bind zero zero (Bind (succ zero) True EmptyTable))))
        ($miss (quote (Bind zero (succ zero) (Bind (succ zero) False EmptyTable))))
        ((Inferred $k2 $rgoal $rpr) ($ask (quote (Query Infer (revisit EmptyTable $prog $wait $fresh) {b}))))
        ($rans (index-atom $rgoal 5))
        ($pos (== ($ask (quote (Query (Replay $rpr) $rgoal {b}))) (Checked $id)))
        ($neg ($ask (quote (Query (Replay $rpr) (revisit EmptyTable $prog $wait $miss $rans) {b})))))
   (Q8 (index-atom $wait 1) $rans $pos $neg))"""
    raise BenchmarkError(f"query index out of range: {index}")


def parse_single_lines(stdout: str) -> list[Any]:
    rows: list[Any] = []
    for line in stdout.splitlines():
        s = line.strip()
        if not s:
            continue
        parsed = parse_sexps(s)
        if len(parsed) != 1 or not isinstance(parsed[0], tuple) or len(parsed[0]) != 1:
            raise BenchmarkError(f"unexpected Relay output line: {s!r}")
        rows.append(parsed[0][0])
    return rows


def preverify_oracle_and_direct_relay(binary: Path) -> dict[str, dict[str, Any]]:
    """Independently translate all 8 source programs, verify AST invariants,
    cross-check direct ordinary Relay answers/multiplicities, and compute the
    independent Python substitution-oracle truth table for both Ordinary and
    ArgumentFirst BEFORE crediting any benchmark timings."""
    nat = nat_sexp
    probe = f"""!(import! &self guest)
!(bind! &sp1 (new-space))
!(add-atom &sp1 (quote (= (deep (Pair (Pair True (succ (succ $k))) (Pair False (Pair $a $b)))) (Pair $k (Pair $b $a)))))
!(add-atom &sp1 (quote (= (route True (Pair $a $b) zero) $a)))
!(add-atom &sp1 (quote (= (route True (Pair $a $b) (succ $k)) (route False (Pair $b $a) $k))))
!(add-atom &sp1 (quote (= (route False (Pair $a $b) zero) $b)))
!(add-atom &sp1 (quote (= (route False (Pair $a $b) (succ $k)) (route True (Pair $a $b) $k))))
!(bind! &sp2 (new-space))
!(add-atom &sp2 (quote (= (split zero) zero)))
!(add-atom &sp2 (quote (= (split (succ $k)) (split $k))))
!(add-atom &sp2 (quote (= (split (succ $k)) (succ (split $k)))))
!(bind! &sp3 (new-space))
!(add-atom &sp3 (quote (= (ping (Pair True zero)) True)))
!(add-atom &sp3 (quote (= (ping (Pair True (succ $k))) (pong (Pair False $k)))))
!(add-atom &sp3 (quote (= (pong (Pair False zero)) False)))
!(add-atom &sp3 (quote (= (pong (Pair False (succ $k))) (ping (Pair True $k)))))
!(bind! &sp5 (new-space))
!(add-atom &sp5 (quote (= (nested (Pair True (succ $k))) $k)))
!(add-atom &sp5 (quote (= (nested (Pair False $x)) (Pair $x zero))))
!(bind! &sp6 (new-space))
!(add-atom &sp6 (quote (= (ov $x True) (Pair zero $x))))
!(add-atom &sp6 (quote (= (ov zero $y) (Pair (succ zero) $y))))
!(bind! &sp7 (new-space))
!(add-atom &sp7 (quote (= (sh-nest (Pair $a (succ $b))) (let $a (succ $a) (App (fn sh-nest (sh-nest $b)) (fn v (Pair $a v)))))))

!(OracleDirect
   (D1 (in &sp1 (Pair (deep (Pair (Pair True (succ (succ zero))) (Pair False (Pair (succ zero) True)))) (route True (Pair zero True) (succ (succ zero))))))
   (D2 (answers:values (reify (in &sp2 (split (succ (succ zero)))))))
   (D3 (in &sp3 (Pair (ping (Pair True (succ (succ zero)))) (ping (Pair True (succ (succ (succ zero))))))))
   (D5 (in &sp5 (nested (Pair True zero))) (answers:values (reify (case (Pair True zero) (((Pair True (succ $k)) $k) ((Pair False $x) $x))))))
   (D6 (answers:values (reify (in &sp6 (ov zero True)))) (answers:values (reify (in &sp6 (ov (amb zero (succ zero)) (empty))))))
   (D7 (in &sp7 (sh-nest (Pair zero (succ zero)))) (answers:values (reify (case zero ((zero (empty)) ($x (succ $x))))))))
!(OracleAst
   (A1 (guest:program (Equations {EQ_Q1}) {GOAL_Q1}))
   (A2 (guest:program (Equations {EQ_Q2}) {GOAL_Q2}))
   (A3 (guest:program (Equations {EQ_Q3}) {GOAL_Q3}))
   (A4 (guest:program (Equations {EQ_Q4}) (quote zero)))
   (A5 (guest:program (Equations {EQ_Q5}) {GOAL_Q5_HELD}) (guest:program {GOAL_Q5_CASE}) (guest:program (Equations {EQ_Q5}) (quote nested)))
   (A6 (guest:program (Equations {EQ_Q6}) {GOAL_Q6_BOTH}) (guest:program (Equations {EQ_Q6}) {GOAL_Q6_ORD}) (guest:program (Equations {EQ_Q6}) (quote zero)))
   (A7 (guest:program (Equations {EQ_Q7}) {GOAL_Q7_SH}) (guest:program {GOAL_Q7_CC})))
"""
    with tempfile.TemporaryDirectory() as work:
        pfile = Path(work) / "preverify.metta"
        pfile.write_text(probe, encoding="utf-8")
        proc = subprocess.run(
            [str(binary), "--quiet", "--lang", "relay", str(pfile)],
            cwd=work, text=True, capture_output=True, check=False, timeout=90,
        )
        if proc.returncode != 0:
            raise BenchmarkError(f"pre-verification failed: {proc.stderr[:400]!r}")
    rows = parse_single_lines(proc.stdout)
    if len(rows) != 2 or rows[0][0] != "OracleDirect" or rows[1][0] != "OracleAst":
        raise BenchmarkError(f"unexpected pre-verification rows: {rows!r}")
    direct = {r[0]: r[1:] for r in rows[0][1:]}
    asts = {r[0]: r[1:] for r in rows[1][1:]}

    # Check every compiled Program AST for strict constructor & closedness invariants.
    for key, progs in asts.items():
        for prog in progs:
            if not (isinstance(prog, tuple) and len(prog) == 2 and prog[0] == "Program"):
                raise BenchmarkError(f"AST {key} failed to compile: {prog!r}")
            _oracle.verify_program_ast(prog[1])

    # Build AskFor programs for Q4 and Q8 from their compiled LetValue Recs.
    comb_fn = asts["A4"][0][1][1]
    ov_fn = asts["A6"][2][1][1]
    ask_q4 = ("Call", ("Call", comb_fn, ("AskFor", "zero", ("Lam", ("Return", ("idx", 0))))),
              ("AskFor", nat(1), ("Lam", ("Return", ("idx", 0)))))
    ask_q8 = ("Call", ("Call", ov_fn, ("AskFor", "zero", ("Lam", ("Return", ("idx", 0))))),
              ("AskFor", nat(1), ("Lam", ("Return", ("idx", 0)))))

    # Verify direct ordinary Relay matches independent math expectations.
    exp_d1 = ("Pair", ("Pair", "zero", ("Pair", True, nat(1))), True)
    exp_d2_ms = multiset(["zero", nat(1), nat(1), nat(2)])
    exp_d3 = ("Pair", True, False)
    exp_d6_ms = multiset([("Pair", "zero", "zero"), ("Pair", nat(1), True)])
    exp_d7 = ("Pair", nat(1), "zero")
    if datum_key(direct["D1"]) != datum_key((exp_d1,)):
        raise BenchmarkError(f"D1 direct mismatch: {direct['D1']!r}")
    if multiset(direct["D2"][0]) != exp_d2_ms:
        raise BenchmarkError(f"D2 direct multiplicity mismatch: {direct['D2']!r}")
    if datum_key(direct["D3"]) != datum_key((exp_d3,)):
        raise BenchmarkError(f"D3 direct mismatch: {direct['D3']!r}")
    if datum_key(direct["D5"]) != datum_key((("nested", ("Pair", True, "zero")), ())):
        raise BenchmarkError(f"D5 direct mismatch: {direct['D5']!r}")
    if multiset(direct["D6"][0]) != exp_d6_ms or direct["D6"][1] != ():
        raise BenchmarkError(f"D6 direct mismatch: {direct['D6']!r}")
    if datum_key(direct["D7"]) != datum_key((exp_d7, ())):
        raise BenchmarkError(f"D7 direct mismatch: {direct['D7']!r}")

    truth: dict[str, dict[str, Any]] = {}
    for entry in ("Ordinary", "ArgumentFirst"):
        af = entry == "ArgumentFirst"
        q1_ans = _oracle.eval_program(asts["A1"][0][1], arg_first=af)
        q2_ans = _oracle.eval_program(asts["A2"][0][1], arg_first=af)
        q3_ans = _oracle.eval_program(asts["A3"][0][1], arg_first=af)
        q4_wait = _oracle.eval_program(ask_q4, world={}, arg_first=af)
        q4_rev = _oracle.eval_resume({"zero": False, nat(1): ("Pair", "zero", True)}, q4_wait, arg_first=af)
        q5_held = _oracle.eval_program(asts["A5"][0][1], arg_first=af)
        q5_case = _oracle.eval_program(asts["A5"][1][1], arg_first=af)
        q5_rec = _oracle.eval_program(asts["A5"][2][1], arg_first=af)[1]
        q6_both = _oracle.eval_program(asts["A6"][0][1], arg_first=af)
        q6_ord = _oracle.eval_program(asts["A6"][1][1], arg_first=af)
        q7_sh = _oracle.eval_program(asts["A7"][0][1], arg_first=af)
        q7_cc = _oracle.eval_program(asts["A7"][1][1], arg_first=af)
        q8_wait = _oracle.eval_program(ask_q8, world={}, arg_first=af)
        q8_rev = _oracle.eval_resume({"zero": "zero", nat(1): True}, q8_wait, arg_first=af)

        # Cross-check oracle outputs against direct Relay & exact math.
        if q1_ans != ("Answer", exp_d1, "Start"):
            raise BenchmarkError(f"{entry} Q1 oracle mismatch: {q1_ans!r}")
        if multiset(_oracle.frontier_answers(q2_ans)) != exp_d2_ms:
            raise BenchmarkError(f"{entry} Q2 oracle multiplicity mismatch: {q2_ans!r}")
        if q3_ans != ("Answer", exp_d3, "Start"):
            raise BenchmarkError(f"{entry} Q3 oracle mismatch: {q3_ans!r}")
        exp_wait_key = nat(1) if af else "zero"
        if q4_wait[0] != "Wait" or q4_wait[1] != exp_wait_key:
            raise BenchmarkError(f"{entry} Q4 wait key mismatch: {q4_wait!r}")
        if q4_rev[0] != "Answer" or q4_rev[1] != ("Pair", True, "zero"):
            raise BenchmarkError(f"{entry} Q4 revisit mismatch: {q4_rev!r}")
        got_fn, got_args, inner_prog = _oracle.recover_held_call(q5_held[1])
        if got_fn != q5_rec or got_args != [("Pair", True, "zero")]:
            raise BenchmarkError(f"{entry} Q5 held recovery mismatch")
        if _oracle.eval_program(inner_prog, arg_first=af) != q5_held:
            raise BenchmarkError(f"{entry} Q5 held inner call not idempotent")
        if q5_case != ("NoneLeft", "Start"):
            raise BenchmarkError(f"{entry} Q5 case mismatch: {q5_case!r}")
        if _oracle.frontier_answers(q6_both) != [("Pair", "zero", "zero"), ("Pair", nat(1), True)]:
            raise BenchmarkError(f"{entry} Q6 overlap order mismatch: {q6_both!r}")
        exp_q6_ord = ("NoneLeft", "Start") if af else ("Both", ("NoneLeft", "Start"), ("NoneLeft", "Start"))
        if q6_ord != exp_q6_ord:
            raise BenchmarkError(f"{entry} Q6 demand separation mismatch: {q6_ord!r}")
        if q7_sh != ("Answer", exp_d7, "Start") or q7_cc != ("NoneLeft", "Start"):
            raise BenchmarkError(f"{entry} Q7 mismatch: {q7_sh!r}, {q7_cc!r}")
        if q8_wait[0] != "Wait" or q8_wait[1] != exp_wait_key:
            raise BenchmarkError(f"{entry} Q8 wait key mismatch: {q8_wait!r}")
        if _oracle.frontier_answers(q8_rev) != [("Pair", "zero", "zero"), ("Pair", nat(1), True)]:
            raise BenchmarkError(f"{entry} Q8 revisit overlap mismatch: {q8_rev!r}")

        rej = ("Rejected", "article")
        truth[entry] = {
            "Q1": ("Q1", q1_ans, True, rej),
            "Q2": ("Q2", q2_ans, True, rej),
            "Q3": ("Q3", q3_ans, True, rej),
            "Q4": ("Q4", exp_wait_key, q4_rev, True, rej),
            "Q5": ("Q5", q5_held, q5_case, ("Pair", True, True), ("Pair", rej, rej)),
            "Q6": ("Q6", q6_both, q6_ord, ("Pair", True, True), ("Pair", rej, rej)),
            "Q7": ("Q7", q7_sh, q7_cc, ("Pair", True, True), ("Pair", rej, rej)),
            "Q8": ("Q8", exp_wait_key, q8_rev, True, rej),
        }

    # Confirm Ordinary and ArgumentFirst are genuinely separated on Q4, Q6, and Q8!
    for qk in ("Q4", "Q6", "Q8"):
        if truth["Ordinary"][qk] == truth["ArgumentFirst"][qk]:
            raise BenchmarkError(f"expected Ordinary and ArgumentFirst to differ on {qk}")
    return truth


def build_stage_workloads(entry: str, truth: dict[str, Any]) -> list[tuple[str, str, list[Any]]]:
    """Isolate translation from source, book parse, compilation, service open,
    proof discovery, exact replay, and altered-claim rejection."""
    b = BUDGET
    q1_expected = truth["Q1"][1]
    rej = ("Rejected", "article")
    translate_8q = f"""!(import! &self guest)
!(Translated
   (car-atom (guest:program (Equations {EQ_Q1}) {GOAL_Q1}))
   (car-atom (guest:program (Equations {EQ_Q2}) {GOAL_Q2}))
   (car-atom (guest:program (Equations {EQ_Q3}) {GOAL_Q3}))
   (car-atom (guest:program (Equations {EQ_Q4}) (quote zero)))
   (car-atom (guest:program (Equations {EQ_Q5}) {GOAL_Q5_HELD}))
   (car-atom (guest:program {GOAL_Q5_CASE}))
   (car-atom (guest:program (Equations {EQ_Q6}) {GOAL_Q6_BOTH}))
   (car-atom (guest:program (Equations {EQ_Q7}) {GOAL_Q7_SH})))
"""
    discover_1q = f"""!(import! &self guest)
!(let* (((Guest $id $v $ask) (guest:open (document:text &source) "{entry}"))
        ((Program $p) (guest:program (Equations {EQ_Q1}) {GOAL_Q1}))
        ((Inferred $k (run $w $r $c $ans) $art) ($ask (quote (Query Infer (run EmptyTable Start $p) {b})))))
   (StageDiscover $ans))
"""
    replay_1q = f"""!(import! &self guest)
!(let* (((Guest $id $v $ask) (guest:open (document:text &source) "{entry}"))
        ((Program $p) (guest:program (Equations {EQ_Q1}) {GOAL_Q1}))
        ((Inferred $k (run $w $r $c $ans) $art) ($ask (quote (Query Infer (run EmptyTable Start $p) {b}))))
        ($pos (== ($ask (quote (Query (Replay $art) (run EmptyTable Start $p $ans) {b}))) (Checked $id))))
   (StageReplay $ans $pos))
"""
    full_1q = f"""!(import! &self guest)
!(let* (((Guest $id $v $ask) (guest:open (document:text &source) "{entry}"))
        ((Program $p) (guest:program (Equations {EQ_Q1}) {GOAL_Q1}))
        ((Inferred $k (run $w $r $c $ans) $art) ($ask (quote (Query Infer (run EmptyTable Start $p) {b}))))
        ($pos (== ($ask (quote (Query (Replay $art) (run EmptyTable Start $p $ans) {b}))) (Checked $id)))
        ($neg ($ask (quote (Query (Replay $art) (run EmptyTable Start $p (Answer (Pair (Pair zero (Pair True (succ zero))) False) Start)) {b})))))
   (StageFull $ans $pos $neg))
"""
    return [
        ("translate_source_8q", translate_8q, [("Translated",) + ("Program",) * 8]),
        ("parse_book", "!(import! &self guest)\n!(car-atom (guest:book (document:text &source)))\n", ["Book"]),
        ("compile_entry", f'!(import! &self guest)\n!(car-atom (guest:compile (document:text &source) "{entry}"))\n', ["Compiled"]),
        ("open_service", f'!(import! &self guest)\n!(car-atom (guest:open (document:text &source) "{entry}"))\n', ["Guest"]),
        ("discover_1q", discover_1q, [("StageDiscover", q1_expected)]),
        ("discover_replay_1q", replay_1q, [("StageReplay", q1_expected, True)]),
        ("discover_replay_reject_1q", full_1q, [("StageFull", q1_expected, True, rej)]),
    ]


def verify_output_rows(label: str, stdout: str, expected: list[Any]) -> None:
    got = parse_single_lines(stdout)
    if datum_key(got) != datum_key(expected):
        raise BenchmarkError(f"{label}: verified output mismatch\n  expected: {expected[:2]!r}\n  actual:   {got[:2]!r}")


def measure_session_once(
    binary: Path,
    entry: str,
    mode: str,
    count: int,
    truth: dict[str, Any],
) -> tuple[int, int, float]:
    """Run one complete session of `count` queries (translation + discovery +
    exact replay + altered-claim rejection), verifying every parsed output
    against the independent Python oracle before crediting its cost.

    Modes:
      - fresh_service   : N independent cold processes (1 guest:open + 1 query each),
                          summing instructions:u & seconds and taking max peak RSS
                          to stay strictly within workstation RAM at N=4 and N=8.
      - reused_prepared : 1 process with 1x guest:book -> 1x Prepare -> Nx Open.
      - reused_service  : 1 process with 1x guest:open reused across all N queries.
    """
    expected = [truth[f"Q{i + 1}"] for i in range(count)]
    if mode == "fresh_service":
        total_ins = 0
        max_rss = 0
        total_sec = 0.0
        for i in range(count):
            prog = "\n".join([
                "!(import! &self guest)",
                f'!(let (Guest $id $v $ask) (guest:open (document:text &source) "{entry}") {query_expr(i, entry)})',
            ]) + "\n"
            stdout, (ins, rss, sec) = process_file(binary, RELAY_MODULE_ABS, prog)
            verify_output_rows(f"{entry}/{mode}/N={count}/Q{i + 1}", stdout, [expected[i]])
            total_ins += ins
            max_rss = max(max_rss, rss)
            total_sec += sec
        return total_ins, max_rss, total_sec

    lines = ["!(import! &self guest)", "!(bind! &doc (document:text &source))"]
    if mode == "reused_prepared":
        lines.append("!(bind! &book (guest:book &doc))")
        lines.append(f'!(bind! &prep (let (Book $b) &book ($b (quote (Prepare "{entry}")))))')
        for i in range(count):
            lines.append(f"!(let* (((Prepared $p) &prep) ((Guest $id $v $ask) ($p Open))) {query_expr(i, entry)})")
    elif mode == "reused_service":
        lines.append(f'!(bind! &svc (guest:open &doc "{entry}"))')
        for i in range(count):
            lines.append(f"!(let (Guest $id $v $ask) &svc {query_expr(i, entry)})")
    else:
        raise BenchmarkError(f"unknown session mode: {mode!r}")

    stdout, measures = process_file(binary, RELAY_MODULE_ABS, "\n".join(lines) + "\n")
    verify_output_rows(f"{entry}/{mode}/N={count}", stdout, expected)
    return measures


def ordinary_full(
    binary: Path,
    runs: int,
    counts: list[int],
    entries: list[str],
    emit_json: bool,
) -> None:
    bin_sha = hashlib.sha256(binary.read_bytes()).hexdigest()[:16]
    mod_sha = hashlib.sha256(RELAY_MODULE_ABS.read_bytes()).hexdigest()[:16]

    # Pre-verify all 8 source translations, AST invariants, direct Relay answers
    # and Python substitution oracle expectations before crediting any cost.
    truth_by_entry = preverify_oracle_and_direct_relay(binary)

    stage_rows: list[dict[str, Any]] = []
    shared_stage_cache: dict[str, tuple[int, int, float]] = {}
    for entry in entries:
        for stage_name, prog, exp in build_stage_workloads(entry, truth_by_entry[entry]):
            if stage_name in ("translate_source_8q", "parse_book") and stage_name in shared_stage_cache:
                ins, rss, sec = shared_stage_cache[stage_name]
            else:
                samples: list[tuple[int, int, float]] = []
                for _ in range(runs):
                    stdout, meas = process_file(binary, RELAY_MODULE_ABS, prog)
                    verify_output_rows(f"{entry}/stage/{stage_name}", stdout, exp)
                    samples.append(meas)
                ins = int(median(s[0] for s in samples))
                rss = int(median(s[1] for s in samples))
                sec = float(median(s[2] for s in samples))
                if stage_name in ("translate_source_8q", "parse_book"):
                    shared_stage_cache[stage_name] = (ins, rss, sec)
            stage_rows.append({
                "entry": entry,
                "stage": stage_name,
                "instructions": ins,
                "peak_kib": rss,
                "seconds": round(sec, 4),
            })

    modes = ("fresh_service", "reused_prepared", "reused_service")
    session_rows: list[dict[str, Any]] = []
    for entry in entries:
        for n in counts:
            samples_by_mode: dict[str, list[tuple[int, int, float]]] = {m: [] for m in modes}
            for r in range(runs):
                order = modes if r % 2 == 0 else tuple(reversed(modes))
                for mode in order:
                    meas = measure_session_once(binary, entry, mode, n, truth_by_entry[entry])
                    samples_by_mode[mode].append(meas)
            for mode in modes:
                rows_m = samples_by_mode[mode]
                session_rows.append({
                    "entry": entry,
                    "queries": n,
                    "mode": mode,
                    "instructions": int(median(s[0] for s in rows_m)),
                    "peak_kib": int(median(s[1] for s in rows_m)),
                    "seconds": round(float(median(s[2] for s in rows_m)), 4),
                })

    if emit_json:
        print(json.dumps({
            "binary_sha16": bin_sha,
            "module_sha16": mod_sha,
            "runs": runs,
            "counts": counts,
            "entries": entries,
            "queries": list(QUERY_NAMES),
            "stages": stage_rows,
            "sessions": session_rows,
        }, indent=2))
        return

    print(f"# Relay.module ordinary full workload (runs={runs}, binary={bin_sha}, module={mod_sha})")
    print(f"# Queries (1..8): {', '.join(QUERY_NAMES)}")
    print()
    print("## Stage breakdown (whole-process medians)")
    print(f"{'entry':<14} {'stage':<26} {'instructions:u':>16} {'RSS(KiB)':>10} {'seconds':>9}")
    for r in stage_rows:
        print(
            f"{r['entry']:<14} {r['stage']:<26} {r['instructions']:>16,} "
            f"{r['peak_kib']:>10,} {r['seconds']:>9.4f}"
        )

    print()
    print("## Fresh vs reused service (translate + discovery + exact replay + altered refusal)")
    print(f"{'entry':<14} {'queries':>7} {'mode':<16} {'instructions:u':>16} {'RSS(KiB)':>10} {'seconds':>9} {'vs_fresh':>9}")
    fresh_ins = {
        (r["entry"], r["queries"]): r["instructions"]
        for r in session_rows if r["mode"] == "fresh_service"
    }
    for r in session_rows:
        base = fresh_ins[(r["entry"], r["queries"])]
        ratio = base / r["instructions"] if r["instructions"] else 0.0
        print(
            f"{r['entry']:<14} {r['queries']:>7} {r['mode']:<16} {r['instructions']:>16,} "
            f"{r['peak_kib']:>10,} {r['seconds']:>9.4f} {ratio:>8.2f}x"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--ordinary", action="store_true", help="run both Relay entries and replay their proofs")
    parser.add_argument(
        "--full",
        action="store_true",
        help="with --ordinary, run the full multi-clause pattern, overlap, mutual recursion and suspension workload",
    )
    parser.add_argument(
        "--counts",
        nargs="+",
        type=int,
        default=[1, 4, 8],
        help="query counts in 1..8 for --ordinary --full (default: 1 4 8)",
    )
    parser.add_argument(
        "--entries",
        nargs="+",
        choices=("Ordinary", "ArgumentFirst"),
        default=["Ordinary", "ArgumentFirst"],
        help="Relay.module entries for --ordinary --full (default: Ordinary ArgumentFirst)",
    )
    parser.add_argument("--json", action="store_true", help="emit JSON summary for --ordinary --full")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    for n in args.counts:
        if n < 1 or n > len(QUERY_NAMES):
            parser.error(f"each count in --counts must be in 1..{len(QUERY_NAMES)}")
    binary = args.binary.resolve(strict=True)
    if args.full or args.ordinary:
        if args.full:
            return ordinary_full(binary, args.runs, args.counts, args.entries, args.json)
        return ordinary(binary, args.runs)
    path = Path("examples/relay/RelayWorkshop.module")
    names = ("EchoService", "BumpService", "PlanBase", "FlagControl")
    images = compile_sources(binary, [(name, path, name) for name in names], projection="gslt:compile-transform")
    print("entries mode instructions:u RSS(KiB) seconds")
    for n in (1, 4):
        entries = {name: images[name] for name in names[:n]}
        for shared in (False, True):
            rows = [measure(binary, path, entries, shared) for _ in range(args.runs)]
            ins, rss, sec = map(median, zip(*rows))
            print(n, "shared" if shared else "fresh", ins, rss, f"{sec:.4f}", flush=True)


if __name__ == "__main__":
    try:
        main()
    except BenchmarkError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        raise SystemExit(1)
