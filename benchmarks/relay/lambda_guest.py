#!/usr/bin/env python3
"""Measure full cold and reused guest sessions for Lambda.module (untyped
lambda calculus with deterministic call-by-name weak-head evaluation).

Reports whole-process medians of retired user instructions (perf instructions:u),
peak resident memory (KiB), and wall-clock seconds across:
  1. Stage breakdown: parse (guest:book), compile (guest:compile), open
     (guest:open), scoped open (guest:scoped), single-query discovery vs
     discovery+replay, and the full lambda_guest.metta observation example.
  2. Cold vs reused sessions at N = 1, 4, 8 mixed CBN queries (each including
     discovery, exact positive replay, and altered-conclusion refusal):
       - cold_open             : fresh guest:open per query
       - reused_book_open      : 1x guest:book, Nx Open "CBN"
       - reused_open           : 1x guest:open, Nx queries + replays
       - reused_prepared_scoped: 1x guest:book -> Prepare -> Scoped (), Nx queries + replays

Every measured run verifies its exact output before crediting any timing.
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

ROOT = Path(__file__).resolve().parents[2]
OBS_DIR = ROOT / "examples/relay/observations"
MODULE_FILE = OBS_DIR / "Lambda.module"
EXAMPLE_FILE = OBS_DIR / "lambda_guest.metta"

sys.path.insert(0, str(ROOT / "tests/relay"))
from check_lambda_guest import CounterContext as _OracleContext, verify_example as _verify_example


class BenchmarkError(RuntimeError):
    """Raised when a measured workload fails output verification."""


# Eight diverse CBN weak-head queries covering closed combinators, Church
# encodings, CBN fixed points, capture-avoiding 1-var and 2-var open terms,
# finite cyclic & growing divergence observations, and rewrite proofs.
MIXED_QUERIES: tuple[tuple[str, str], ...] = (
    (
        "eval_ki_omega",
        """(let* (($i (quote (Abs (fn x x)))) ($k (quote (Abs (fn x (Abs (fn y x))))))
                  ($w (quote (Abs (fn x (Call x x))))) ($o (quote (Call $w $w)))
                  ($t (quote (Call (Call $k $i) $o)))
                  ((Inferred $id $cl $art) ($ask (quote (Query Infer (eval $t) 60000)))))
             (Q1 (== (index-atom $cl 2) $i)
                 (== ($ask (quote (Query (Replay $art) $cl 60000))) (Checked $id))
                 (== ($ask (quote (Query (Replay $art) (eval $t $k) 60000))) (Rejected article))))""",
    ),
    (
        "open_capture_1var",
        """(let* (($c (quote (WithVar (fn x (Close (Call (Abs (fn y (Abs (fn x y)))) x))))))
                  ($ok (quote (WithVar (fn x (Close (Abs (fn z x)))))))
                  ($bad (quote (WithVar (fn x (Close (Abs (fn z z)))))))
                  ((Inferred $id $cl $art) ($ask (quote (Query Infer (openEval $c) 60000)))))
             (Q2 (== (index-atom $cl 2) $ok)
                 (== ($ask (quote (Query (Replay $art) $cl 60000))) (Checked $id))
                 (== ($ask (quote (Query (Replay $art) (openEval $c $bad) 60000))) (Rejected article))))""",
    ),
    (
        "observe_omega_3",
        """(let* (($i (quote (Abs (fn x x)))) ($w (quote (Abs (fn x (Call x x))))) ($o (quote (Call $w $w)))
                  ($f (quote (Succ (Succ (Succ Zero)))))
                  ((Inferred $id $cl $art) ($ask (quote (Query Infer (observe $f $o) 60000)))))
             (Q3 (== (index-atom $cl 3) (quote (Pending $o)))
                 (== ($ask (quote (Query (Replay $art) $cl 60000))) (Checked $id))
                 (== ($ask (quote (Query (Replay $art) (observe $f $o (Value $o)) 60000))) (Rejected article))))""",
    ),
    (
        "proof_ki_omega",
        """(let* (($i (quote (Abs (fn x x)))) ($k (quote (Abs (fn x (Abs (fn y x))))))
                  ($w (quote (Abs (fn x (Call x x))))) ($o (quote (Call $w $w)))
                  ($t (quote (Call (Call $k $i) $o)))
                  ((Proved $id $pw) ($ask (quote (Proof Find "Term" $t ~>* $i 60000)))))
             (Q4 True
                 (== ($ask (quote (Proof (Replay $pw) "Term" $t ~>* $i 60000))) (Checked $id))
                 (== ($ask (quote (Proof (Replay $pw) "Term" $t ~>* $k 60000))) (Rejected witness))))""",
    ),
    (
        "open_capture_2var",
        """(let* (($c (quote (WithVar (fn x (WithVar (fn y
                    (Close (Call (Call (Abs (fn f (Abs (fn x (Call f x)))))
                                       (Abs (fn z (Call x z)))) y))))))))
                  ($ok (quote (WithVar (fn x (WithVar (fn y (Close (Call x y))))))))
                  ($bad (quote (WithVar (fn x (WithVar (fn y (Close (Call y x))))))))
                  ((Inferred $id $cl $art) ($ask (quote (Query Infer (openEval $c) 60000)))))
             (Q5 (== (index-atom $cl 2) $ok)
                 (== ($ask (quote (Query (Replay $art) $cl 60000))) (Checked $id))
                 (== ($ask (quote (Query (Replay $art) (openEval $c $bad) 60000))) (Rejected article))))""",
    ),
    (
        "observe_omega3_2",
        """(let* (($w3 (quote (Abs (fn x (Call (Call x x) x))))) ($o3 (quote (Call $w3 $w3)))
                  ($s2 (quote (Call (Call $o3 $w3) $w3))) ($f (quote (Succ (Succ Zero))))
                  ((Inferred $id $cl $art) ($ask (quote (Query Infer (observe $f $o3) 60000)))))
             (Q6 (== (index-atom $cl 3) (quote (Pending $s2)))
                 (== ($ask (quote (Query (Replay $art) $cl 60000))) (Checked $id))
                 (== ($ask (quote (Query (Replay $art) (observe $f $o3 (Value $s2)) 60000))) (Rejected article))))""",
    ),
    (
        "y_const_3steps",
        """(let* (($i (quote (Abs (fn x x))))
                  ($y (quote (Abs (fn f (Call (Abs (fn x (Call f (Call x x)))) (Abs (fn x (Call f (Call x x)))))))))
                  ($yc (quote (Call $y (Abs (fn r (Abs (fn x x)))))))
                  ($f (quote (Succ (Succ (Succ Zero)))))
                  ((Inferred $id $cl $art) ($ask (quote (Query Infer (observe $f $yc) 60000)))))
             (Q7 (== (index-atom $cl 3) (quote (Value $i)))
                 (== ($ask (quote (Query (Replay $art) $cl 60000))) (Checked $id))
                 (== ($ask (quote (Query (Replay $art) (observe $f $yc (Pending $i)) 60000))) (Rejected article))))""",
    ),
    (
        "steps_skk_i",
        """(let* (($i (quote (Abs (fn x x)))) ($k (quote (Abs (fn x (Abs (fn y x))))))
                  ($s (quote (Abs (fn x (Abs (fn y (Abs (fn z (Call (Call x z) (Call y z))))))))))
                  ($t (quote (Call (Call (Call $s $k) $k) $i)))
                  ($f (quote (Succ (Succ (Succ (Succ (Succ Zero)))))))
                  ((Inferred $id $cl $art) ($ask (quote (Query Infer (steps $f $t) 60000)))))
             (Q8 (== (index-atom $cl 3) $i)
                 (== ($ask (quote (Query (Replay $art) $cl 60000))) (Checked $id))
                 (== ($ask (quote (Query (Replay $art) (steps $f $t $k) 60000))) (Rejected article))))""",
    ),
)


def build_stage_workloads(verified_example_lines: list[str]) -> list[tuple[str, str | Path, list[str]]]:
    q1_discover = """!(import! &self guest)
!(let* (((Book $b) (guest:book (document:text &source)))
        ((Prepared $p) ($b (quote (Prepare "CBN"))))
        ((Guest $id $v $ask) ($p Open))
        ($i (quote (Abs (fn x x)))) ($k (quote (Abs (fn x (Abs (fn y x))))))
        ($w (quote (Abs (fn x (Call x x))))) ($o (quote (Call $w $w)))
        ($t (quote (Call (Call $k $i) $o)))
        ((Inferred $key $cl $art) ($ask (quote (Query Infer (eval $t) 60000)))))
   (StageOK (== $id $key) (== (index-atom $cl 2) $i)))
"""
    q1_discover_replay = """!(import! &self guest)
!(let* (((Book $b) (guest:book (document:text &source)))
        ((Prepared $p) ($b (quote (Prepare "CBN"))))
        ((Guest $id $v $ask) ($p Open))
        ($i (quote (Abs (fn x x)))) ($k (quote (Abs (fn x (Abs (fn y x))))))
        ($w (quote (Abs (fn x (Call x x))))) ($o (quote (Call $w $w)))
        ($t (quote (Call (Call $k $i) $o)))
        ((Inferred $key $cl $art) ($ask (quote (Query Infer (eval $t) 60000)))))
   (StageOK (== $id $key)
            (== (index-atom $cl 2) $i)
            (== ($ask (quote (Query (Replay $art) $cl 60000))) (Checked $id))
            (== ($ask (quote (Query (Replay $art) (eval $t $k) 60000))) (Rejected article))))
"""
    return [
        ("parse_book", '!(import! &self guest)\n!(car-atom (guest:book (document:text &source)))\n', ["[Book]"]),
        ("compile", '!(import! &self guest)\n!(car-atom (guest:compile (document:text &source) "CBN"))\n', ["[Compiled]"]),
        ("open_empty", '!(import! &self guest)\n!(car-atom (guest:open (document:text &source) "CBN"))\n', ["[Guest]"]),
        ("scoped_empty", '!(import! &self guest)\n!(car-atom (guest:scoped (document:text &source) "CBN" ()))\n', ["[Guest]"]),
        ("open_1q_discover", q1_discover, ["[(StageOK True True)]"]),
        ("open_1q_replay", q1_discover_replay, ["[(StageOK True True True True)]"]),
        ("full_observations", EXAMPLE_FILE, verified_example_lines),
    ]


def build_session_workload(mode: str, count: int) -> tuple[str, list[str]]:
    selected = MIXED_QUERIES[:count]
    expected = [f"[(Q{i + 1} True True True)]" for i in range(count)]
    lines = ["!(import! &self guest)", "!(bind! &doc (document:text &source))"]
    if mode == "cold_open":
        for _name, expr in selected:
            lines.append(f'!(let (Guest $g $v $ask) (guest:open &doc "CBN") {expr})')
    elif mode == "reused_book_open":
        lines.append("!(bind! &book (guest:book &doc))")
        for _name, expr in selected:
            lines.append(f'!(let* (((Book $b) &book) ((Guest $g $v $ask) ($b (quote (Open "CBN"))))) {expr})')
    elif mode == "reused_open":
        lines.append('!(bind! &svc (guest:open &doc "CBN"))')
        for _name, expr in selected:
            lines.append(f"!(let (Guest $g $v $ask) &svc {expr})")
    elif mode == "reused_prepared_scoped":
        lines.append("!(bind! &book (guest:book &doc))")
        lines.append('!(bind! &prep (let (Book $b) &book ($b (quote (Prepare "CBN")))))')
        lines.append("!(bind! &svc (let (Prepared $p) &prep ($p (quote (Scoped ())))))")
        for _name, expr in selected:
            lines.append(f"!(let (Guest $g $v $ask) &svc {expr})")
    else:
        raise BenchmarkError(f"Unknown mode: {mode!r}")
    return "\n".join(lines) + "\n", expected


def measure_once(
    binary: Path,
    workload: str | Path,
    expected: list[str],
    *,
    timeout: int = 180,
) -> tuple[int, int, float]:
    with tempfile.TemporaryDirectory() as work:
        if isinstance(workload, Path):
            prog_path = workload.resolve()
        else:
            prog_path = Path(work) / "bench.metta"
            prog_path.write_text(workload, encoding="utf-8")
        cmd = [
            "perf", "stat", "-x,", "-e", "instructions:u", "--",
            "/usr/bin/time", "-f", "peak=%M",
            str(binary), "--quiet", "--lang", "relay",
            "--relay-text", "source", str(MODULE_FILE.resolve()),
            str(prog_path),
        ]
        t0 = perf_counter()
        proc = subprocess.run(cmd, cwd=work, text=True, capture_output=True, timeout=timeout)
        elapsed = perf_counter() - t0
        if proc.returncode != 0:
            raise BenchmarkError(f"Benchmark run failed (rc={proc.returncode}): {proc.stderr[:400]!r}")
        out_lines = proc.stdout.splitlines()
        if out_lines != expected:
            raise BenchmarkError(f"Output mismatch:\n  expected={expected[:3]!r}...\n  got={out_lines[:3]!r}...")
        peak_vals: list[int] = []
        ins_vals: list[int] = []
        for raw_line in proc.stderr.splitlines():
            ln = raw_line.strip()
            if not ln:
                continue
            if ln.startswith("peak="):
                try:
                    peak_vals.append(int(ln[5:]))
                except ValueError as exc:
                    raise BenchmarkError(f"Malformed peak RSS line: {ln!r}") from exc
            elif ",instructions:u," in ln:
                first_col = ln.split(",", 1)[0].strip()
                try:
                    ins_vals.append(int(first_col))
                except ValueError as exc:
                    raise BenchmarkError(f"Non-numeric perf instructions:u counter: {ln!r}") from exc
            else:
                raise BenchmarkError(f"Unexpected stderr line during measured run: {ln!r}")
        if len(peak_vals) != 1 or len(ins_vals) != 1:
            raise BenchmarkError(f"Expected 1 peak and 1 perf line, got stderr: {proc.stderr[:400]!r}")
        return ins_vals[0], peak_vals[0], elapsed


def run_medians(
    binary: Path,
    workload: str | Path,
    expected: list[str],
    runs: int,
) -> tuple[int, int, float]:
    samples = [measure_once(binary, workload, expected) for _ in range(runs)]
    ins = int(median(s[0] for s in samples))
    rss = int(median(s[1] for s in samples))
    sec = float(median(s[2] for s in samples))
    return ins, rss, sec


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta", help="path to cetta executable")
    parser.add_argument("--runs", type=int, default=3, help="repetitions per cell (median reported)")
    parser.add_argument("--counts", nargs="+", type=int, default=[1, 4, 8], help="query counts in 1..8")
    parser.add_argument("--smoke", action="store_true", help="quick 1-run smoke on N=1,4")
    parser.add_argument("--json", action="store_true", help="emit machine-readable JSON summary")
    args = parser.parse_args()

    if args.runs < 1:
        parser.error("--runs must be >= 1")
    counts = [1, 4] if args.smoke else args.counts
    runs = 1 if args.smoke else args.runs
    for n in counts:
        if n < 1 or n > len(MIXED_QUERIES):
            parser.error(f"each count must be in 1..{len(MIXED_QUERIES)}")

    binary = args.binary.resolve(strict=True)
    bin_sha = hashlib.sha256(binary.read_bytes()).hexdigest()[:16]
    mod_sha = hashlib.sha256(MODULE_FILE.read_bytes()).hexdigest()[:16]

    # Independently verify the exact canonical output of lambda_guest.metta once
    # before crediting any full_observations timing.
    oracle_ctx = _OracleContext()
    verified_example_lines = _verify_example(binary, oracle_ctx)

    stage_results = []
    for name, wl, exp in build_stage_workloads(verified_example_lines):
        ins, rss, sec = run_medians(binary, wl, exp, runs)
        stage_results.append({"stage": name, "instructions": ins, "peak_kib": rss, "seconds": round(sec, 4)})

    modes = ("cold_open", "reused_book_open", "reused_open", "reused_prepared_scoped")
    session_results = []
    for n in counts:
        for mode in modes:
            wl, exp = build_session_workload(mode, n)
            ins, rss, sec = run_medians(binary, wl, exp, runs)
            row = {"queries": n, "mode": mode, "instructions": ins, "peak_kib": rss, "seconds": round(sec, 4)}
            session_results.append(row)

    if args.json:
        print(json.dumps({
            "binary_sha16": bin_sha,
            "module_sha16": mod_sha,
            "runs": runs,
            "stages": stage_results,
            "sessions": session_results,
        }, indent=2))
        return 0

    print(f"# Lambda.module guest cost report (runs={runs}, binary={bin_sha}, module={mod_sha})")
    print()
    print("## Stage breakdown (whole-process medians)")
    print(f"{'stage':<22} {'instructions:u':>16} {'peak_KiB':>10} {'seconds':>9}")
    for r in stage_results:
        print(f"{r['stage']:<22} {r['instructions']:>16,} {r['peak_kib']:>10,} {r['seconds']:>9.4f}")

    print()
    print("## Cold vs reused sessions (discovery + positive replay + altered refusal)")
    print(f"{'queries':>7} {'mode':<24} {'instructions:u':>16} {'peak_KiB':>10} {'seconds':>9} {'vs_cold_ins':>12}")
    cold_by_n = {r["queries"]: r for r in session_results if r["mode"] == "cold_open"}
    for r in session_results:
        cold_ins = cold_by_n[r["queries"]]["instructions"]
        ratio = cold_ins / r["instructions"] if r["instructions"] else 0.0
        print(
            f"{r['queries']:>7} {r['mode']:<24} {r['instructions']:>16,} "
            f"{r['peak_kib']:>10,} {r['seconds']:>9.4f} {ratio:>11.2f}x"
        )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except BenchmarkError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        raise SystemExit(1)
