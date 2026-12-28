#!/usr/bin/env python3
"""Hardware-measured speed & parity benchmark comparing native --lang rhocalc
against the generically derived 4-rule multiset Transform presentation from
tests/tcalc/modules/gslt/Rho.module across all strict-core programs in
benchmarks/rho/.

Accounts transparently for every directory under benchmarks/rho/ (strict-core
parameterized families, strict-core fixed-size MeTTa-synthesized examples,
and non-core rhometta/extended directories), verifies residual parity at N1,
measures hardware user instructions (`perf stat -x, -e instructions:u`) and
wall-clock time sequentially (one cetta process at a time), and computes
empirical asymptotic growth exponents alpha = log(I2/I1) / log(N2/N1).
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from typing import Callable, Dict, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parents[2]
TCALC_TESTS_DIR = ROOT / "tests/tcalc"
if str(TCALC_TESTS_DIR) not in sys.path:
    sys.path.insert(0, str(TCALC_TESTS_DIR))

import check_rho_soup_parity as parity  # noqa: E402

BENCH_RHO_DIR = ROOT / "benchmarks/rho"


# ---------------------------------------------------------------------------
# Complete classification of benchmarks/rho/
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BenchSpec:
    name: str
    group: str            # "param_gen", "param_gen_alias", "fixed_active", "fixed_inert"
    n1: int
    n2: int
    nondet: bool
    note: str
    gen_mrho: Optional[Callable[[int], str]] = None


def _gen_finite_replication(n: int) -> str:
    lines = ["(rho:par"]
    for i in range(n):
        lines.append(f"  (rho:recv $topic $msg (rho:send $sink{i} (rho:drop $msg)))")
    for i in range(n):
        lines.append(f"  (rho:send $topic (rho:send $payload{i} rho:nil))")
    lines.append(")")
    return "\n".join(lines) + "\n"


def _gen_iterated_workload(n: int) -> str:
    lines = ["(rho:par"]
    for i in range(n):
        lines.append(f"  (rho:recv $topic{i} $msg (rho:send $sink{i} (rho:drop $msg)))")
        lines.append(f"  (rho:send $topic{i} (rho:send $payload{i} rho:nil))")
    lines.append(")")
    return "\n".join(lines) + "\n"


def _gen_private_channel(n: int) -> str:
    lines = ["(rho:par"]
    for i in range(n):
        lines.append(f"  (rho:recv $private{i} $msg (rho:send $out{i} (rho:drop $msg)))")
        lines.append(f"  (rho:send $private{i} (rho:send $payload{i} rho:nil))")
    lines.append(")")
    return "\n".join(lines) + "\n"


def _gen_private_no_leak(n: int) -> str:
    lines = ["(rho:par"]
    for i in range(n):
        lines.append(f"  (rho:recv $private{i} $msg (rho:send $out{i} rho:nil))")
        lines.append(f"  (rho:send $private{i} (rho:send $hidden{i} rho:nil))")
    lines.append(")")
    return "\n".join(lines) + "\n"


def _gen_reflection_loader(n: int) -> str:
    lines = ["(rho:par"]
    for i in range(n):
        lines.append(f"  (rho:recv $loader{i} $code (rho:drop $code))")
        lines.append(f"  (rho:send $loader{i} (rho:send $out{i} (rho:send $payload{i} rho:nil)))")
    lines.append(")")
    return "\n".join(lines) + "\n"


def _gen_registry_client(n: int) -> str:
    lines = ["(rho:par"]
    for i in range(n):
        lines.append(f"  (rho:recv $serviceB{i} $msg (rho:send $resolved{i} (rho:drop $msg)))")
        lines.append(f"  (rho:send $serviceB{i} (rho:send $payload{i} rho:nil))")
    lines.append(")")
    return "\n".join(lines) + "\n"


def _gen_computed_payload(n: int) -> str:
    lines = ["(rho:par"]
    for i in range(n):
        lines.append(f"  (rho:send $out{i} (rho:send $head{i} (rho:send $tail{i} rho:nil)))")
    lines.append(")")
    return "\n".join(lines) + "\n"


def _gen_conditional_route(n: int) -> str:
    lines = ["(rho:par"]
    for i in range(n):
        lines.append(f"  (rho:send $fast{i} (rho:send $payload{i} rho:nil))")
    lines.append(")")
    return "\n".join(lines) + "\n"


def _gen_fresh_extrusion(n: int) -> str:
    lines = ["(rho:par"]
    for i in range(n):
        lines.append(f"  (rho:send $out{i} (rho:drop $private{i}))")
    lines.append(")")
    return "\n".join(lines) + "\n"


def _gen_threshold_quorum(n: int) -> str:
    lines = ["(rho:par"]
    for i in range(n):
        lines.append(f"  (rho:send $approved{i} (rho:send $quorum{i} rho:nil))")
    lines.append(")")
    return "\n".join(lines) + "\n"


STRICT_CORE_SPECS: List[BenchSpec] = [
    # 10 distinct parameterized strict-core families (upstream generate.sh)
    BenchSpec(
        "certificate-quorum", "param_gen", 32, 64, True,
        "upstream generate.sh (sizes.tsv 32/48/64); 4 task channels, ~2N/3 valid certs vs N auditors",
    ),
    BenchSpec(
        "comm-contention", "param_gen", 24, 40, True,
        "upstream generate.sh (sizes.tsv 24/32/40); N recvs x N sends on single hot channel",
    ),
    BenchSpec(
        "demand-index", "param_gen", 32, 64, True,
        "upstream generate.sh (sizes.tsv 32/48/64); N watches + N facts across 4 topics",
    ),
    BenchSpec(
        "fanout", "param_gen", 32, 64, False,
        "upstream generate.sh (sizes.tsv 32/64/96); 1 broadcast recv fanning out to N sinks",
    ),
    BenchSpec(
        "indexed-demand", "param_gen", 64, 128, True,
        "upstream generate.sh (sizes.tsv 64/128/256); N/4 watches + N/4 facts on topic0",
    ),
    BenchSpec(
        "job-queue-collector", "param_gen", 16, 32, True,
        "upstream generate.sh (sizes.tsv 16/32/64); N workers + N jobs + N-deep nested collector recv",
    ),
    BenchSpec(
        "pipeline-forward", "param_gen", 64, 128, False,
        "upstream generate.sh (sizes.tsv 32/64/96, scaled 2x at 64/128); linear chain of N forwarders",
    ),
    BenchSpec(
        "private-session", "param_gen", 32, 64, False,
        "upstream generate.sh (sizes.tsv 64/128/256, scaled 2x at 32/64); N nested 2-hop sessions",
    ),
    BenchSpec(
        "route-policy", "param_gen", 32, 64, False,
        "upstream generate.sh (sizes.tsv 32/64/96); ~2N/3 trusted forwarder edges + signals",
    ),
    BenchSpec(
        "route-synthesis", "param_gen", 32, 64, False,
        "upstream generate.sh (sizes.tsv 32/48/64); N chained forwarders + N simultaneous signals",
    ),
    # 3 parameterized strict-core siblings whose generate.sh emits byte-identical .mrho to comm-contention
    BenchSpec(
        "comm-frontier", "param_gen_alias", 24, 40, True,
        "upstream generate.sh (.mrho byte-identical to comm-contention; run.sh times lts:rho frontier)",
    ),
    BenchSpec(
        "hot-frontier", "param_gen_alias", 24, 40, True,
        "upstream generate.sh (.mrho byte-identical to comm-contention; run.sh times lts:rho + rhocalc)",
    ),
    BenchSpec(
        "hot-successors", "param_gen_alias", 24, 40, True,
        "upstream generate.sh (.mrho byte-identical to comm-contention; run.sh times rhocalc)",
    ),
    # 7 active fixed-size strict-core MeTTa-synthesized examples (no generate.sh; N-way scaled cleanly)
    BenchSpec(
        "finite-replication", "fixed_active", 16, 32, True,
        "example.metta (3 workers+signals on $topic), scaled N workers+signals on $topic",
        _gen_finite_replication,
    ),
    BenchSpec(
        "iterated-workload", "fixed_active", 16, 32, False,
        "example.metta (3 disjoint pub/sub pairs), scaled N disjoint pub/sub pairs",
        _gen_iterated_workload,
    ),
    BenchSpec(
        "private-channel", "fixed_active", 16, 32, False,
        "example.metta (strict-core $private0 forwarder; example.rho uses Rholang new), scaled N channels",
        _gen_private_channel,
    ),
    BenchSpec(
        "private-no-leak", "fixed_active", 16, 32, False,
        "example.metta (strict-core $private0 discard; example.rho uses Rholang new), scaled N channels",
        _gen_private_no_leak,
    ),
    BenchSpec(
        "reflection-loader", "fixed_active", 16, 32, False,
        "example.metta (reflective drop *code executes received send), scaled N independent loaders",
        _gen_reflection_loader,
    ),
    BenchSpec(
        "registry-lookup", "fixed_active", 16, 32, False,
        "example.metta (1 resolved client), scaled N independent resolved clients",
        _gen_registry_client,
    ),
    BenchSpec(
        "space-registry", "fixed_active", 16, 32, False,
        "example.metta (MeTTa-space lookup -> same strict-core rho term as registry-lookup), scaled N clients",
        _gen_registry_client,
    ),
    # 4 inert (0-COMM) fixed-size strict-core MeTTa-synthesized examples (control: parse + PPar heat + quiescence)
    BenchSpec(
        "computed-payload", "fixed_inert", 32, 64, False,
        "example.metta (0-COMM inert nested send), scaled N parallel inert sends",
        _gen_computed_payload,
    ),
    BenchSpec(
        "conditional-route", "fixed_inert", 32, 64, False,
        "example.metta (0-COMM inert routed send), scaled N parallel inert sends",
        _gen_conditional_route,
    ),
    BenchSpec(
        "fresh-extrusion", "fixed_inert", 32, 64, False,
        "example.metta (0-COMM strict-core dropped-name send; example.rho uses Rholang new), scaled N sends",
        _gen_fresh_extrusion,
    ),
    BenchSpec(
        "threshold-quorum", "fixed_inert", 32, 64, False,
        "example.metta (0-COMM inert quorum send), scaled N parallel inert sends",
        _gen_threshold_quorum,
    ),
]


EXTENDED_CLASSIFICATION: Dict[str, str] = {
    "rho-patterns": (
        "rhometta driver (rhometta:run) + out-of-core ground value (rho:val all3); "
        "also uses Meredith-Radestock rho:patterns:!recv name-passing encoding requiring dynamic @(*n)=n"
    ),
    "rho-reflective-server": (
        "rhometta driver (rhometta:run) + out-of-core ground value (rho:val served-one); "
        "also uses rho:patterns:!recv name-passing encoding requiring dynamic @(*n)=n"
    ),
    "rhometta-agi-showcase": "rhometta extension (rhometta:run, rhometta:eval, rho:val)",
    "rhometta-deployment-planner": "rhometta extension (rhometta:run, rhometta:eval, rho:val)",
    "rhometta-ecan-spreading": "rhometta extension (rhometta:run, rhometta:eval, rho:val)",
    "rhometta-eval-cell": "rhometta extension (rhometta:run, rhometta:eval, rho:val)",
    "rhometta-evidence-revision": "rhometta extension (rhometta:run, rhometta:eval, rho:val)",
    "rhometta-pln-deduction-farm": "rhometta extension (rhometta:run, rhometta:eval; only rhometta-* with generate.sh)",
    "rhometta-proof-search-mayset": "rhometta extension (rhometta:run, rhometta:eval may-set)",
    "rhometta-self-unfolding-prover": "rhometta extension (rhometta:run, rhometta:eval, rho:val)",
    "rhometta-type-inference": "rhometta extension (rhometta:run, rhometta:eval, rho:val)",
    "rhometta-type-inference-mayset": "rhometta extension (rhometta:run, rhometta:eval, rho:val, rho:patterns:!recv)",
    "rhometta-type-inference-nested": "rhometta extension (rhometta:run, rhometta:eval, rho:val, rho:patterns:!recv)",
    "rhometta-typed-bc": "rhometta extension (rhometta:run, rhometta:eval, rho:eval-payload, rho:val)",
}


# ---------------------------------------------------------------------------
# Inventory verification
# ---------------------------------------------------------------------------

def audit_benchmark_inventory() -> Tuple[List[str], List[Tuple[str, str]]]:
    actual_dirs = sorted(p.name for p in BENCH_RHO_DIR.iterdir() if p.is_dir())
    spec_names = {s.name for s in STRICT_CORE_SPECS}
    ext_names = set(EXTENDED_CLASSIFICATION.keys())
    overlap = spec_names & ext_names
    if overlap:
        raise AssertionError(f"overlap between strict-core and extended classifications: {overlap}")
    accounted = spec_names | ext_names
    missing = set(actual_dirs) - accounted
    extra = accounted - set(actual_dirs)
    if missing or extra:
        raise AssertionError(
            f"benchmarks/rho/ inventory mismatch: missing={sorted(missing)} extra={sorted(extra)}"
        )
    ext_rows = [(name, EXTENDED_CLASSIFICATION[name]) for name in sorted(ext_names)]
    return actual_dirs, ext_rows


# ---------------------------------------------------------------------------
# Residual parity verification (deterministic + nondeterministic invariants)
# ---------------------------------------------------------------------------

def _is_quiescent(proc: parity.Proc) -> bool:
    items = parity._flatten_par_items(proc)
    send_chans = {
        parity._alpha_key_name(it.chan, {}, 0, deep_struct=False)
        for it in items
        if isinstance(it, parity.Send)
    }
    recv_chans = {
        parity._alpha_key_name(it.chan, {}, 0, deep_struct=False)
        for it in items
        if isinstance(it, parity.Recv)
    }
    return len(send_chans & recv_chans) == 0


def _split_top_components(proc: parity.Proc) -> Tuple[Counter, Counter, Counter, Counter]:
    """Return (send_chans, send_payloads, recvs, others) multisets of canonical keys."""
    items = parity._flatten_par_items(proc)
    send_chans: Counter = Counter()
    send_payloads: Counter = Counter()
    recvs: Counter = Counter()
    others: Counter = Counter()
    for it in items:
        if isinstance(it, parity.Send):
            send_chans[parity._alpha_key_name(it.chan, {}, 0, deep_struct=False)] += 1
            send_payloads[parity._alpha_key_proc(it.payload, {}, 0, deep_struct=False)] += 1
        elif isinstance(it, parity.Recv):
            recvs[parity._alpha_key_proc(it, {}, 0, deep_struct=False)] += 1
        else:
            others[parity._alpha_key_proc(it, {}, 0, deep_struct=False)] += 1
    return send_chans, send_payloads, recvs, others


def _recv_channel_multiset(proc: parity.Proc) -> Counter:
    items = parity._flatten_par_items(proc)
    c: Counter = Counter()
    for it in items:
        if isinstance(it, parity.Recv):
            c[parity._alpha_key_name(it.chan, {}, 0, deep_struct=False)] += 1
    return c


def check_residual_parity(
    nat_ast: parity.Proc,
    der_ast: parity.Proc,
    *,
    nondet: bool,
) -> Tuple[str, str]:
    if parity.top_par_bag_key(nat_ast) == parity.top_par_bag_key(der_ast):
        return "EXACT_BAG", "identical top-level parallel bag"
    if not nondet:
        return "PARITY_GAP", "deterministic residual mismatch"
    if not _is_quiescent(nat_ast) or not _is_quiescent(der_ast):
        return "PARITY_GAP", "non-quiescent residual"
    n_sc, n_sp, n_rv, n_ot = _split_top_components(nat_ast)
    d_sc, d_sp, d_rv, d_ot = _split_top_components(der_ast)
    # In certificate-quorum, different valid auditors may remain unmatched while
    # the multiset of unmatched auditor *task channels*, delivered *payloads*,
    # and total output count match identically; in balanced contention benchmarks,
    # both send-channel multiset and payload multiset match identically.
    if n_ot != d_ot:
        return "PARITY_GAP", "non-send/recv component mismatch"
    if n_sp != d_sp:
        return "PARITY_GAP", "delivered payload multiset mismatch"
    if sum(n_sc.values()) != sum(d_sc.values()):
        return "PARITY_GAP", "output send count mismatch"
    if _recv_channel_multiset(nat_ast) != _recv_channel_multiset(der_ast):
        return "PARITY_GAP", "unmatched recv channel multiset mismatch"
    if n_sc == d_sc and n_rv == d_rv:
        return "VALID_BRANCH", "quiescent; identical output channels + payloads (different valid permutation)"
    return (
        "VALID_BRANCH",
        "quiescent; identical delivered payloads + unmatched-recv channels (different valid matching)",
    )


# ---------------------------------------------------------------------------
# Hardware perf stat measurement (strictly sequential)
# ---------------------------------------------------------------------------

@dataclass
class PerfMeasurement:
    instructions: int
    wall_s: float
    stdout: str
    stdout_bytes: int
    states: Optional[int] = None
    work: Optional[int] = None
    finished: Optional[bool] = None
    cycle: Optional[bool] = None


def _parse_tcalc_explored(stdout: str) -> Tuple[Optional[int], Optional[int], Optional[bool], Optional[bool]]:
    for ln in reversed(stdout.splitlines()):
        s = ln.strip()
        if s.startswith("(explored "):
            m_st = re.search(r"\(states (\d+)\)", s)
            m_wk = re.search(r"\(work (\d+)\)", s)
            m_fn = re.search(r"\(finished (true|false)\)", s)
            m_cy = re.search(r"\(cycle (true|false)\)", s)
            return (
                int(m_st.group(1)) if m_st else None,
                int(m_wk.group(1)) if m_wk else None,
                (m_fn.group(1) == "true") if m_fn else None,
                (m_cy.group(1) == "true") if m_cy else None,
            )
    return None, None, None, None


def run_perf_stat(
    cmd: Sequence[str],
    *,
    cwd: Path,
    repeats: int = 1,
    parse_tcalc: bool = False,
) -> PerfMeasurement:
    env = dict(os.environ)
    env["LC_ALL"] = "C"
    samples: List[PerfMeasurement] = []
    for _ in range(max(1, repeats)):
        t0 = time.monotonic()
        res = subprocess.run(
            ["perf", "stat", "-x,", "-e", "instructions:u", "--", *cmd],
            cwd=cwd,
            capture_output=True,
            text=True,
            env=env,
        )
        wall_s = time.monotonic() - t0
        if res.returncode != 0:
            raise RuntimeError(
                f"command failed (rc={res.returncode}): {cmd}\n"
                f"STDOUT:\n{res.stdout[:500]}\nSTDERR:\n{res.stderr[:500]}"
            )
        insns: Optional[int] = None
        for ln in res.stderr.splitlines():
            parts = ln.split(",")
            if len(parts) >= 3 and "instructions" in parts[2]:
                raw = parts[0].strip()
                if raw.isdigit():
                    insns = int(raw)
                    break
        if insns is None:
            raise RuntimeError(
                f"perf stat did not report instructions:u for {cmd}\nSTDERR:\n{res.stderr}"
            )
        st = wk = fin = cyc = None
        if parse_tcalc:
            st, wk, fin, cyc = _parse_tcalc_explored(res.stdout)
        samples.append(
            PerfMeasurement(
                instructions=insns,
                wall_s=wall_s,
                stdout=res.stdout,
                stdout_bytes=len(res.stdout.encode("utf-8")),
                states=st,
                work=wk,
                finished=fin,
                cycle=cyc,
            )
        )
    samples.sort(key=lambda m: m.instructions)
    return samples[len(samples) // 2]


def growth_exponent(v1: float, v2: float, n1: int, n2: int) -> float:
    if v1 <= 0 or v2 <= 0 or n1 <= 0 or n2 <= 0 or n1 == n2:
        return float("nan")
    return math.log(v2 / v1) / math.log(n2 / n1)


# ---------------------------------------------------------------------------
# Workload materialization
# ---------------------------------------------------------------------------

def materialize_mrho(spec: BenchSpec, size: int, out_dir: Path) -> Path:
    if spec.group in ("param_gen", "param_gen_alias"):
        gen_sh = BENCH_RHO_DIR / spec.name / "generate.sh"
        out = subprocess.check_output(
            ["bash", str(gen_sh), str(size), str(out_dir)],
            cwd=ROOT,
            text=True,
        ).strip()
        mrho_str = next((tok for tok in out.split("\t") if tok.endswith(".mrho")), None)
        if not mrho_str:
            raise RuntimeError(f"{gen_sh} did not emit a .mrho path: {out!r}")
        return Path(mrho_str)
    assert spec.gen_mrho is not None
    mrho_path = out_dir / f"{spec.name}_{size}.mrho"
    mrho_path.write_text(spec.gen_mrho(size), encoding="utf-8")
    return mrho_path


def extract_example_metta_mrho(runner: parity.CettaRunner, bench_name: str) -> str:
    """Evaluate benchmarks/rho/<name>/example.metta via --lang he to recover
    its exact synthesized strict-core .mrho term (matching CeTTa's parity runner)."""
    metta_path = BENCH_RHO_DIR / bench_name / "example.metta"
    _, stdout, _, _ = runner.run(["--quiet", "--lang", "he", str(metta_path)], cwd=ROOT)
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    for ln in reversed(lines):
        if ln.startswith("[") and ln.endswith("]"):
            inner = ln[1:-1].strip()
            if inner == "rho:nil" or inner.startswith("(rho:"):
                return inner
        if ln == "rho:nil" or ln.startswith("(rho:"):
            return ln
    raise RuntimeError(f"failed to extract strict-core .mrho from {metta_path}:\n{stdout}")


# ---------------------------------------------------------------------------
# Main benchmark orchestration
# ---------------------------------------------------------------------------

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path, default=None, help="Path to cetta executable")
    parser.add_argument("--work", type=Path, default=None, help="Optional working directory")
    parser.add_argument(
        "--archive-ref",
        type=str,
        default=None,
        help="Optional git ref to stage clean lib/langdef/tests/tcalc into the working directory",
    )
    parser.add_argument("--budget", type=int, default=50000000, help="tcalc work budget")
    parser.add_argument("--repeats", type=int, default=1, help="Measurements per point (median)")
    parser.add_argument(
        "--only",
        type=str,
        default=None,
        help="Optional comma-separated subset of benchmark names to run",
    )
    parser.add_argument("--json", type=Path, default=None, help="Optional JSON report path")
    args = parser.parse_args()

    all_dirs, ext_rows = audit_benchmark_inventory()
    cetta_bin = args.cetta if args.cetta is not None else parity.discover_default_cetta()

    selected = list(STRICT_CORE_SPECS)
    if args.only:
        wanted = {tok.strip() for tok in args.only.split(",") if tok.strip()}
        selected = [s for s in selected if s.name in wanted]
        if not selected:
            print(f"error: --only matched no strict-core benchmarks: {sorted(wanted)}", file=sys.stderr)
            return 2

    tmp_ctx = None
    if args.work is not None:
        work_dir = args.work.resolve()
        work_dir.mkdir(parents=True, exist_ok=True)
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="bench_rho_soup_")
        work_dir = Path(tmp_ctx.name)

    try:
        return _run_benchmarks(cetta_bin, work_dir, args, all_dirs, ext_rows, selected)
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def _run_benchmarks(
    cetta_bin: Path,
    work_dir: Path,
    args: argparse.Namespace,
    all_dirs: List[str],
    ext_rows: List[Tuple[str, str]],
    selected: List[BenchSpec],
) -> int:
    with parity.CettaRunner(cetta_bin, work_dir, args.archive_ref) as runner:
        rules_text = runner.derive_rho_rules()
        td = runner.temp_dir()

        print("=== DERIVED 4 .tcalc RULES (from tests/tcalc/modules/gslt/Rho.module) ===")
        print(rules_text.rstrip())

        # 1. Startup and parse-vs-execution baselines
        run_profile = f"observe=run;budget={args.budget}"
        nil_mrho = td / "baseline_nil.mrho"
        nil_mrho.write_text("rho:nil\n", encoding="utf-8")
        nil_tc = td / "baseline_nil.tcalc"
        nil_tc.write_text(f"{rules_text.rstrip()}\n(PZero)\n", encoding="utf-8")
        base_nat = run_perf_stat(
            [str(runner.cetta_bin), "--quiet", "--lang", "rhocalc", "--syntax", "mrho", str(nil_mrho)],
            cwd=runner.work_root,
            repeats=args.repeats,
        )
        base_der = run_perf_stat(
            [str(runner.cetta_bin), "--quiet", "--lang", "tcalc", "--profile", run_profile, str(nil_tc)],
            cwd=runner.work_root,
            repeats=args.repeats,
            parse_tcalc=True,
        )

        # Parse-only probe on pipeline-forward N=64
        pf64_mrho = materialize_mrho(
            next(s for s in STRICT_CORE_SPECS if s.name == "pipeline-forward"), 64, td
        )
        pf64_enc = parity.encode_rho_to_tcalc(parity.parse_and_elaborate(pf64_mrho.read_text(), "mrho"))
        pf64_tc = td / "pf64_parse_probe.tcalc"
        pf64_tc.write_text(f"{rules_text.rstrip()}\n{pf64_enc}\n", encoding="utf-8")
        parse_der = run_perf_stat(
            [str(runner.cetta_bin), "--quiet", "--lang", "tcalc", "--profile", "observe=run;budget=1", str(pf64_tc)],
            cwd=runner.work_root,
            repeats=1,
            parse_tcalc=True,
        )

        print(
            f"\n=== BASELINES ===\n"
            f"  startup rho:nil        native={base_nat.instructions/1e6:6.2f}M ({base_nat.wall_s*1e3:5.1f}ms) | "
            f"derived={base_der.instructions/1e6:6.2f}M ({base_der.wall_s*1e3:5.1f}ms)\n"
            f"  parse-only pf-64 (b=1) derived={parse_der.instructions/1e6:6.2f}M ({parse_der.wall_s*1e3:5.1f}ms)"
        )

        # 2. Verify verbatim example.metta parity for all 11 fixed-size strict-core benchmarks
        fixed_verbatim: List[Dict[str, object]] = []
        if not args.only:
            for spec in STRICT_CORE_SPECS:
                if spec.group not in ("fixed_active", "fixed_inert"):
                    continue
                mrho_text = extract_example_metta_mrho(runner, spec.name)
                mrho_file = td / f"verbatim_{spec.name}.mrho"
                mrho_file.write_text(mrho_text + "\n", encoding="utf-8")
                ast = parity.parse_and_elaborate(mrho_text, "mrho")
                enc = parity.encode_rho_to_tcalc(ast)
                tc_file = td / f"verbatim_{spec.name}.tcalc"
                tc_file.write_text(f"{rules_text.rstrip()}\n{enc}\n", encoding="utf-8")
                _, nat_out, _, _ = runner.run(
                    ["--quiet", "--lang", "rhocalc", "--syntax", "mrho", str(mrho_file)]
                )
                _, der_out, _, _ = runner.run(
                    ["--quiet", "--lang", "tcalc", "--profile", run_profile, str(tc_file)]
                )
                states = [ln for ln in der_out.splitlines() if ln.startswith("(state")]
                if not states:
                    raise RuntimeError(f"no (state ...) line for verbatim {spec.name}")
                nat_ast = parity.parse_and_elaborate(nat_out.strip(), "mrho")
                der_ast = parity.decode_tcalc_store_line(states[-1])
                verdict, detail = check_residual_parity(nat_ast, der_ast, nondet=spec.nondet)
                fixed_verbatim.append({
                    "name": spec.name,
                    "verdict": verdict,
                    "detail": detail,
                })

        # 3. Verify byte-identity of sibling generate.sh .mrho files vs comm-contention
        sibling_identical: Dict[str, bool] = {}
        cc_spec = next(s for s in STRICT_CORE_SPECS if s.name == "comm-contention")
        cc_sample = materialize_mrho(cc_spec, cc_spec.n1, td).read_text(encoding="utf-8")
        for s in STRICT_CORE_SPECS:
            if s.group == "param_gen_alias":
                sib_sample = materialize_mrho(s, s.n1, td).read_text(encoding="utf-8")
                sibling_identical[s.name] = sib_sample == cc_sample

        # 4. Run full 2-size speed & parity table sequentially
        rows: List[Dict[str, object]] = []
        parity_failures = 0
        unfinished_runs = 0

        for spec in selected:
            pair_data: Dict[int, Dict[str, object]] = {}
            parity_status = "SKIP"
            parity_detail = ""
            for idx, size in enumerate((spec.n1, spec.n2)):
                mrho_path = materialize_mrho(spec, size, td)
                ast = parity.parse_and_elaborate(mrho_path.read_text(encoding="utf-8"), "mrho")
                enc = parity.encode_rho_to_tcalc(ast)
                tc_path = td / f"{spec.name}_{size}.tcalc"
                tc_path.write_text(
                    f"{rules_text.rstrip()}\n{enc}\n",
                    encoding="utf-8",
                )
                nat_m = run_perf_stat(
                    [str(runner.cetta_bin), "--quiet", "--lang", "rhocalc", "--syntax", "mrho", str(mrho_path)],
                    cwd=runner.work_root,
                    repeats=args.repeats,
                )
                der_m = run_perf_stat(
                    [str(runner.cetta_bin), "--quiet", "--lang", "tcalc", "--profile", run_profile, str(tc_path)],
                    cwd=runner.work_root,
                    repeats=args.repeats,
                    parse_tcalc=True,
                )
                if der_m.finished is not True:
                    unfinished_runs += 1
                if idx == 0:
                    states = [ln for ln in der_m.stdout.splitlines() if ln.startswith("(state")]
                    if not states:
                        parity_status = "PARITY_GAP"
                        parity_detail = "missing (state ...) output"
                    else:
                        nat_ast = parity.parse_and_elaborate(nat_m.stdout.strip(), "mrho")
                        der_ast = parity.decode_tcalc_store_line(states[-1])
                        parity_status, parity_detail = check_residual_parity(
                            nat_ast, der_ast, nondet=spec.nondet
                        )
                    if parity_status == "PARITY_GAP":
                        parity_failures += 1
                pair_data[size] = {
                    "native_insns": nat_m.instructions,
                    "native_s": nat_m.wall_s,
                    "native_stdout_bytes": nat_m.stdout_bytes,
                    "derived_insns": der_m.instructions,
                    "derived_s": der_m.wall_s,
                    "derived_stdout_bytes": der_m.stdout_bytes,
                    "derived_states": der_m.states,
                    "derived_work": der_m.work,
                    "derived_finished": der_m.finished,
                    "derived_cycle": der_m.cycle,
                    "ratio_insns": der_m.instructions / nat_m.instructions,
                    "ratio_wall": der_m.wall_s / nat_m.wall_s if nat_m.wall_s > 0 else float("nan"),
                }

            d1 = pair_data[spec.n1]
            d2 = pair_data[spec.n2]
            alpha_nat = growth_exponent(
                float(d1["native_insns"]), float(d2["native_insns"]), spec.n1, spec.n2
            )
            alpha_der = growth_exponent(
                float(d1["derived_insns"]), float(d2["derived_insns"]), spec.n1, spec.n2
            )
            row = {
                "name": spec.name,
                "group": spec.group,
                "n1": spec.n1,
                "n2": spec.n2,
                "nondet": spec.nondet,
                "parity_n1": parity_status,
                "parity_detail": parity_detail,
                "alpha_native": alpha_nat,
                "alpha_derived": alpha_der,
                "s1": d1,
                "s2": d2,
                "note": spec.note,
            }
            rows.append(row)

    # 5. Print complete inventory and speed table
    print(f"\n=== BENCHMARKS/RHO INVENTORY ({len(all_dirs)} directories total) ===")
    print(f"  Strict-core pure 6-constructor rho: {len(STRICT_CORE_SPECS)} directories")
    print(f"    - Distinct parameterized generate.sh families: {sum(1 for s in STRICT_CORE_SPECS if s.group == 'param_gen')}")
    print(f"    - Parameterized generate.sh siblings (byte-identical .mrho to comm-contention): {sum(1 for s in STRICT_CORE_SPECS if s.group == 'param_gen_alias')}")
    for sib, same in sibling_identical.items():
        print(f"        {sib}: .mrho byte-identical to comm-contention = {same}")
    print(f"    - Fixed-size active example.metta (scaled cleanly to N1/N2): {sum(1 for s in STRICT_CORE_SPECS if s.group == 'fixed_active')}")
    print(f"    - Fixed-size 0-COMM inert example.metta (control, scaled N1/N2): {sum(1 for s in STRICT_CORE_SPECS if s.group == 'fixed_inert')}")
    print(f"  Non-core / extended directories: {len(ext_rows)} directories")
    for ename, ereason in ext_rows:
        print(f"    - {ename:<32} {ereason}")

    if fixed_verbatim:
        print(f"\n=== VERBATIM example.metta PARITY ({len(fixed_verbatim)} fixed-size strict-core benchmarks) ===")
        for fv in fixed_verbatim:
            print(f"  {fv['name']:<24} {fv['verdict']:<13} {fv['detail']}")

    print("\n=== HARDWARE SPEED TABLE: NATIVE (--lang rhocalc) vs DERIVED 4 RULES (--lang tcalc observe=run) ===")
    hdr = (
        f"{'Benchmark':<21} {'Grp':<3} {'N1->N2':<8} "
        f"{'NatI1(M)':>8} {'DerI1(M)':>9} {'RI1':>6} {'NatS1':>6} {'DerS1':>6} "
        f"{'NatI2(M)':>8} {'DerI2(M)':>10} {'RI2':>7} {'NatS2':>6} {'DerS2':>7} "
        f"{'aNat':>5} {'aDer':>5} {'St2':>4} {'Work2':>8} {'Fin':<3} {'Parity@N1'}"
    )
    print(hdr)
    print("-" * len(hdr))
    grp_tag = {
        "param_gen": "gen",
        "param_gen_alias": "sib",
        "fixed_active": "fix",
        "fixed_inert": "0cm",
    }
    for r in rows:
        s1 = r["s1"]
        s2 = r["s2"]
        assert isinstance(s1, dict) and isinstance(s2, dict)
        fin_str = "YES" if (s1["derived_finished"] and s2["derived_finished"]) else "NO!"
        size_pair = f"{r['n1']}->{r['n2']}"
        print(
            f"{str(r['name']):<21} {grp_tag[str(r['group'])]:<3} {size_pair:<8} "
            f"{float(s1['native_insns'])/1e6:8.2f} {float(s1['derived_insns'])/1e6:9.2f} {float(s1['ratio_insns']):5.1f}x "
            f"{float(s1['native_s']):5.3f} {float(s1['derived_s']):5.3f} "
            f"{float(s2['native_insns'])/1e6:8.2f} {float(s2['derived_insns'])/1e6:10.2f} {float(s2['ratio_insns']):6.1f}x "
            f"{float(s2['native_s']):5.3f} {float(s2['derived_s']):6.3f} "
            f"{float(r['alpha_native']):5.2f} {float(r['alpha_derived']):5.2f} "
            f"{str(s2['derived_states']):>4} {str(s2['derived_work']):>8} {fin_str:<3} {r['parity_n1']}"
        )

    print(
        f"\nSUMMARY: strict_core_measured={len(rows)}/{len(STRICT_CORE_SPECS)} "
        f"parity_failures={parity_failures} unfinished_runs={unfinished_runs}"
    )

    if args.json is not None:
        payload = {
            "inventory_total": len(all_dirs),
            "strict_core_count": len(STRICT_CORE_SPECS),
            "extended": [{"name": n, "reason": rs} for n, rs in ext_rows],
            "sibling_identical_to_comm_contention": sibling_identical,
            "baselines": {
                "startup_nil_native_insns": base_nat.instructions,
                "startup_nil_native_s": base_nat.wall_s,
                "startup_nil_derived_insns": base_der.instructions,
                "startup_nil_derived_s": base_der.wall_s,
                "parse_only_pf64_derived_insns": parse_der.instructions,
                "parse_only_pf64_derived_s": parse_der.wall_s,
            },
            "fixed_verbatim_parity": fixed_verbatim,
            "rows": rows,
        }
        args.json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    return 1 if (parity_failures or unfinished_runs) else 0


if __name__ == "__main__":
    raise SystemExit(main())
