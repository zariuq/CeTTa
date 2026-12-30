#!/usr/bin/env python3
"""Acceptance runner for open-input judgment search and closed-inside-open caching.

Exercises:
  1. tests/tcalc/open_inputs.module (and native `absent` wrapper checks)
  2. tests/tcalc/closed_inside_open.module

Modes:
  --mode after-fix  Check the open-input answers (default).
  --mode today      Compare an older executable with the original baseline.
"""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Optional, Set, Tuple

ROOT = Path(__file__).resolve().parents[2]
TEST_DIR = Path(__file__).resolve().parent
COMPILER = ROOT / "lib/tcalc_gslt_transform.metta"

OPEN_INPUTS_MODULE = TEST_DIR / "open_inputs.module"
CLOSED_INSIDE_OPEN_MODULE = TEST_DIR / "closed_inside_open.module"

# Native tcalc wrapper exercising stratified negation over compiled `matchClause`.
ABSENT_WRAPPER = (
    '\n(mode noMatch (in $c $t) (sorts "Clause" "Atom"))\n'
    '(infer NoMatch (($c "Clause") ($t "Atom")) (absent (matchClause $c $t)) --- (noMatch $c $t))\n'
)


# ── Term builders ────────────────────────────────────────────────────────────

A, B, C = '("a")', '("b")', '("c")'
ONE, TWO, YES, OK = '("one")', '("two")', '("yes")', '("ok")'
NIL = '("nil")'


def pair(x: str, y: str) -> str:
    return f'("pair" {x} {y})'


def body(x: str) -> str:
    return f'("body" {x})'


def rule(pat: str, rhs: str) -> str:
    return f'("rule" {pat} {rhs})'


def bind(var: str, cl: str) -> str:
    return f'("bind" ({var}. {cl}))'


def cons(h: str, t: str) -> str:
    return f'("cons" {h} {t})'


def enc_nat(n: int) -> str:
    s = '("z")'
    for _ in range(n):
        s = f'("s" {s})'
    return s


def enc_tree(depth: int) -> str:
    if depth == 0:
        return '("leaf")'
    sub = enc_tree(depth - 1)
    return f'("node" {sub} {sub})'


def ans_args(*items: str) -> str:
    if not items:
        return "arguments"
    return "(arguments " + " ".join(items) + ")"


# ── Sequential cetta process helpers (strictly 1 process at a time) ──────────

def compile_module(binary: Path, source: Path, out: Path, work: Path) -> Tuple[int, int, float, str]:
    driver = work / f"compile_{source.stem}.metta"
    driver.write_text(
        f'!(import! &self {json.dumps(str(COMPILER))})\n'
        f'!(case (gslt:compile-inferences {json.dumps(str(source))} "" LNil)\n'
        f'  (((Compiled $r $f $t) (let $_ (fs:write {json.dumps(str(out))} $t) (compiled $r $f)))\n'
        f'   ($e $e)))\n'
    )
    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(binary), "--lang", "petta", str(driver)],
        cwd=ROOT, text=True, capture_output=True, timeout=60, check=True,
    )
    dt_ms = (time.perf_counter() - t0) * 1000.0
    lines = proc.stdout.strip().splitlines()
    if len(lines) != 2 or lines[0] != "true" or not lines[1].startswith("(compiled "):
        raise RuntimeError(f"Failed compiling {source.name}: {lines} {proc.stderr}")
    m = re.fullmatch(r"\(compiled (\d+) (\d+)\)", lines[1])
    if not m:
        raise RuntimeError(f"Unexpected compile summary for {source.name}: {lines[1]}")
    rules, faults = int(m.group(1)), int(m.group(2))
    if faults != 0:
        raise AssertionError(f"Expected 0 compile faults for {source.name}, got {faults}")
    return rules, faults, dt_ms, out.read_text()


def run_tcalc(binary: Path, program: str, query: str, budget: int) -> Tuple[list, float]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(binary), "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"],
        input=program + "\n" + query + "\n",
        cwd=ROOT, text=True, capture_output=True, timeout=60,
    )
    dt_ms = (time.perf_counter() - t0) * 1000.0
    if proc.returncode != 0:
        raise RuntimeError(f"tcalc failed (rc={proc.returncode}): {proc.stderr[-400:]}")
    return proc.stdout.splitlines(), dt_ms


ANSWER_RE = re.compile(r"^\(answer \S+ (.*) \(evidence \d+\)\)$")
QUERIED_RE = re.compile(r"^\(queried \S+ (\S+)\)$")


def parse_tcalc_output(lines: list) -> Tuple[str, list]:
    answers = []
    verdict = "unknown"
    for line in lines:
        m = ANSWER_RE.match(line)
        if m:
            answers.append(m.group(1))
            continue
        q = QUERIED_RE.match(line)
        if q:
            verdict = q.group(1)
    return verdict, answers


def run_with_work(
    binary: Path,
    program: str,
    query: str,
    budget: int,
    measure_work: bool = True,
) -> Tuple[str, list, Optional[int], float]:
    lines, dt_ms = run_tcalc(binary, program, query, budget)
    verdict, answers = parse_tcalc_output(lines)
    if not measure_work:
        return verdict, answers, None, dt_ms
    if verdict == "incomplete":
        return verdict, answers, budget, dt_ms

    # Exact work count via exponential bracket + binary search on budget.
    lo, hi, probe = 1, budget, 1
    while probe < budget:
        plines, _ = run_tcalc(binary, program, query, probe)
        pverdict, _ = parse_tcalc_output(plines)
        if pverdict != "incomplete":
            hi = probe
            break
        lo = probe + 1
        probe *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        plines, _ = run_tcalc(binary, program, query, mid)
        pverdict, _ = parse_tcalc_output(plines)
        if pverdict != "incomplete":
            hi = mid
        else:
            lo = mid + 1
    return verdict, answers, lo, dt_ms


# ── Test suite specification ─────────────────────────────────────────────────

@dataclass(frozen=True)
class Expectation:
    verdict: str
    answers: Optional[Set[str]] = None  # None means answers unconstrained (e.g. infinite stream)


def pretty_ans(raw: str) -> str:
    """Compact human-readable display for an `(arguments ...)` answer tuple."""
    s = raw
    if s == "arguments":
        return "()"
    if s.startswith("(arguments ") and s.endswith(")"):
        s = s[len("(arguments "):-1]
    # Replace nullary ("foo") with foo and head ("foo" ...) with (foo ...)
    s = re.sub(r'\("([^"]+)"\)', r'\1', s)
    s = re.sub(r'\("([^"]+)" ', r'(\1 ', s)
    return s


def fmt_expectation(exp: Expectation) -> str:
    if exp.answers is None:
        return exp.verdict
    if not exp.answers:
        return f"{exp.verdict} []"
    vals = ", ".join(sorted(pretty_ans(a) for a in exp.answers))
    return f"{exp.verdict} [{vals}]"


def fmt_observed(verdict: str, answers: list) -> str:
    uniq = sorted(set(pretty_ans(a) for a in answers))
    if not uniq:
        return f"{verdict} []"
    shown = ", ".join(uniq[:2])
    if len(uniq) > 2:
        shown += f", ... ({len(uniq)} distinct)"
    return f"{verdict} [{shown}]"


def matches_expectation(verdict: str, answers: list, exp: Expectation) -> bool:
    if verdict != exp.verdict:
        return False
    if exp.answers is None:
        return True
    return set(answers) == exp.answers


# The streams do not end. Check values as well as incompleteness, so a
# search which spends its whole budget without an answer cannot pass.
STREAMS = {
    "(derive anyNat)": ("(query anyNat)", {ans_args(enc_nat(n)) for n in range(3)}),
    "(derive openApp)": ("(query openApp)", {
        '(arguments ("nil") @0 @0) (context (binding @0 "List"))',
        '(arguments ("cons" @0 ("nil")) @1 ("cons" @0 @1)) (context (binding @0 "Atom") (binding @1 "List"))',
    }),
}


def build_open_input_cases():
    """Return list of (name, query_expr, expected_after_fix, expected_today, use_absent_wrapper)."""
    ab_list = cons(A, cons(B, NIL))
    b_list = cons(B, NIL)
    deep_atom = pair(pair(pair(A, B), C), pair(B, A))

    cl_pair_zz = bind("z", rule(pair("z", "z"), body("z")))
    cl_deep_pat = bind("x", rule(pair(pair(pair(A, B), "x"), pair(B, A)), body("x")))
    cl_deep_val = bind("x", rule(pair("x", "x"), body("x")))
    cl_two_bind = bind("x", bind("y", rule(pair(pair("x", "y"), pair("y", "x")), body(pair("x", "y")))))
    cl_miss_nl = bind("x", rule(pair("x", "x"), body("x")))
    cl_miss_const = bind("x", rule(pair("x", A), body("x")))

    undecided = Expectation("undecided", set())
    incomplete_empty = Expectation("incomplete", set())
    refused = Expectation("refused", set())

    def ans(*xs: str) -> Expectation:
        return Expectation("answered", set(xs))

    # Each entry: (name, query_expr, expected_after_fix, expected_today, needs_absent_wrapper)
    return [
        # 1. LPMin core
        ("1a. matchClause direct [open-out]",
         f"(derive matchClause {cl_pair_zz} {pair(A, A)})",
         ans(ans_args(body(A))), undecided, False),
        ("1b. matchClause direct [complete]",
         f"(derive (matchClause {cl_pair_zz} {pair(A, A)} {body(A)}))",
         ans(ans_args(body(A))), ans(ans_args(body(A))), False),

        # 2. Four two-way unification programs
        ("2a. twoWayF [open-out]",
         "(derive twoWayF)",
         ans(ans_args(pair(ONE, A))), undecided, False),
        ("2a. twoWayF [complete]",
         f"(derive (twoWayF {pair(ONE, A)}))",
         ans(ans_args(pair(ONE, A))), ans(ans_args(pair(ONE, A))), False),

        ("2b. twoWaySame [open-out]",
         "(derive twoWaySame)",
         ans(ans_args(pair(YES, B))), undecided, False),
        ("2b. twoWaySame [complete]",
         f"(derive (twoWaySame {pair(YES, B)}))",
         ans(ans_args(pair(YES, B))), ans(ans_args(pair(YES, B))), False),

        ("2c. twoWayEdge [open-out]",
         "(derive twoWayEdge)",
         ans(ans_args(C)), undecided, False),
        ("2c. twoWayEdge [complete]",
         f"(derive (twoWayEdge {C}))",
         ans(ans_args(C)), ans(ans_args(C)), False),

        ("2d. twoWayAppLeft [open-out]",
         f"(derive twoWayAppLeft {ab_list})",
         ans(ans_args(ab_list)), undecided, False),
        ("2d. twoWayAppLeft [complete]",
         f"(derive (twoWayAppLeft {ab_list} {ab_list}))",
         ans(ans_args(ab_list)), incomplete_empty, False),

        ("2e. twoWayAppRight [open-out]",
         f"(derive twoWayAppRight {ab_list})",
         ans(ans_args(b_list)), undecided, False),
        ("2e. twoWayAppRight [complete]",
         f"(derive (twoWayAppRight {ab_list} {b_list}))",
         ans(ans_args(b_list)), ans(ans_args(b_list)), False),

        # 3. Deep case & two-binder case
        ("3a. deep nested pat [open-out]",
         f"(derive matchClause {cl_deep_pat} {deep_atom})",
         ans(ans_args(body(C))), undecided, False),
        ("3a. deep nested pat [complete]",
         f"(derive (matchClause {cl_deep_pat} {deep_atom} {body(C)}))",
         ans(ans_args(body(C))), ans(ans_args(body(C))), False),

        ("3b. deep depth-3 witness [open-out]",
         f"(derive matchClause {cl_deep_val} {pair(deep_atom, deep_atom)})",
         ans(ans_args(body(deep_atom))), undecided, False),
        ("3b. deep depth-3 witness [complete]",
         f"(derive (matchClause {cl_deep_val} {pair(deep_atom, deep_atom)} {body(deep_atom)}))",
         ans(ans_args(body(deep_atom))), incomplete_empty, False),

        ("3c. two-binder [open-out]",
         f"(derive matchClause {cl_two_bind} {pair(pair(A, B), pair(B, A))})",
         ans(ans_args(body(pair(A, B)))), undecided, False),
        ("3c. two-binder [complete]",
         f"(derive (matchClause {cl_two_bind} {pair(pair(A, B), pair(B, A))} {body(pair(A, B))}))",
         ans(ans_args(body(pair(A, B)))), ans(ans_args(body(pair(A, B)))), False),

        ("3d. twoWayTwoBind [open-out]",
         "(derive twoWayTwoBind)",
         ans(ans_args(pair(pair(B, B), pair(B, A)))), undecided, False),
        ("3d. twoWayTwoBind [complete]",
         f"(derive (twoWayTwoBind {pair(pair(B, B), pair(B, A))}))",
         ans(ans_args(pair(pair(B, B), pair(B, A)))), incomplete_empty, False),

        # 4. Misses & stratified absence
        ("4a. miss nonlinear [open-out]",
         f"(derive matchClause {cl_miss_nl} {pair(A, B)})",
         refused, undecided, False),
        ("4a. miss nonlinear [complete]",
         f"(derive (matchClause {cl_miss_nl} {pair(A, B)} {body(A)}))",
         refused, incomplete_empty, False),

        ("4b. miss const clash [open-out]",
         f"(derive matchClause {cl_miss_const} {pair(B, B)})",
         refused, undecided, False),
        ("4b. miss const clash [complete]",
         f"(derive (matchClause {cl_miss_const} {pair(B, B)} {body(B)}))",
         refused, incomplete_empty, False),

        ("4c. twoWayMiss [open-out]",
         "(derive twoWayMiss)",
         refused, undecided, False),
        ("4c. twoWayMiss [complete]",
         f"(derive (twoWayMiss {ONE}))",
         refused, incomplete_empty, False),

        ("4d. absent(miss) [complete]",
         f"(derive (noMatch {cl_miss_nl} {pair(A, B)}))",
         ans(ans_args()), undecided, True),
        ("4e. absent(hit) [complete]",
         f"(derive (noMatch {cl_miss_nl} {pair(A, A)}))",
         refused, undecided, True),

        # 5. Binder-free reversed hop
        ("5a. revHop hit [open-out]",
         f"(derive revHop {A})",
         ans(ans_args(C)), undecided, False),
        ("5a. revHop hit [complete]",
         f"(derive (revHop {A} {C}))",
         ans(ans_args(C)), ans(ans_args(C)), False),

        ("5b. revHop miss [open-out]",
         f"(derive revHop {C})",
         refused, undecided, False),
        ("5b. revHop miss [complete]",
         f"(derive (revHop {C} {A}))",
         refused, incomplete_empty, False),

        # 6. Inputs that stay unknown (dropped or surviving)
        ("6a. callConstOk [open-out]",
         "(derive callConstOk)",
         ans(ans_args(OK)), undecided, False),
        ("6a. callConstOk [complete]",
         f"(derive (callConstOk {OK}))",
         ans(ans_args(OK)), ans(ans_args(OK)), False),

        ("6b. callFstPair [open-out]",
         "(derive callFstPair)",
         ans(ans_args(A)), undecided, False),
        ("6b. callFstPair [complete]",
         f"(derive (callFstPair {A}))",
         ans(ans_args(A)), ans(ans_args(A)), False),

        ("6c. callFstPairReuse [open-out]",
         "(derive callFstPairReuse)",
         ans(ans_args(pair(A, A))), undecided, False),
        ("6c. callFstPairReuse [complete]",
         f"(derive (callFstPairReuse {pair(A, A)}))",
         ans(ans_args(pair(A, A))), ans(ans_args(pair(A, A))), False),

        ("6d. swapOpenBind [open-out]",
         "(derive swapOpenBind)",
         ans(ans_args(B)), undecided, False),
        ("6d. swapOpenBind [complete]",
         f"(derive (swapOpenBind {B}))",
         ans(ans_args(B)), ans(ans_args(B)), False),

        ("6e. swapOpenDrop [open-out]",
         "(derive swapOpenDrop)",
         ans(ans_args(A)), undecided, False),
        ("6e. swapOpenDrop [complete]",
         f"(derive (swapOpenDrop {A}))",
         ans(ans_args(A)), ans(ans_args(A)), False),

        ("6f. matchOpenSurvive [open-out]",
         "(derive matchOpenSurvive)",
         ans(ans_args(C)), undecided, False),
        ("6f. matchOpenSurvive [complete]",
         f"(derive (matchOpenSurvive {C}))",
         ans(ans_args(C)), ans(ans_args(C)), False),

        # 7. Two answers binding the unknown differently
        ("7a. twoAnswersPair [open-out]",
         "(derive twoAnswersPair)",
         ans(ans_args(pair(A, ONE)), ans_args(pair(B, TWO))), undecided, False),
        ("7a. twoAnswersPair [complete a]",
         f"(derive (twoAnswersPair {pair(A, ONE)}))",
         ans(ans_args(pair(A, ONE))), ans(ans_args(pair(A, ONE))), False),
        ("7a. twoAnswersPair [complete b]",
         f"(derive (twoAnswersPair {pair(B, TWO)}))",
         ans(ans_args(pair(B, TWO))), ans(ans_args(pair(B, TWO))), False),

        ("7b. sameOutTwoBindings [open-out]",
         "(derive sameOutTwoBindings)",
         ans(ans_args(A), ans_args(B)), undecided, False),
        ("7b. sameOutTwoBindings [complete a]",
         f"(derive (sameOutTwoBindings {A}))",
         ans(ans_args(A)), ans(ans_args(A)), False),
        ("7b. sameOutTwoBindings [complete b]",
         f"(derive (sameOutTwoBindings {B}))",
         ans(ans_args(B)), ans(ans_args(B)), False),

        # 8. Infinite answer streams (must remain incomplete under finite budget)
        ("8a. anyNat [open-out]",
         "(derive anyNat)",
         Expectation("incomplete", None), undecided, False),
        ("8a. anyNat [complete 2]",
         f"(derive (anyNat {enc_nat(2)}))",
         ans(ans_args(enc_nat(2))), ans(ans_args(enc_nat(2))), False),
        ("8b. openApp [open-out]",
         "(derive openApp)",
         Expectation("incomplete", None), undecided, False),
    ]


# ── Runners ──────────────────────────────────────────────────────────────────

def run_open_inputs_suite(
    binary: Path,
    program: str,
    mode: str,
    budget: int,
    measure_work: bool,
) -> int:
    cases = build_open_input_cases()
    program_absent = program + ABSENT_WRAPPER
    failures = 0

    obs_col = "observed_today" if mode == "today" else "observed"
    rows = []
    for name, query, exp_after, exp_today, use_absent in cases:
        prog = program_absent if use_absent else program
        # A derivation repeats the entire proof of each successive term.
        # Check a finite prefix with proofs, then all replies at the full
        # budget without printing every intermediate proof again.
        stream = STREAMS.get(query)
        allowance = min(1000, budget) if stream else budget
        verdict, answers, work, dt_ms = run_with_work(
            binary, prog, query, budget=allowance, measure_work=measure_work
        )
        target = exp_today if mode == "today" else exp_after
        ok = matches_expectation(verdict, answers, target)
        if stream and mode == "after-fix":
            request, required = stream
            more, _ = run_tcalc(binary, prog, request, budget)
            status, values = parse_tcalc_output(more)
            ok = ok and status == "incomplete" and required <= set(answers) <= set(values)
            print(f"{name}: {len(answers)} with proofs at {allowance}, {len(values)} answers at {budget} ({status})")
        if not ok:
            failures += 1
        rows.append((name, fmt_expectation(exp_after), fmt_observed(verdict, answers), work, dt_ms, ok, target))

    w_name = max(len("case"), *(len(r[0]) for r in rows))
    w_exp = max(len("expected_after_fix"), *(len(r[1]) for r in rows))
    w_obs = max(len(obs_col), *(len(r[2]) for r in rows))
    hdr = f"{'case':<{w_name}} | {'expected_after_fix':<{w_exp}} | {obs_col:<{w_obs}} | {'work':>7s} | {'ms':>7s}"
    print("\n=== Suite 1: open_inputs.module ===")
    print(hdr)
    print("-" * len(hdr))
    for name, exp_str, obs_str, work, dt_ms, ok, target in rows:
        work_str = f"{work:7d}" if work is not None else "    n/a"
        tag = "" if ok else "  <-- MISMATCH"
        print(f"{name:<{w_name}} | {exp_str:<{w_exp}} | {obs_str:<{w_obs}} | {work_str} | {dt_ms:6.1f}ms{tag}")
        if not ok:
            print(f"    mode={mode} expected: {fmt_expectation(target)}")

    print("-" * len(hdr))
    print(f"Suite 1 ({mode}): {len(cases) - failures}/{len(cases)} passed (budget={budget})")
    return failures


def run_closed_inside_open_suite(
    binary: Path,
    program: str,
    mode: str,
    hi_steps: int = 15,
    tree_depth: int = 6,
    max_budget: int = 5000000,
) -> int:
    ns = enc_nat(hi_steps)
    tree = enc_tree(tree_depth)
    nodes = (1 << (tree_depth + 1)) - 1
    steps = hi_steps * 10

    queries = [
        ("closed (runClosed)", f"(derive (runClosed {ns} {tree}) (shared))"),
        ("live_fresh_sep (runSep)", f"(derive (runSep {ns} {tree}) (shared))"),
        ("closed_in_open (runOpen)", f"(derive (runOpen {ns} {tree}) (shared))"),
    ]

    print(f"\n=== Suite 2: closed_inside_open.module (steps={steps}, tree_depth={tree_depth}, nodes={nodes}) ===")
    results = {}
    failures = 0
    for label, q in queries:
        verdict, _, work, dt_ms = run_with_work(binary, program, q, budget=max_budget, measure_work=True)
        results[label] = (verdict, work, dt_ms)
        if verdict != "answered":
            failures += 1
        print(f"  {label:28s} | verdict={verdict:10s} | work={work:9d} | {dt_ms:6.1f}ms")

    w_closed = results["closed (runClosed)"][1]
    w_sep = results["live_fresh_sep (runSep)"][1]
    w_open = results["closed_in_open (runOpen)"][1]
    ratio_open_closed = w_open / w_closed if w_closed else float("inf")
    ratio_open_sep = w_open / w_sep if w_sep else float("inf")
    ratio_sep_closed = w_sep / w_closed if w_closed else float("inf")

    print(f"  ratio open / closed = {ratio_open_closed:.2f}x  ({w_open} / {w_closed})")
    print(f"  ratio open / sep    = {ratio_open_sep:.2f}x  ({w_open} / {w_sep})")
    print(f"  ratio sep  / closed = {ratio_sep_closed:.2f}x  ({w_sep} / {w_closed})")

    if ratio_open_closed > 2.0:
        print(f"  MISMATCH: closed-inside-open caching regressed: open/closed ratio {ratio_open_closed:.2f}x > 2.0x")
        failures += 1
    return failures


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path, help="path to cetta binary")
    parser.add_argument("work", type=Path, help="working directory for compiled outputs")
    parser.add_argument(
        "--mode",
        choices=("today", "after-fix"),
        default="after-fix",
        help="check the current answers or explicitly compare the pre-change baseline",
    )
    parser.add_argument("--budget", type=int, default=50000, help="budget per open_inputs query")
    parser.add_argument(
        "--no-work-probe",
        action="store_true",
        help="skip exact work binary search for open_inputs queries",
    )
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    oi_out = work / "open_inputs.tcalc"
    ci_out = work / "closed_inside_open.tcalc"

    oi_rules, oi_faults, oi_ms, oi_prog = compile_module(binary, OPEN_INPUTS_MODULE, oi_out, work)
    print(
        f"COMPILED {OPEN_INPUTS_MODULE.name}: {oi_rules} rules, "
        f"{oi_faults} faults, {len(oi_prog)}B in {oi_ms:.1f}ms"
    )
    ci_rules, ci_faults, ci_ms, ci_prog = compile_module(binary, CLOSED_INSIDE_OPEN_MODULE, ci_out, work)
    print(
        f"COMPILED {CLOSED_INSIDE_OPEN_MODULE.name}: {ci_rules} rules, "
        f"{ci_faults} faults, {len(ci_prog)}B in {ci_ms:.1f}ms"
    )

    failures = 0
    failures += run_open_inputs_suite(
        binary, oi_prog, mode=args.mode, budget=args.budget, measure_work=not args.no_work_probe
    )
    failures += run_closed_inside_open_suite(binary, ci_prog, mode=args.mode)

    if failures:
        print(f"\nFAILED: {failures} check(s) did not match mode={args.mode}")
        return 1
    print(f"\nPASS: all checks matched mode={args.mode}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
