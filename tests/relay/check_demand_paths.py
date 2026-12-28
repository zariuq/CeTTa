#!/usr/bin/env python3
"""Compare bound-reply marginals to concrete path enumeration.

Separate failing and returning paths. Marginal bounds cannot recover
gaps or correlations between binders, even with no missing replies.
"""

from __future__ import annotations

import argparse
import random
import resource
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/relay/demand_paths.metta"

PASSED = 0


def check(condition: bool, message: str) -> None:
    global PASSED
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    PASSED += 1


def demand_defs_prefix() -> str:
    text = EXAMPLE.read_text()
    marker = "; === DEMO ==="
    check(marker in text, f"expected {marker!r} marker in {EXAMPLE.name}")
    return text.split(marker, 1)[0]


def run_relay_file(binary: Path, path: Path, *, timeout: int = 120) -> tuple[list[str], float]:
    t0 = time.monotonic()
    res = subprocess.run(
        [str(binary), "--quiet", "--lang", "relay", str(path)],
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
    return res.stdout.splitlines(), dt


def run_relay_src(binary: Path, source: str, *, label: str, timeout: int = 120) -> tuple[list[str], float]:
    with tempfile.TemporaryDirectory() as td:
        prog = Path(td) / f"{label}.metta"
        prog.write_text(source)
        return run_relay_file(binary, prog, timeout=timeout)


# ============================================================================
# Independent Python AST, concrete path enumerator, and reference summarizer
# ============================================================================

@dataclass(frozen=True)
class DZero:
    pass


@dataclass(frozen=True)
class DVar:
    name: str


@dataclass(frozen=True)
class DSucc:
    inner: Datum


@dataclass(frozen=True)
class DPair:
    left: Datum
    right: Datum


Datum = DZero | DVar | DSucc | DPair


@dataclass(frozen=True)
class PReturn:
    val: Datum


@dataclass(frozen=True)
class PFail:
    pass


@dataclass(frozen=True)
class PChoose:
    left: Prog
    right: Prog


@dataclass(frozen=True)
class PAskFor:
    query: Datum
    binder: str
    body: Prog


Prog = PReturn | PFail | PChoose | PAskFor


def datum_to_sexpr(d: Datum) -> str:
    if isinstance(d, DZero):
        return "Zero"
    if isinstance(d, DVar):
        return d.name
    if isinstance(d, DSucc):
        return f"(Succ {datum_to_sexpr(d.inner)})"
    return f"(Pair {datum_to_sexpr(d.left)} {datum_to_sexpr(d.right)})"


def prog_to_sexpr(p: Prog) -> str:
    if isinstance(p, PReturn):
        return f"(Return {datum_to_sexpr(p.val)})"
    if isinstance(p, PFail):
        return "Fail"
    if isinstance(p, PChoose):
        return f"(Choose {prog_to_sexpr(p.left)} {prog_to_sexpr(p.right)})"
    return f"(AskFor {datum_to_sexpr(p.query)} (fn {p.binder} {prog_to_sexpr(p.body)}))"


def datum_counts(d: Datum, env: dict[str, int]) -> dict[int, int]:
    if isinstance(d, DZero):
        return {}
    if isinstance(d, DVar):
        return {env[d.name]: 1}
    if isinstance(d, DSucc):
        return datum_counts(d.inner, env)
    c1 = datum_counts(d.left, env)
    c2 = datum_counts(d.right, env)
    out = dict(c1)
    for k, v in c2.items():
        out[k] = out.get(k, 0) + v
    return out


def mult_tag(n: int) -> str:
    if n == 0:
        return "Zero"
    if n == 1:
        return "One"
    return "Many"


@dataclass(frozen=True)
class ConcretePath:
    ok: bool
    req: dict[int, int]
    ret: dict[int, int]


def py_enumerate(
    p: Prog,
    env: dict[str, int] | None = None,
    counter: list[int] | None = None,
) -> tuple[list[ConcretePath], list[tuple[int, list[ConcretePath]]]]:
    """Enumerate all concrete paths and record each AskFor binder's exact body path multiset."""
    if env is None:
        env = {}
    if counter is None:
        counter = [0]

    if isinstance(p, PReturn):
        return ([ConcretePath(True, {}, datum_counts(p.val, env))], [])
    if isinstance(p, PFail):
        return ([ConcretePath(False, {}, {})], [])
    if isinstance(p, PChoose):
        ps1, bs1 = py_enumerate(p.left, env, counter)
        ps2, bs2 = py_enumerate(p.right, env, counter)
        return (ps1 + ps2, bs1 + bs2)

    q_counts = datum_counts(p.query, env)
    counter[0] += 1
    bid = counter[0]
    inner_env = dict(env)
    inner_env[p.binder] = bid
    body_paths, body_binders = py_enumerate(p.body, inner_env, counter)

    shifted: list[ConcretePath] = []
    for path in body_paths:
        new_req = {k: v for k, v in path.req.items() if k != bid}
        for k, v in q_counts.items():
            new_req[k] = new_req.get(k, 0) + v
        new_ret = {k: v for k, v in path.ret.items() if k != bid}
        shifted.append(ConcretePath(path.ok, new_req, new_ret))

    return (shifted, [(bid, body_paths)] + body_binders)


def py_summarize_sexpr(p: Prog) -> str:
    """Compute the exact expected Relay DemandSummary string from concrete path enumeration."""
    root_paths, binders = py_enumerate(p)
    root_ok = sum(1 for pt in root_paths if pt.ok)
    root_fail = sum(1 for pt in root_paths if not pt.ok)

    rendered_binders: list[str] = []
    for bid, body_paths in binders:
        ok_ps = [pt for pt in body_paths if pt.ok]
        fl_ps = [pt for pt in body_paths if not pt.ok]
        ok_m = mult_tag(len(ok_ps))
        fl_m = mult_tag(len(fl_ps))

        if not ok_ps:
            ok_str = "NoPaths"
        else:
            reqs = [pt.req.get(bid, 0) for pt in ok_ps]
            rets = [pt.ret.get(bid, 0) for pt in ok_ps]
            tots = [r + v for r, v in zip(reqs, rets)]
            ok_str = (
                f"(Use (Req {min(reqs)} {max(reqs)}) "
                f"(Ret {min(rets)} {max(rets)}) "
                f"(Tot {min(tots)} {max(tots)}))"
            )

        if not fl_ps:
            fl_str = "NoPaths"
        else:
            freqs = [pt.req.get(bid, 0) for pt in fl_ps]
            fl_str = f"(FailReq {min(freqs)} {max(freqs)})"

        rendered_binders.append(f"(Bind (Ok {ok_m} {ok_str}) (Fail {fl_m} {fl_str}))")

    return (
        f"(DemandSummary (OkPaths {mult_tag(root_ok)}) "
        f"(FailPaths {mult_tag(root_fail)}) "
        f"(Binders ({' '.join(rendered_binders)})))"
    )


def py_enum_sexpr(p: Prog) -> str:
    """Compute the exact expected Relay Enumerated string from concrete path enumeration."""
    root_paths, binders = py_enumerate(p)
    rendered_binders: list[str] = []
    for bid, body_paths in binders:
        entries = []
        for pt in body_paths:
            if pt.ok:
                entries.append(f"(OkU {pt.req.get(bid, 0)} {pt.ret.get(bid, 0)})")
            else:
                entries.append(f"(FailU {pt.req.get(bid, 0)})")
        rendered_binders.append(f"(EnumBind ({' '.join(entries)}))")
    return f"(Enumerated {len(root_paths)} ({' '.join(rendered_binders)}))"


def gen_random_datum(rng: random.Random, bound: list[str], depth: int) -> Datum:
    if depth <= 0:
        if bound and rng.random() < 0.72:
            return DVar(rng.choice(bound))
        return DZero()
    roll = rng.random()
    if bound and roll < 0.40:
        return DVar(rng.choice(bound))
    if roll < 0.58:
        return DZero()
    if roll < 0.75:
        return DSucc(gen_random_datum(rng, bound, depth - 1))
    return DPair(
        gen_random_datum(rng, bound, depth - 1),
        gen_random_datum(rng, bound, depth - 1),
    )


def gen_random_prog(rng: random.Random, bound: list[str], depth: int) -> Prog:
    if depth <= 0:
        if rng.random() < 0.25:
            return PFail()
        return PReturn(gen_random_datum(rng, bound, 1))
    roll = rng.random()
    if roll < 0.16:
        return PFail()
    if roll < 0.34:
        return PReturn(gen_random_datum(rng, bound, 2))
    if roll < 0.66:
        return PChoose(
            gen_random_prog(rng, bound, depth - 1),
            gen_random_prog(rng, bound, depth - 1),
        )
    # Deliberately reuse small pool {"x", "y", "z"} to exercise nested shadowing heavily.
    name = rng.choice(["x", "y", "z"])
    q = gen_random_datum(rng, bound, 1)
    next_bound = bound if name in bound else bound + [name]
    return PAskFor(q, name, gen_random_prog(rng, next_bound, depth - 1))


def verify_standalone_example(binary: Path) -> float:
    lines, dt = run_relay_file(binary, EXAMPLE)
    check(len(lines) == 1, f"demand_paths.metta expected 1 output line, got {len(lines)}: {lines}")

    # Cross-check every single demo program against the independent Python path enumerator!
    x, y = DVar("x"), DVar("y")
    z = DZero()
    demo_progs: list[tuple[str, Prog]] = [
        ("SingleUse", PAskFor(z, "x", PReturn(x))),
        ("TwoOnePath", PAskFor(z, "x", PReturn(DPair(x, x)))),
        ("TwoDisjoint", PAskFor(z, "x", PChoose(PReturn(x), PReturn(DSucc(x))))),
        ("TwoMixedRoles", PAskFor(z, "x", PChoose(PAskFor(x, "y", PReturn(z)), PReturn(x)))),
        ("ZeroPaths", PAskFor(z, "x", PFail())),
        ("UnusedOk", PAskFor(z, "x", PReturn(z))),
        ("RepeatedBranch", PAskFor(z, "x", PChoose(PReturn(x), PReturn(x)))),
        ("ShadowHide", PAskFor(z, "x", PAskFor(z, "x", PReturn(x)))),
        ("ShadowReqRet", PAskFor(z, "x", PAskFor(x, "x", PReturn(x)))),
        ("ReqThenFail", PAskFor(z, "x", PAskFor(x, "y", PFail()))),
        ("ReqFailOrOk", PAskFor(z, "x", PChoose(PAskFor(x, "y", PFail()), PReturn(z)))),
    ]
    loss_excl = PAskFor(z, "x", PAskFor(z, "y", PChoose(PReturn(x), PReturn(y))))
    loss_pair = PAskFor(z, "x", PAskFor(z, "y", PChoose(PReturn(DPair(x, y)), PReturn(z))))
    loss_gap02 = PAskFor(z, "x", PChoose(PReturn(z), PReturn(DPair(x, x))))
    loss_gap012 = PAskFor(z, "x", PChoose(PReturn(z), PChoose(PReturn(x), PReturn(DPair(x, x)))))

    # Verify semantically in Python that the two loss pairs truly differ even as UNORDERED joint path multisets!
    _, ex_bs = py_enumerate(loss_excl)
    _, pr_bs = py_enumerate(loss_pair)
    ex_joint = sorted((pt.ret.get(1, 0), pt.ret.get(2, 0)) for pt in ex_bs[1][1])
    pr_joint = sorted((pt.ret.get(1, 0), pt.ret.get(2, 0)) for pt in pr_bs[1][1])
    check(ex_joint == [(0, 1), (1, 0)] and pr_joint == [(0, 0), (1, 1)], f"unexpected joint sets: {ex_joint}, {pr_joint}")
    check(py_summarize_sexpr(loss_excl) == py_summarize_sexpr(loss_pair), "expected identical summaries on LossCorr")
    check(py_summarize_sexpr(loss_gap02) == py_summarize_sexpr(loss_gap012), "expected identical summaries on LossGap")

    parts = [f"({name} {py_summarize_sexpr(prog)})" for name, prog in demo_progs]
    parts.append(
        "(Deep1024 (DemandSummary (OkPaths Many) (FailPaths Zero) "
        "(Binders ((Bind (Ok Many (Use (Req 0 0) (Ret 0 1) (Tot 0 1))) (Fail Zero NoPaths))))))"
    )
    parts.append(
        f"(LossCorr (SummarySame True) (EnumSame False) {py_enum_sexpr(loss_excl)} {py_enum_sexpr(loss_pair)})"
    )
    parts.append(
        f"(LossGap (SummarySame True) (EnumSame False) {py_enum_sexpr(loss_gap02)} {py_enum_sexpr(loss_gap012)})"
    )
    parts.append('(OutOfFragment (Unsupported "Use"))')

    expected = f"[(DemandPathsDemo {' '.join(parts)})]"
    check(lines[0] == expected, f"demand_paths.metta mismatch:\ngot:  {lines[0]}\nwant: {expected}")
    return dt


def verify_concrete_and_random_vs_enumerator(binary: Path) -> tuple[int, float]:
    prelude = demand_defs_prefix()
    rng = random.Random(20261226)

    # Extra boundary concrete cases (including 0-binder programs and deep dead-branch combinations)
    x, y, z = DVar("x"), DVar("y"), DZero()
    progs: list[Prog] = [
        PReturn(z),
        PFail(),
        PChoose(PFail(), PReturn(z)),
        PChoose(PFail(), PFail()),
        PAskFor(z, "x", PChoose(PFail(), PReturn(x))),
        PAskFor(z, "x", PChoose(PReturn(x), PFail())),
        PAskFor(z, "x", PChoose(PAskFor(DPair(x, x), "y", PFail()), PAskFor(x, "y", PReturn(DPair(x, y))))),
        PAskFor(z, "x", PAskFor(DPair(x, z), "x", PChoose(PAskFor(x, "y", PReturn(DPair(x, y))), PFail()))),
    ]
    for _ in range(120):
        progs.append(gen_random_prog(rng, [], rng.randint(1, 4)))

    # Batch 20 programs per Relay invocation to stay fast and low-RAM.
    total_dt = 0.0
    batch_size = 20
    for start in range(0, len(progs), batch_size):
        batch = progs[start : start + batch_size]
        queries = []
        expected_lines = []
        for prog in batch:
            lit = prog_to_sexpr(prog)
            queries.append(f"!(analyze-demand (quote {lit}) 120000)")
            expected_lines.append(f"[{py_summarize_sexpr(prog)}]")
        lines, dt = run_relay_src(binary, prelude + "\n" + "\n".join(queries) + "\n", label=f"rand_{start}")
        total_dt += dt
        check(len(lines) == len(expected_lines), f"batch {start}: expected {len(expected_lines)} lines, got {len(lines)}")
        for idx, (got, want, prog) in enumerate(zip(lines, expected_lines, batch)):
            check(
                got == want,
                f"batch {start}+{idx} mismatch on {prog_to_sexpr(prog)}:\ngot:  {got}\nwant: {want}",
            )

    # Also verify Relay's own enumerate-paths matches Python on the first 16 programs.
    enum_batch = progs[:16]
    enum_queries = [f"!(enumerate-paths (quote {prog_to_sexpr(p)}) 120000)" for p in enum_batch]
    enum_expected = [f"[{py_enum_sexpr(p)}]" for p in enum_batch]
    el, edt = run_relay_src(binary, prelude + "\n" + "\n".join(enum_queries) + "\n", label="relay_enum_cmp")
    total_dt += edt
    check(el == enum_expected, f"Relay enumerate-paths mismatch:\ngot:  {el}\nwant: {enum_expected}")

    return len(progs), total_dt


def verify_scaling_no_explosion(binary: Path) -> float:
    prelude = demand_defs_prefix()
    lines, dt = run_relay_src(
        binary,
        prelude
        + """
!(let* (($t4  (ask-dup-tower 3))
        ($t8  (ask-dup-tower 7))
        ($t10 (ask-dup-tower 9))
        ($t12 (ask-dup-tower 11))
        ($s4  (analyze-demand $t4  80000))
        ($s8  (analyze-demand $t8  150000))
        ($s10 (analyze-demand $t10 250000))
        ($s12 (analyze-demand $t12 500000))
        ($e4  (enumerate-paths $t4 80000))
        ($e8  (enumerate-paths $t8 150000))
        ((Enumerated $e4-n $_4) $e4)
        ((Enumerated $e8-n $_8) $e8))
   (Pair (Scaling (SameAll (and (== $s4 $s8) (and (== $s8 $s10) (== $s10 $s12))))
                  $s12 (EnumCounts $e4-n $e8-n))
         (EnumLen $e4 $e8)))
""",
        label="scaling_towers",
    )
    check(len(lines) == 1, f"scaling expected 1 line, got {len(lines)}")
    def tower(depth):
        p = PChoose(PReturn(DVar("x")), PReturn(DZero()))
        for _ in range(depth):
            p = PChoose(p, p)
        return PAskFor(DZero(), "x", p)

    expected = (
        "[(Pair (Scaling (SameAll True) "
        "(DemandSummary (OkPaths Many) (FailPaths Zero) "
        "(Binders ((Bind (Ok Many (Use (Req 0 0) (Ret 0 1) (Tot 0 1))) (Fail Zero NoPaths))))) "
        f"(EnumCounts 16 256)) (EnumLen {py_enum_sexpr(tower(3))} {py_enum_sexpr(tower(7))}))]"
    )
    check(lines[0] == expected, f"scaling tower mismatch:\ngot:  {lines[0][:260]}")
    return dt


def verify_dialect_and_safety_controls(binary: Path) -> None:
    prelude = demand_defs_prefix()
    lines, _ = run_relay_src(
        binary,
        prelude
        + """
!(bind! &ctrl-use    (quote (Use ByNeed (Return Zero) (Give Zero))))
!(bind! &ctrl-force  (quote (Force Eager (Return Zero) (Return Zero) (Give Zero))))
!(bind! &ctrl-guard  (quote (AskFor Zero (fn x (Guard x Zero (Return x))))))
!(bind! &ctrl-inside (quote (Inside (Return Zero) Here)))
!(bind! &ctrl-nested (quote (AskFor Zero (fn x (Choose (Return x) (Use ByName (Return x) (Give Zero)))))))
!(bind! &ctrl-enum-u (quote (AskFor Zero (fn x (Guard x Zero (Return x))))))
!(bind! &ctrl-sort   (quote (AskFor Zero (fn x x))))
!(bind! &ctrl-free   (quote (Return x)))
!(bind! &ctrl-open   (quote (AskFor Zero (fn x $open))))
!(bind! &ctrl-side   (quote (add-atom &self Leaked)))
!(bind! &ctrl-ok     (quote (AskFor Zero (fn x (Return x)))))
!(bind! &ctrl-outer  (quote (AskFor Zero (fn x (AskFor x (fn y (Return x)))))))
!(bind! &ask-reset   (quote (("AskFor" 1))))

!(Controls
   (Use       (analyze-demand &ctrl-use    60000))
   (Force     (analyze-demand &ctrl-force  60000))
   (Guard     (analyze-demand &ctrl-guard  60000))
   (Inside    (analyze-demand &ctrl-inside 60000))
   (Nested    (analyze-demand &ctrl-nested 60000))
   (EnumUnsup (enumerate-paths &ctrl-enum-u 60000))
   (BadSort   (analyze-demand &ctrl-sort   60000))
   (Malformed (analyze-demand (quote ())   60000)
              (analyze-demand 42           60000)
              (analyze-demand (quote Zero) 60000))
   (Unbound   (analyze-demand &ctrl-free   60000))
   (OpenVar   (analyze-demand &ctrl-open   60000))
   (SideEff   (analyze-demand &ctrl-side   60000)
              (size-atom (collapse (match &self Leaked hit))))
   (Budgets   (analyze-demand &ctrl-ok 0)
              (analyze-demand &ctrl-ok 1)
              (analyze-demand &ctrl-ok -1))
   (ResetOk   (car-atom (syntax:fold RequestReplay &ask-reset "Program" &ctrl-ok    demand-step 60000)))
   (ResetOut  (syntax:fold RequestReplay &ask-reset "Program" &ctrl-outer demand-step 60000)))
""",
        label="dialect_controls",
    )
    expected = "[(Controls " + " ".join([
        '(Use (Unsupported "Use"))',
        '(Force (Unsupported "Force"))',
        '(Guard (Unsupported "Guard"))',
        '(Inside (Unsupported "Inside"))',
        '(Nested (Unsupported "Use"))',
        '(EnumUnsup (Unsupported "Guard"))',
        "(BadSort (NotDerived RequestReplay))",
        "(Malformed (NotDerived RequestReplay) (NotDerived RequestReplay) (NotDerived RequestReplay))",
        "(Unbound (NotDerived RequestReplay))",
        "(OpenVar (Outside open))",
        "(SideEff (NotDerived RequestReplay) 0)",
        "(Budgets (Pending budget) (Pending search) (Outside budget))",
        "(ResetOk Folded)",
        "(ResetOut (NotDerived RequestReplay))",
    ]) + ")]"
    check(lines == [expected], f"dialect/safety controls mismatch:\ngot:  {lines}\nwant: {[expected]}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    dt_ex = verify_standalone_example(binary)
    n_progs, dt_cmp = verify_concrete_and_random_vs_enumerator(binary)
    dt_scale = verify_scaling_no_explosion(binary)
    verify_dialect_and_safety_controls(binary)
    elapsed = time.monotonic() - t0

    peak_mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0
    ex_loc = len(EXAMPLE.read_text().splitlines())
    print(
        f"PASS: demand_paths ({PASSED} checks in {elapsed:.2f}s; "
        f"demand_paths.metta={ex_loc}L ({dt_ex:.2f}s), "
        f"cmp_{n_progs}_progs={dt_cmp:.2f}s, scale_4096={dt_scale:.2f}s, "
        f"peak_child_rss={peak_mb:.1f}MiB)"
    )


if __name__ == "__main__":
    main()
