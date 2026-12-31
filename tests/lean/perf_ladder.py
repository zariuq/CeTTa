#!/usr/bin/env python3
"""Baseline-gated performance-regression ladder for computed Lean and HO Transform.

This ladder flags regressions against recorded empirical fits and asserts no
asymptotic complexity class; a complexity claim requires a formal cost theorem.

Hard gates (fail on regression):
  1. Exact semantic verdict and byte-identical output/proof SHA-256 in the same run.
  2. No earlier budget cut rung than recorded in the baseline.
  3. Work and call measures within 1.05x baseline on setup (n=0)
     and every shared non-cut growth rung (n>0).
  4. Fitted excess-work log-log slope alpha on (work(n) - work(0)) within
     baseline_alpha + 0.25 over shared non-cut n>0 rungs.

For Lean the work measure is a sufficient per-question budget. Bisect
the range until the endpoints differ by 1% or one unit. Calls count questions. Neither measures CPU instructions.
For generic Transform tests the program reports work directly.

Advisory telemetry (recorded, warn-only unless --strict-wall):
  - Wall-clock seconds (> 2.0x baseline + 0.25 s).
  - Peak resident set size in KiB (> 1.25x baseline + 4096 KiB).
"""
import argparse
import copy
import hashlib
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
from lean_test_support import command, grammar_file, prepare, require, result

DEFAULT_BASELINE = Path(__file__).resolve().with_name("perf_ladder_baseline.json")

DISCLAIMER = (
    "This ladder flags regressions against recorded empirical fits and asserts no "
    "asymptotic complexity class; a complexity claim requires a formal cost theorem."
)

META = (
    '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},'
    '"format":{"version":"3.1.0"},'
    '"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}'
)

WORK_RATIO_LIMIT = 1.05
WORK_ABS_SLACK = 50
ALPHA_DELTA_LIMIT = 0.25
WALL_RATIO_LIMIT = 2.0
WALL_ABS_SLACK = 0.25
RSS_RATIO_LIMIT = 1.25
RSS_ABS_SLACK_KIB = 4096


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def run_measured(cmd, *, input_bytes=None, cwd=ROOT, timeout=None):
    """Run a subprocess and return (returncode, stdout, stderr, wall_s, rss_kib)."""
    # Use /usr/bin/time when available for per-child peak RSS; fall back gracefully.
    time_bin = shutil.which("/usr/bin/time") or shutil.which("time")
    rss_file = None
    actual_cmd = list(cmd)
    if time_bin and Path(time_bin).name == "time" and Path(time_bin).is_file():
        with tempfile.NamedTemporaryFile(prefix="ladder-rss-", delete=False) as tf:
            rss_file = Path(tf.name)
        actual_cmd = [time_bin, "-f", "%M", "-o", str(rss_file), *actual_cmd]
    t0 = time.perf_counter()
    try:
        p = subprocess.run(actual_cmd, input=input_bytes, capture_output=True, cwd=cwd, timeout=timeout)
        wall_s = time.perf_counter() - t0
        rss_kib = 0
        if rss_file and rss_file.exists():
            txt = rss_file.read_text().strip().splitlines()
            if txt:
                try:
                    rss_kib = int(txt[-1].strip())
                except ValueError:
                    rss_kib = 0
        return p.returncode, p.stdout, p.stderr, wall_s, rss_kib
    finally:
        if rss_file and rss_file.exists():
            rss_file.unlink(missing_ok=True)


def find_leanchecker(project: Path, explicit: Path | None) -> Path | None:
    if explicit:
        return explicit.resolve(strict=True)
    lean = shutil.which("lean")
    if not lean:
        return None
    try:
        prefix = subprocess.check_output([lean, "--print-prefix"], cwd=project, text=True).strip()
    except subprocess.SubprocessError:
        return None
    cand = Path(prefix) / "bin" / "leanchecker"
    return cand if cand.is_file() else None


def verify_stock_leanchecker(checker: Path, data: bytes, expected_verdict: str, label: str):
    p = subprocess.run([checker, "--from-export", "/dev/stdin"], input=data, capture_output=True)
    out = p.stdout + p.stderr
    if expected_verdict == "accepted":
        require(p.returncode == 0 and b"accepts the solution" in out, (label, p.returncode, out[-300:]))
    else:
        require(p.returncode == 1 and (b"rejects the solution" in out or b"Duplicate declaration:" in out),
                (label, p.returncode, out[-300:]))


# ---------------------------------------------------------------------------
# Minimal self-contained Lean 4.36.0 NDJSON generator for Tier-1 families
# ---------------------------------------------------------------------------


class NDJSONBuilder:
    def __init__(self):
        self.lines = [META]
        self.names: dict[str, int] = {}
        self.levels: dict[tuple, int] = {}
        self.exprs: dict[tuple, int] = {}
        self.next_n = 1
        self.next_l = 1
        self.next_e = 0

    def _emit(self, obj: dict):
        self.lines.append(json.dumps(obj, separators=(",", ":")))

    def name(self, dotted: str) -> int:
        if dotted == "":
            return 0
        if dotted in self.names:
            return self.names[dotted]
        pre = 0
        acc = ""
        for part in dotted.split("."):
            acc = part if not acc else f"{acc}.{part}"
            if acc in self.names:
                pre = self.names[acc]
            else:
                idx = self.next_n
                self.next_n += 1
                self._emit({"in": idx, "str": {"pre": pre, "str": part}})
                self.names[acc] = idx
                pre = idx
        return pre

    def lparam(self, pname: str) -> int:
        ni = self.name(pname)
        key = ("param", ni)
        if key in self.levels:
            return self.levels[key]
        idx = self.next_l
        self.next_l += 1
        self._emit({"il": idx, "param": ni})
        self.levels[key] = idx
        return idx

    def lsucc(self, level: int) -> int:
        key = ("succ", level)
        if key in self.levels:
            return self.levels[key]
        idx = self.next_l
        self.next_l += 1
        self._emit({"il": idx, "succ": level})
        self.levels[key] = idx
        return idx

    def _expr(self, key: tuple, payload: dict) -> int:
        if key in self.exprs:
            return self.exprs[key]
        idx = self.next_e
        self.next_e += 1
        payload["ie"] = idx
        self._emit(payload)
        self.exprs[key] = idx
        return idx

    def sort(self, level: int) -> int:
        return self._expr(("sort", level), {"sort": level})

    def bvar(self, i: int) -> int:
        return self._expr(("bvar", i), {"bvar": i})

    def const(self, nm: str, us=()) -> int:
        ni = self.name(nm)
        return self._expr(("const", ni, tuple(us)), {"const": {"name": ni, "us": list(us)}})

    def app(self, fn: int, arg: int) -> int:
        return self._expr(("app", fn, arg), {"app": {"fn": fn, "arg": arg}})

    def apps(self, fn: int, *args: int) -> int:
        cur = fn
        for a in args:
            cur = self.app(cur, a)
        return cur

    def lam(self, nm: str, ty: int, body: int, bi: str = "default") -> int:
        ni = self.name(nm)
        return self._expr(("lam", ni, ty, body, bi),
                          {"lam": {"binderInfo": bi, "body": body, "name": ni, "type": ty}})

    def pi(self, nm: str, ty: int, body: int, bi: str = "default") -> int:
        ni = self.name(nm)
        return self._expr(("pi", ni, ty, body, bi),
                          {"forallE": {"binderInfo": bi, "body": body, "name": ni, "type": ty}})

    def let_e(self, nm: str, ty: int, val: int, body: int, nondep: bool = False) -> int:
        ni = self.name(nm)
        return self._expr(("let", ni, ty, val, body, nondep),
                          {"letE": {"body": body, "name": ni, "nondep": nondep, "type": ty, "value": val}})

    def nat_val(self, n: int) -> int:
        s = str(n)
        return self._expr(("natVal", s), {"natVal": s})

    def add_eq(self):
        u1 = self.lparam("u_1")
        u = self.lparam("u")
        s_u1 = self.sort(u1)
        s0 = self.sort(0)
        s_u = self.sort(u)
        eq_ty = self.pi("α", s_u1, self.pi("a", self.bvar(0), self.pi("b", self.bvar(1), s0)), "implicit")
        eq_c = self.const("Eq", [u1])
        refl_ty = self.pi("α", s_u1,
                          self.pi("a", self.bvar(0), self.apps(eq_c, self.bvar(1), self.bvar(0), self.bvar(0))),
                          "implicit")
        refl_c = self.const("Eq.refl", [u1])
        motive_ty = self.pi("b", self.bvar(1),
                            self.pi("t", self.apps(eq_c, self.bvar(2), self.bvar(1), self.bvar(0)), s_u))
        minor_ty = self.apps(self.bvar(0), self.bvar(1), self.apps(refl_c, self.bvar(2), self.bvar(1)))
        rec_ty = self.pi("α", s_u1,
                 self.pi("a", self.bvar(0),
                 self.pi("motive", motive_ty,
                 self.pi("refl", minor_ty,
                 self.pi("b", self.bvar(3),
                 self.pi("t", self.apps(eq_c, self.bvar(4), self.bvar(3), self.bvar(0)),
                         self.apps(self.bvar(3), self.bvar(1), self.bvar(0)))),
                 "implicit"), "implicit"), "implicit"), "implicit")
        rhs = self.lam("α", s_u1,
              self.lam("a", self.bvar(0),
              self.lam("motive", motive_ty,
              self.lam("refl", minor_ty, self.bvar(0)))), "implicit")
        self._emit({"inductive": {
            "ctors": [{"cidx": 0, "induct": self.name("Eq"), "isUnsafe": False,
                       "levelParams": [self.name("u_1")], "name": self.name("Eq.refl"),
                       "numFields": 0, "numParams": 2, "type": refl_ty}],
            "recs": [{"all": [self.name("Eq")], "isUnsafe": False, "k": True,
                      "levelParams": [self.name("u"), self.name("u_1")], "name": self.name("Eq.rec"),
                      "numIndices": 1, "numMinors": 1, "numMotives": 1, "numParams": 2,
                      "rules": [{"ctor": self.name("Eq.refl"), "nfields": 0, "rhs": rhs}],
                      "type": rec_ty}],
            "types": [{"all": [self.name("Eq")], "ctors": [self.name("Eq.refl")],
                       "isRec": False, "isReflexive": False, "isUnsafe": False,
                       "levelParams": [self.name("u_1")], "name": self.name("Eq"),
                       "numIndices": 1, "numNested": 0, "numParams": 2, "type": eq_ty}],
        }})

    def add_true(self):
        u = self.lparam("u")
        s0 = self.sort(0)
        su = self.sort(u)
        t_c = self.const("True")
        intro = self.const("True.intro")
        motive_ty = self.pi("t", t_c, su)
        minor_ty = self.app(self.bvar(0), intro)
        rec_ty = self.pi("motive", motive_ty,
                 self.pi("intro", minor_ty,
                 self.pi("t", t_c, self.app(self.bvar(2), self.bvar(0)))), "implicit")
        rhs = self.lam("motive", motive_ty, self.lam("intro", minor_ty, self.bvar(0)))
        self._emit({"inductive": {
            "ctors": [{"cidx": 0, "induct": self.name("True"), "isUnsafe": False,
                       "levelParams": [], "name": self.name("True.intro"),
                       "numFields": 0, "numParams": 0, "type": t_c}],
            "recs": [{"all": [self.name("True")], "isUnsafe": False, "k": True,
                      "levelParams": [self.name("u")], "name": self.name("True.rec"),
                      "numIndices": 0, "numMinors": 1, "numMotives": 1, "numParams": 0,
                      "rules": [{"ctor": self.name("True.intro"), "nfields": 0, "rhs": rhs}],
                      "type": rec_ty}],
            "types": [{"all": [self.name("True")], "ctors": [self.name("True.intro")],
                       "isRec": False, "isReflexive": False, "isUnsafe": False,
                       "levelParams": [], "name": self.name("True"),
                       "numIndices": 0, "numNested": 0, "numParams": 0, "type": s0}],
        }})

    def add_nat_like(self, tname: str):
        u = self.lparam("u")
        l1 = self.lsucc(0)
        s1 = self.sort(l1)
        su = self.sort(u)
        n_c = self.const(tname)
        z_c = self.const(f"{tname}.zero")
        s_c = self.const(f"{tname}.succ")
        s_ty = self.pi("n", n_c, n_c)
        motive_ty = self.pi("t", n_c, su)
        z_ty = self.app(self.bvar(0), z_c)
        s_minor_ty = self.pi("n", n_c,
                             self.pi("ih", self.app(self.bvar(2), self.bvar(0)),
                                     self.app(self.bvar(3), self.app(s_c, self.bvar(1)))))
        rec_ty = self.pi("motive", motive_ty,
                 self.pi("zero", z_ty,
                 self.pi("succ", s_minor_ty,
                 self.pi("t", n_c, self.app(self.bvar(3), self.bvar(0))))), "implicit")
        rec_u = self.const(f"{tname}.rec", [u])
        rhs_z = self.lam("motive", motive_ty,
                self.lam("zero", z_ty,
                self.lam("succ", s_minor_ty, self.bvar(1))))
        rhs_s = self.lam("motive", motive_ty,
                self.lam("zero", z_ty,
                self.lam("succ", s_minor_ty,
                self.lam("n", n_c,
                    self.apps(self.bvar(1), self.bvar(0),
                              self.apps(rec_u, self.bvar(3), self.bvar(2), self.bvar(1), self.bvar(0)))))))
        self._emit({"inductive": {
            "ctors": [
                {"cidx": 0, "induct": self.name(tname), "isUnsafe": False, "levelParams": [],
                 "name": self.name(f"{tname}.zero"), "numFields": 0, "numParams": 0, "type": n_c},
                {"cidx": 1, "induct": self.name(tname), "isUnsafe": False, "levelParams": [],
                 "name": self.name(f"{tname}.succ"), "numFields": 1, "numParams": 0, "type": s_ty},
            ],
            "recs": [{"all": [self.name(tname)], "isUnsafe": False, "k": False,
                      "levelParams": [self.name("u")], "name": self.name(f"{tname}.rec"),
                      "numIndices": 0, "numMinors": 2, "numMotives": 1, "numParams": 0,
                      "rules": [
                          {"ctor": self.name(f"{tname}.zero"), "nfields": 0, "rhs": rhs_z},
                          {"ctor": self.name(f"{tname}.succ"), "nfields": 1, "rhs": rhs_s},
                      ], "type": rec_ty}],
            "types": [{"all": [self.name(tname)],
                       "ctors": [self.name(f"{tname}.zero"), self.name(f"{tname}.succ")],
                       "isRec": True, "isReflexive": False, "isUnsafe": False, "levelParams": [],
                       "name": self.name(tname), "numIndices": 0, "numNested": 0, "numParams": 0,
                       "type": s1}],
        }})

    def add_def(self, nm: str, ty: int, val: int):
        ni = self.name(nm)
        self._emit({"def": {"all": [ni], "hints": {"regular": 1}, "levelParams": [],
                            "name": ni, "safety": "safe", "type": ty, "value": val}})

    def add_thm(self, nm: str, ty: int, val: int):
        ni = self.name(nm)
        self._emit({"thm": {"all": [ni], "levelParams": [], "name": ni, "type": ty, "value": val}})

    def encode(self) -> bytes:
        return ("\n".join(self.lines) + "\n").encode()


def _add_bump(b: NDJSONBuilder):
    l1 = b.lsucc(0)
    n_c = b.const("N")
    z_c = b.const("N.zero")
    s_c = b.const("N.succ")
    rec1 = b.const("N.rec", [l1])
    b.add_def("bump", b.pi("n", n_c, n_c),
              b.lam("n", n_c,
                    b.apps(rec1, b.lam("_", n_c, n_c), z_c,
                           b.lam("_", n_c, b.lam("ih", n_c, b.app(s_c, b.bvar(0)))),
                           b.bvar(0))))


def _unary(b: NDJSONBuilder, n: int) -> int:
    cur = b.const("N.zero")
    s_c = b.const("N.succ")
    for _ in range(n):
        cur = b.app(s_c, cur)
    return cur


def gen_a1_irrel(n: int) -> bytes:
    """Proof irrelevance vs unfolding: slowTriv (bump n) = True.intro."""
    b = NDJSONBuilder()
    b.add_eq()
    b.add_true()
    b.add_nat_like("N")
    _add_bump(b)
    n_c = b.const("N")
    t_c = b.const("True")
    intro = b.const("True.intro")
    rec0 = b.const("N.rec", [0])
    b.add_def("slowTriv", b.pi("m", n_c, t_c),
              b.lam("m", n_c,
                    b.apps(rec0, b.lam("_", n_c, t_c), intro,
                           b.lam("_", n_c, b.lam("ih", t_c, b.bvar(0))),
                           b.bvar(0))))
    lhs = b.app(b.const("slowTriv"), b.app(b.const("bump"), _unary(b, n)))
    b.add_thm("irrel_n", b.apps(b.const("Eq", [0]), t_c, lhs, intro),
              b.apps(b.const("Eq.refl", [0]), t_c, lhs))
    return b.encode()


def gen_a2_discard(n: int) -> bytes:
    """Discarded argument evaluation: dropArg (bump n) = dropArg (bump (n+1))."""
    b = NDJSONBuilder()
    b.add_eq()
    b.add_nat_like("N")
    _add_bump(b)
    n_c = b.const("N")
    z_c = b.const("N.zero")
    l1 = b.lsucc(0)
    b.add_def("dropArg", b.pi("_", n_c, n_c), b.lam("_", n_c, z_c))
    drop = b.const("dropArg")
    bump = b.const("bump")
    lhs = b.app(drop, b.app(bump, _unary(b, n)))
    rhs = b.app(drop, b.app(bump, _unary(b, n + 1)))
    b.add_thm("discard_n", b.apps(b.const("Eq", [l1]), n_c, lhs, rhs),
              b.apps(b.const("Eq.refl", [l1]), n_c, lhs))
    return b.encode()


def gen_a3_nat_lit_add(bits: int) -> bytes:
    """Nat.add on k-bit literals: (2^(k-1)-1) + 2^(k-1) = 2^k - 1 (0+0=0 at k=0)."""
    b = NDJSONBuilder()
    b.add_eq()
    b.add_nat_like("Nat")
    l1 = b.lsucc(0)
    nat_c = b.const("Nat")
    s_c = b.const("Nat.succ")
    rec1 = b.const("Nat.rec", [l1])
    b.add_def("Nat.add", b.pi("a", nat_c, b.pi("b", nat_c, nat_c)),
              b.lam("a", nat_c, b.lam("b", nat_c,
                    b.apps(rec1, b.lam("_", nat_c, nat_c), b.bvar(1),
                           b.lam("_", nat_c, b.lam("ih", nat_c, b.app(s_c, b.bvar(0)))),
                           b.bvar(0)))))
    lhs_a, lhs_b = (0, 0) if bits == 0 else ((1 << (bits - 1)) - 1, 1 << (bits - 1))
    lhs = b.apps(b.const("Nat.add"), b.nat_val(lhs_a), b.nat_val(lhs_b))
    rhs = b.nat_val(lhs_a + lhs_b)
    b.add_thm("nat_add_k", b.apps(b.const("Eq", [l1]), nat_c, lhs, rhs),
              b.apps(b.const("Eq.refl", [l1]), nat_c, lhs))
    return b.encode()


def gen_a4_let_chain(n: int) -> bytes:
    """Nested let-binding / de Bruijn shift chain of depth n over Eq alone."""
    b = NDJSONBuilder()
    b.add_eq()
    l1 = b.lsucc(0)
    s1 = b.sort(l1)
    body = b.bvar(0)
    for d in range(n - 1, -1, -1):
        body = b.let_e(f"v{d}", b.bvar(d + 1), b.bvar(0), body)
    ty = b.pi("A", s1, b.pi("x", b.bvar(0), b.apps(b.const("Eq", [l1]), b.bvar(1), body, b.bvar(0))))
    val = b.lam("A", s1, b.lam("x", b.bvar(0), b.apps(b.const("Eq.refl", [l1]), b.bvar(1), b.bvar(0))))
    b.add_thm("let_n", ty, val)
    return b.encode()


def _add_nat_add(b: NDJSONBuilder):
    nat, one = b.const("Nat"), b.lsucc(0)
    b.add_def("Nat.add", b.pi("a", nat, b.pi("b", nat, nat)),
              b.lam("a", nat, b.lam("b", nat,
                    b.apps(b.const("Nat.rec", [one]), b.lam("_", nat, nat), b.bvar(1),
                           b.lam("_", nat, b.lam("ih", nat, b.app(b.const("Nat.succ"), b.bvar(0)))),
                           b.bvar(0)))))


def gen_a5_counter(n: int, answer: int | None = None) -> bytes:
    """A counter whose every step asks for its number: count n 0 = n."""
    b = NDJSONBuilder()
    b.add_eq()
    b.add_nat_like("Nat")
    _add_nat_add(b)
    nat, one = b.const("Nat"), b.lsucc(0)
    step = b.pi("i", nat, nat)
    rec = b.const("Nat.rec", [one])
    # Both cases of the inner recursion go on with the successor of the index.
    on_zero = b.app(b.bvar(1), b.app(b.const("Nat.succ"), b.bvar(0)))
    on_succ = b.lam("_", nat, b.lam("_", nat, b.app(b.bvar(3), b.app(b.const("Nat.succ"), b.bvar(2)))))
    demand = b.apps(b.const("Nat.add"), b.bvar(0), b.nat_val(0))
    body = b.apps(rec, b.lam("_", nat, nat), on_zero, on_succ, demand)
    b.add_def("count", b.pi("n", nat, step),
              b.lam("n", nat, b.apps(rec, b.lam("_", nat, step), b.lam("i", nat, b.bvar(0)),
                                     b.lam("_", nat, b.lam("ih", step, b.lam("i", nat, body))), b.bvar(0))))
    lhs = b.apps(b.const("count"), b.nat_val(n), b.nat_val(0))
    rhs = b.nat_val(n if answer is None else answer)
    b.add_thm("count_n", b.apps(b.const("Eq", [one]), nat, lhs, rhs),
              b.apps(b.const("Eq.refl", [one]), nat, rhs))
    return b.encode()


# ---------------------------------------------------------------------------
# Measurement helpers
# ---------------------------------------------------------------------------


def fit_log_log_slope(points: list[tuple[float, float]]) -> float | None:
    """OLS slope of log(y) vs log(x) for strictly positive pairs; None if <2 points."""
    pos = [(math.log(x), math.log(y)) for x, y in points if x > 0 and y > 0]
    if len(pos) < 2:
        return None
    mx = sum(x for x, _ in pos) / len(pos)
    my = sum(y for _, y in pos) / len(pos)
    sxx = sum((x - mx) ** 2 for x, _ in pos)
    if sxx == 0.0:
        return None
    sxy = sum((x - mx) * (y - my) for x, y in pos)
    return round(sxy / sxx, 4)


def quote(path):
    return json.dumps(str(path), ensure_ascii=False)


def run_computed_lean(binary: Path, program: Path, data: bytes, *,
                      work: int = 20_000_000, reader: str = "json", timeout: float | None = 120.0):
    # The prepared program and a new process per input keep the declaration
    # environment independent. Measure timing at the stated budget only.
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.ndjson"
        path.write_bytes(data)
        args = command(binary, program, path, work, reader)
        rc, out, err, wall_s, rss_kib = run_measured(args, cwd=ROOT, timeout=timeout)
        obs = result(rc, out, err)
        if obs.status != "accepted":
            return {
                "status": "declined" if obs.status == "undecided" else obs.status,
                "reason": obs.reason,
                "declarations": obs.declarations,
                "line": obs.line or len(data.splitlines()),
                "calls": obs.asked,
                "work": work,
                "wall_s": round(wall_s, 4),
                "rss_kib": rss_kib,
            }
        # Never infer a decision from a smaller-budget miss. The upper
        # endpoint of the interval is always a demonstrated success.
        low, high = 0, work
        while high - low > max(1, high // 100):
            mid = math.isqrt(low * high) if low else math.isqrt(high)
            if mid <= low:
                mid = (low + high) // 2
            trial = subprocess.run(command(binary, program, path, mid, reader),
                                   cwd=ROOT, capture_output=True, timeout=timeout)
            test = result(trial.returncode, trial.stdout, trial.stderr)
            if test.status == "accepted":
                require((obs.declarations, obs.axioms, obs.aside) ==
                        (test.declarations, test.axioms, test.aside), (obs, test))
                high = mid
            else:
                require(test.status == "undecided", test)
                low = mid
    return {
        "status": obs.status, "reason": obs.reason, "declarations": obs.declarations,
        "line": len(data.splitlines()), "calls": obs.asked, "work": high,
        "output_sha256": sha256_bytes(out), "wall_s": round(wall_s, 4), "rss_kib": rss_kib,
    }


def measure_setup(binary, example, work_dir, checker):
    start = time.perf_counter()
    kernel = prepare(binary, work_dir)
    elapsed = time.perf_counter() - start
    data = example.read_bytes()
    if checker:
        verify_stock_leanchecker(checker, data, "accepted", example.name)
    setup = {"prepare": {"program_sha256": sha256_file(kernel),
                         "reader_sha256": sha256_file(grammar_file(kernel, "transform")),
                         "wall_s": round(elapsed, 4)}}
    for reader in ("json", "transform"):
        run = run_computed_lean(binary, kernel, data, work=160_000_000, reader=reader)
        require(run["status"] == "accepted", (reader, run))
        setup["empty_history_013_" + reader] = dict(run, expected_verdict="accepted")
    require(setup["empty_history_013_json"]["output_sha256"] ==
            setup["empty_history_013_transform"]["output_sha256"], setup)
    return setup, kernel


def measure_lean_family(name: str, gen_fn, sizes: list[int], binary: Path, kernel: Path,
                        checker: Path | None, *, work_budget: int = 20_000_000,
                        value_fn=None) -> dict:
    rungs = []
    w0 = None
    c0 = None
    cut_rung = None
    for n in sizes:
        data = gen_fn(n)
        if checker:
            verify_stock_leanchecker(checker, data, "accepted", f"{name}[{n}]")
        rec = run_computed_lean(binary, kernel, data, work=work_budget)
        require(rec["status"] == "accepted", (name, n, rec))
        rec["n"] = n
        rec["expected_verdict"] = "accepted"
        rec["input_sha256"] = sha256_bytes(data)
        if value_fn is not None:
            rec["value"] = value_fn(n)
        if n == 0:
            w0 = rec["work"]
            c0 = rec["calls"]
        if w0 is not None:
            rec["excess_work"] = rec["work"] - w0
            rec["excess_calls"] = rec["calls"] - c0
        if n > 0 and rec["status"] == "declined" and cut_rung is None:
            cut_rung = n
        rungs.append(rec)
    non_cut_pos = [r for r in rungs if r["n"] > 0 and r["status"] == "accepted"]
    alpha_work = fit_log_log_slope([(r["n"], r["excess_work"]) for r in non_cut_pos])
    alpha_calls = fit_log_log_slope([(r["n"], r["excess_calls"]) for r in non_cut_pos])
    out = {
        "kind": "lean_question_budget",
        "work_budget": work_budget,
        "cut_rung": cut_rung,
        "alpha_excess_work": alpha_work,
        "alpha_excess_calls": alpha_calls,
        "rungs": rungs,
    }
    if value_fn is not None:
        out["alpha_excess_work_vs_value"] = fit_log_log_slope(
            [(r["value"], r["excess_work"]) for r in non_cut_pos]
        )
    return out


def measure_b1_tcalc_compile(binary: Path, work_dir: Path, sizes: list[int]) -> dict:
    rungs = []
    w0 = None
    sub = work_dir / "b1"
    sub.mkdir(exist_ok=True)
    for r_count in sizes:
        terms = [
            '      Zero . |- "z" : T;\n',
            '      Step . x:T |- "s" x : T;\n',
            '      Probe . x:T |- "p" x : T;\n',
        ]
        rws = ['      Base . x:T |- "Probe"("Step"(x)) ~> "Step"("Probe"(x));\n']
        for i in range(r_count):
            terms.append(f'      Op{i} . x:T |- "op{i}" x : T;\n')
            rws.append(f'      R{i} . x:T |- "Op{i}"("Step"(x)) ~> "Step"("Op{i}"(x));\n')
        mod = sub / f"Ladder_{r_count}.module"
        mod.write_text(
            "Module Ladder {\n  Theory Main() {\n    Empty\n    Types { T; }\n    Terms {\n"
            + "".join(terms)
            + "    }\n    Rewrites {\n"
            + "".join(rws)
            + "    }\n  }\n  theory Main()\n}\n"
        )
        out_tcalc = sub / f"Ladder_{r_count}.tcalc"
        driver = sub / f"compile_{r_count}.metta"
        driver.write_text(
            f'!(import! &self fs)\n'
            f'!(import! &self {quote(ROOT / "lib/tcalc_gslt_transform.metta")})\n'
            f'!(case (gslt:compile-transform {quote(mod)} "" (LCons {quote(sub)} LNil))\n'
            f'   (((Compiled $rules $frames $prog) (let $_ (fs:write {quote(out_tcalc)} $prog) (OK $rules $frames)))\n'
            f'    ($err $err)))\n'
        )
        rc, out, err, c_wall, c_rss = run_measured([binary, "--lang", "petta", driver], cwd=ROOT)
        require(rc == 0 and out_tcalc.exists(), (r_count, out[-300:], err[-300:]))
        tcalc_bytes = out_tcalc.read_bytes()
        q = sub / f"query_{r_count}.tcalc"
        q.write_text(tcalc_bytes.decode() + '\n(successors "T" ("Probe" ("Step" ("Zero"))))\n')
        rc2, out2, err2, q_wall, q_rss = run_measured(
            [binary, "--lang", "tcalc", "--profile", "budget=20000000", q], cwd=ROOT
        )
        require(rc2 == 0, (r_count, err2[-300:]))
        lines = out2.decode().splitlines()
        require(lines and "(successors complete " in lines[-1], (r_count, lines[-3:]))
        successors = [line for line in lines if line.startswith("(successor ")]
        require(len(successors) == 1 and '("Step" ("Probe" ("Zero")))' in successors[0],
                (r_count, successors))
        m = re.search(r"\(work (\d+)\)", lines[-1])
        require(m is not None, lines[-1])
        d_work = int(m.group(1))
        if r_count == 0:
            w0 = d_work
        rungs.append({
            "n": r_count,
            "expected_verdict": "accepted",
            "status": "accepted",
            "reason": "complete",
            "compiled_bytes": len(tcalc_bytes),
            "output_sha256": sha256_bytes(tcalc_bytes),
            "query_sha256": sha256_bytes(out2),
            "work": d_work,
            "calls": r_count + 1,
            "excess_work": d_work - w0,
            "wall_s": round(c_wall + q_wall, 4),
            "compile_wall_s": round(c_wall, 4),
            "rss_kib": max(c_rss, q_rss),
        })
    pos = [r for r in rungs if r["n"] > 0]
    return {
        "kind": "tcalc_compile_dispatch",
        "cut_rung": None,
        "alpha_excess_work": fit_log_log_slope([(r["n"], r["excess_work"]) for r in pos]),
        "rungs": rungs,
    }


def measure_b2_tcalc_collection_replay(binary: Path, work_dir: Path, sizes: list[int]) -> dict:
    rungs = []
    w0 = None
    rw0 = None
    sub = work_dir / "b2"
    sub.mkdir(exist_ok=True)
    for n in sizes:
        toks = " ".join(f'("Tok" ("N{i}"))' for i in range(n))
        decl_ns = "\n".join(f'(result-sort "N{i}" "T")' for i in range(n))
        prog = (
            '(step one)\n'
            f'{decl_ns}\n'
            '(result-sort "Tok" "T")\n'
            '(congruence "Tok" 0 "T")\n'
            '(result-sort "Done" "T")\n'
            '(congruence "Done" 0 "T")\n'
            '(result-sort "Pool" "T")\n'
            '(congruence "Pool" 0 (HashBag "T"))\n'
            '(result-sort "Check" "T")\n'
            '(congruence "Check" 0 (HashBag "T"))\n'
            '(result-sort "Ready" "T")\n'
            '(result-sort "AllDone" "T")\n'
            '(rewrite "Fire" (at "T" ("Tok" $x) ~> ("Ready")))\n'
            '(rewrite "Peel" (at "T" ("Pool" ((HashBag "T") ("Tok" $x) (@rest $r)))'
            ' ~> ("Pool" ((HashBag "T") ("Done" $x) (@rest $r)))))\n'
            '(rewrite "All" (at "T" ("Check" $xs) ~> ("AllDone")'
            ' (when (each (HashBag "T") $xs (x. (step "T" x ("Ready")))))))\n'
        )
        bag = f'((HashBag "T"){" " + toks if toks else ""})'
        # 1. Nondeterministic bag-peeling successors
        f_peel = sub / f"peel_{n}.tcalc"
        f_peel.write_text(prog + f'(successors "T" ("Pool" {bag}))\n')
        rc1, out1, err1, w1, rss1 = run_measured(
            [binary, "--lang", "tcalc", "--profile", "budget=20000000", f_peel], cwd=ROOT
        )
        require(rc1 == 0, (n, err1[-300:]))
        l1 = out1.decode().splitlines()
        require(l1 and "(successors complete " in l1[-1], (n, l1[-3:]))
        succs = [l for l in l1 if l.startswith("(successor ")]
        require(len(succs) == n, (n, len(succs)))
        peel_work = int(re.search(r"\(work (\d+)\)", l1[-1]).group(1))

        # 2. Collection-wide each-premise proof search + independent replay
        f_all = sub / f"all_{n}.tcalc"
        f_all.write_text(prog + f'(successors "T" ("Check" {bag}))\n')
        rc2, out2, err2, w2, rss2 = run_measured(
            [binary, "--lang", "tcalc", "--profile", "budget=20000000", f_all], cwd=ROOT
        )
        require(rc2 == 0, (n, err2[-300:]))
        l2 = out2.decode().splitlines()
        s2 = [l for l in l2 if l.startswith("(successor ")]
        require(len(s2) == 1, (n, l2[-3:]))
        m_wit = re.match(r'\(successor \("AllDone"\) (\(witness .+\))\)$', s2[0])
        require(m_wit is not None, s2[0])
        witness = m_wit.group(1)

        f_rep = sub / f"replay_{n}.tcalc"
        f_rep.write_text(prog + f'(prove "T" ("Check" {bag}) ~> ("AllDone") {witness})\n')
        rc3, out3, err3, w3, rss3 = run_measured(
            [binary, "--lang", "tcalc", "--profile", "budget=20000000", f_rep], cwd=ROOT
        )
        require(rc3 == 0, (n, err3[-300:]))
        l3 = out3.decode().splitlines()
        require(l3 and l3[-1].startswith("(proof checked "), (n, l3[-3:]))
        replay_work = int(re.search(r"\(work (\d+)\)", l3[-1]).group(1))

        total_work = peel_work + replay_work
        if n == 0:
            w0 = total_work
            rw0 = replay_work
        rungs.append({
            "n": n,
            "expected_verdict": "accepted",
            "status": "accepted",
            "reason": "complete",
            "successors": len(succs),
            "work": total_work,
            "peel_work": peel_work,
            "replay_work": replay_work,
            "calls": len(succs) + 1,
            "excess_work": total_work - w0,
            "excess_replay_work": replay_work - rw0,
            "output_sha256": sha256_bytes(out1 + b"\n---\n" + out2 + b"\n---\n" + out3),
            "wall_s": round(w1 + w2 + w3, 4),
            "rss_kib": max(rss1, rss2, rss3),
        })
    pos = [r for r in rungs if r["n"] > 0]
    return {
        "kind": "tcalc_collection_replay",
        "cut_rung": None,
        "alpha_excess_work": fit_log_log_slope([(r["n"], r["excess_work"]) for r in pos]),
        "alpha_excess_replay_work": fit_log_log_slope([(r["n"], r["excess_replay_work"]) for r in pos]),
        "rungs": rungs,
    }


ARCHIVE_PASSING_ANCHORS = [
    ("good/tutorial/013_thmProof.ndjson", "accepted", 160_000_000),
    ("good/tutorial/081_listRecReduction.ndjson", "accepted", 160_000_000),
    ("good/perf/repeated-subproblem.ndjson", "accepted", 160_000_000),
    ("good/perf/proj-cheap-struct.ndjson", "accepted", 160_000_000),
]

ARCHIVE_HEAVY_ANCHORS = [
    ("good/tutorial/082_RBTree.id_spec.ndjson", "accepted", 160_000_000),
]

ARCHIVE_GROWTH_ANCHORS = [
    ("good/perf/discarded-argument.ndjson", "accepted", 20_000_000),
    ("good/perf/irrelevance-before-evaluation.ndjson", "accepted", 20_000_000),
    ("good/other/nat-lit-add.ndjson", "accepted", 20_000_000),
    ("good/perf/proj-lazy-struct.ndjson", "accepted", 20_000_000),
    ("good/perf/church-numerals.ndjson", "accepted", 20_000_000),
]


def measure_archive_anchors(archive: Path, binary: Path, kernel: Path,
                            checker: Path | None, include_heavy: bool) -> dict:
    specs = list(ARCHIVE_PASSING_ANCHORS)
    if include_heavy:
        specs.extend(ARCHIVE_HEAVY_ANCHORS)
    specs.extend(ARCHIVE_GROWTH_ANCHORS)
    anchors = {}
    with tarfile.open(archive, "r:*") as tf:
        for member_name, expected_verdict, work_budget in specs:
            data = tf.extractfile(member_name).read()
            if checker:
                verify_stock_leanchecker(checker, data, expected_verdict, f"anchor:{member_name}")
            rec = run_computed_lean(binary, kernel, data, work=work_budget)
            require(rec["status"] == expected_verdict, (member_name, rec))
            rec["expected_verdict"] = expected_verdict
            rec["work_budget"] = work_budget
            rec["input_sha256"] = sha256_bytes(data)
            anchors[member_name] = rec
    return {
        "archive_sha256": sha256_file(archive),
        "cases": anchors,
    }


# ---------------------------------------------------------------------------
# Gate comparison (pure function so --self-test can inject synthetic faults)
# ---------------------------------------------------------------------------


def _verdict_ok(actual: str, expected: str) -> bool:
    if expected == "accepted":
        return actual == "accepted"
    return actual in ("refused", "rejected")


def compare_against_baseline(current: dict, baseline: dict, *, strict_wall: bool = False) -> tuple[list[str], list[str], list[str]]:
    """Return (failures, warnings, improvements)."""
    failures: list[str] = []
    warnings: list[str] = []
    improvements: list[str] = []

    def check_advisory(label: str, cur: dict, base: dict):
        if "wall_s" in cur and "wall_s" in base:
            limit = base["wall_s"] * WALL_RATIO_LIMIT + WALL_ABS_SLACK
            if cur["wall_s"] > limit:
                msg = f"{label}: wall_s {cur['wall_s']:.3f}s > {limit:.3f}s (baseline {base['wall_s']:.3f}s)"
                (failures if strict_wall else warnings).append(msg)
        if cur.get("rss_kib") and base.get("rss_kib"):
            limit = int(base["rss_kib"] * RSS_RATIO_LIMIT + RSS_ABS_SLACK_KIB)
            if cur["rss_kib"] > limit:
                warnings.append(f"{label}: rss_kib {cur['rss_kib']} > {limit} (baseline {base['rss_kib']})")

    def check_deterministic_budget(label: str, cur: dict, base: dict):
        w_lim = int(base["work"] * WORK_RATIO_LIMIT) + WORK_ABS_SLACK
        if cur["work"] > w_lim:
            failures.append(f"{label}: work {cur['work']} > {w_lim} (baseline {base['work']})")
        if "calls" in cur and "calls" in base:
            c_lim = int(base["calls"] * WORK_RATIO_LIMIT) + WORK_ABS_SLACK
            if cur["calls"] > c_lim:
                failures.append(f"{label}: calls {cur['calls']} > {c_lim} (baseline {base['calls']})")

    # 1. Setup checks
    cur_setup = current["setup"]
    base_setup = baseline["setup"]
    check_advisory("setup.prepare", cur_setup["prepare"], base_setup["prepare"])
    for key in ("empty_history_013_json", "empty_history_013_transform"):
        c, b = cur_setup[key], base_setup[key]
        if not _verdict_ok(c["status"], b["expected_verdict"]):
            failures.append(f"setup.{key}: status {c['status']} ({c['reason']}) != {b['expected_verdict']}")
            continue
        if (c["declarations"], c["line"]) != (b["declarations"], b["line"]):
            failures.append(f"setup.{key}: (decls,line)={(c['declarations'], c['line'])} != {(b['declarations'], b['line'])}")
        if "output_sha256" in b and c.get("output_sha256") != b["output_sha256"]:
            failures.append(f"setup.{key}: output_sha256 mismatch ({c.get('output_sha256')} != {b['output_sha256']})")
        check_deterministic_budget(f"setup.{key}", c, b)
        check_advisory(f"setup.{key}", c, b)

    # 2. Tier-1 parameterized families
    for fam in sorted(baseline["families"].keys() - current["families"].keys()):
        failures.append(f"{fam}: missing family")
    for fam, cfam in current["families"].items():
        if fam not in baseline["families"]:
            warnings.append(f"{fam}: new family not present in baseline")
            continue
        bfam = baseline["families"][fam]
        b_by_n = {r["n"]: r for r in bfam["rungs"]}
        c_by_n = {r["n"]: r for r in cfam["rungs"]}

        if len(c_by_n) != len(cfam["rungs"]):
            failures.append(f"{fam}: duplicate rung")
        for n in sorted(b_by_n.keys() - c_by_n.keys()):
            failures.append(f"{fam}[n={n}]: missing rung")

        # Cut-point regression / improvement check
        c_cut, b_cut = cfam["cut_rung"], bfam["cut_rung"]
        if b_cut is None and c_cut is not None:
            failures.append(f"{fam}: regressed into cut at n={c_cut} (baseline had no cut)")
        elif b_cut is not None and c_cut is not None and c_cut < b_cut:
            failures.append(f"{fam}: cut moved earlier n={c_cut} < baseline n={b_cut}")
        elif b_cut is not None and (c_cut is None or c_cut > b_cut):
            improvements.append(f"{fam}: cut moved forward from n={b_cut} to {c_cut}")

        shared_non_cut_pos = []
        for n, cr in sorted(c_by_n.items()):
            if n not in b_by_n:
                continue
            br = b_by_n[n]
            label = f"{fam}[n={n}]"
            if "input_sha256" in br and cr.get("input_sha256") != br["input_sha256"]:
                failures.append(f"{label}: input_sha256 mismatch")
            # Semantic soundness: never accept a bad input or refuse a valid input
            if cr["status"] != "declined" and not _verdict_ok(cr["status"], br["expected_verdict"]):
                failures.append(f"{label}: wrong semantic verdict {cr['status']} ({cr['reason']}), expected {br['expected_verdict']}")
                continue
            # Regression from passed -> declined
            if br["status"] != "declined" and cr["status"] == "declined":
                failures.append(f"{label}: regressed from {br['status']} to declined ({cr['reason']})")
                continue
            # Improvement from declined -> passed!
            if br["status"] == "declined" and _verdict_ok(cr["status"], br["expected_verdict"]):
                improvements.append(f"{label}: resolved baseline decline ({br['reason']}) -> {cr['status']} (work={cr['work']})")
                continue
            # Output fidelity on matching non-declined rungs
            if cr["status"] != "declined":
                for hash_key in ("output_sha256", "query_sha256"):
                    if hash_key in br and cr.get(hash_key) != br[hash_key]:
                        failures.append(f"{label}: {hash_key} mismatch ({cr.get(hash_key)} != {br[hash_key]})")
                if "declarations" in br and (cr["declarations"], cr["line"]) != (br["declarations"], br["line"]):
                    failures.append(f"{label}: (decls,line)={(cr['declarations'], cr['line'])} != {(br['declarations'], br['line'])}")
                if "successors" in br and cr.get("successors") != br["successors"]:
                    failures.append(f"{label}: successors {cr.get('successors')} != {br['successors']}")
                check_deterministic_budget(label, cr, br)
                check_advisory(label, cr, br)
                if n > 0:
                    shared_non_cut_pos.append((cr, br))

        # Fitted excess-work exponent over shared non-cut n>0 rungs
        if len(shared_non_cut_pos) >= 2:
            cur_pts = [(cr["n"], cr["excess_work"]) for cr, _ in shared_non_cut_pos]
            base_pts = [(br["n"], br["excess_work"]) for _, br in shared_non_cut_pos]
            b_alpha = fit_log_log_slope(base_pts)
            if b_alpha is not None:
                if all(y <= 0 for _, y in cur_pts):
                    c_alpha = 0.0
                else:
                    c_alpha = fit_log_log_slope(cur_pts)
                if c_alpha is not None and c_alpha > b_alpha + ALPHA_DELTA_LIMIT:
                    failures.append(
                        f"{fam}: excess-work slope alpha={c_alpha:.4f} > {b_alpha + ALPHA_DELTA_LIMIT:.4f} "
                        f"(baseline {b_alpha:.4f})"
                    )
                elif c_alpha is not None and c_alpha < b_alpha - ALPHA_DELTA_LIMIT:
                    improvements.append(
                        f"{fam}: excess-work slope improved alpha={c_alpha:.4f} vs baseline {b_alpha:.4f}"
                    )
        if "alpha_excess_replay_work" in bfam and len(shared_non_cut_pos) >= 2:
            cur_rpts = [(cr["n"], cr["excess_replay_work"]) for cr, _ in shared_non_cut_pos
                        if "excess_replay_work" in cr]
            base_rpts = [(br["n"], br["excess_replay_work"]) for _, br in shared_non_cut_pos
                         if "excess_replay_work" in br]
            b_ralpha = fit_log_log_slope(base_rpts)
            c_ralpha = (0.0 if (cur_rpts and all(y <= 0 for _, y in cur_rpts))
                        else fit_log_log_slope(cur_rpts))
            if b_ralpha is not None and c_ralpha is not None and c_ralpha > b_ralpha + ALPHA_DELTA_LIMIT:
                failures.append(
                    f"{fam}: excess-replay-work slope alpha={c_ralpha:.4f} > "
                    f"{b_ralpha + ALPHA_DELTA_LIMIT:.4f} (baseline {b_ralpha:.4f})"
                )

    # 3. Tier-2 optional archive anchors
    if "archive_anchors" in current and "archive_anchors" in baseline:
        c_cases = current["archive_anchors"]["cases"]
        b_cases = baseline["archive_anchors"]["cases"]
        # A caller may omit the heavy group or supply a repacked archive.
        # Compare the selected members by their contents, not tar metadata.
        for name, _, _ in ARCHIVE_PASSING_ANCHORS + ARCHIVE_GROWTH_ANCHORS:
            if name in b_cases and name not in c_cases:
                failures.append(f"anchor:{name}: missing case")
        for name, cc in sorted(c_cases.items()):
            if name not in b_cases:
                continue
            bc = b_cases[name]
            label = f"anchor:{name}"
            if "input_sha256" in bc and cc.get("input_sha256") != bc["input_sha256"]:
                failures.append(f"{label}: input_sha256 mismatch")
            if cc["status"] != "declined" and not _verdict_ok(cc["status"], bc["expected_verdict"]):
                failures.append(f"{label}: wrong semantic verdict {cc['status']} ({cc['reason']})")
                continue
            if bc["status"] != "declined" and cc["status"] == "declined":
                failures.append(f"{label}: regressed from {bc['status']} to declined ({cc['reason']})")
                continue
            if bc["status"] == "declined" and _verdict_ok(cc["status"], bc["expected_verdict"]):
                improvements.append(f"{label}: resolved baseline decline ({bc['reason']}) -> {cc['status']} (work={cc['work']})")
                continue
            if cc["status"] == "declined" and bc["status"] == "declined":
                if cc["declarations"] < bc["declarations"]:
                    failures.append(f"{label}: cut earlier at decl {cc['declarations']} < baseline {bc['declarations']}")
                elif cc["declarations"] > bc["declarations"]:
                    improvements.append(f"{label}: progressed from decl {bc['declarations']} to {cc['declarations']}")
                continue
            if "output_sha256" in bc and cc.get("output_sha256") != bc["output_sha256"]:
                failures.append(f"{label}: output_sha256 mismatch")
            if (cc["declarations"], cc["line"]) != (bc["declarations"], bc["line"]):
                failures.append(f"{label}: (decls,line)={(cc['declarations'], cc['line'])} != {(bc['declarations'], bc['line'])}")
            check_deterministic_budget(label, cc, bc)
            check_advisory(label, cc, bc)

    return failures, warnings, improvements


def run_self_test():
    """Verify the regression gate catches synthetic regressions and accepts improvements."""
    base = {
        "setup": {
            "prepare": {"wall_s": 50.0, "rss_kib": 100000},
            "empty_history_013_json": {
                "expected_verdict": "accepted", "status": "accepted", "reason": "complete",
                "declarations": 2, "line": 26, "work": 100000, "calls": 1000, "wall_s": 0.06, "rss_kib": 30000,
            },
            "empty_history_013_transform": {
                "expected_verdict": "accepted", "status": "accepted", "reason": "complete",
                "declarations": 2, "line": 26, "work": 100000, "calls": 1000, "wall_s": 0.10, "rss_kib": 35000,
                "output_sha256": "aaa",
            },
        },
        "families": {
            "F_linear": {
                "cut_rung": 32,
                "alpha_excess_work": 1.0,
                "rungs": [
                    {"n": 0, "expected_verdict": "accepted", "status": "accepted", "reason": "complete",
                     "declarations": 5, "line": 100, "work": 10000, "calls": 100, "excess_work": 0, "wall_s": 0.1, "rss_kib": 20000},
                    {"n": 4, "expected_verdict": "accepted", "status": "accepted", "reason": "complete",
                     "declarations": 5, "line": 104, "work": 14000, "calls": 140, "excess_work": 4000, "wall_s": 0.2, "rss_kib": 20000},
                    {"n": 8, "expected_verdict": "accepted", "status": "accepted", "reason": "complete",
                     "declarations": 5, "line": 108, "work": 18000, "calls": 180, "excess_work": 8000, "wall_s": 0.3, "rss_kib": 20000},
                    {"n": 16, "expected_verdict": "accepted", "status": "accepted", "reason": "complete",
                     "declarations": 5, "line": 116, "work": 26000, "calls": 260, "excess_work": 16000, "wall_s": 0.4, "rss_kib": 20000},
                    {"n": 32, "expected_verdict": "accepted", "status": "declined", "reason": "work-budget",
                     "declarations": 4, "line": 132, "work": 20000000, "calls": 90000, "excess_work": 19990000, "wall_s": 1.0, "rss_kib": 25000},
                ],
            }
        },
    }
    # 0. Identical passes cleanly
    f, w, imp = compare_against_baseline(copy.deepcopy(base), base)
    require(not f and not w and not imp, (f, w, imp))
    # 1. Work regression (>1.05x) hard-fails
    cur = copy.deepcopy(base)
    cur["families"]["F_linear"]["rungs"][3]["work"] = 30000
    cur["families"]["F_linear"]["rungs"][3]["excess_work"] = 20000
    f, _, _ = compare_against_baseline(cur, base)
    require(any("work 30000" in msg for msg in f), f)
    # 2. Slope jump (linear -> quadratic) hard-fails even if small n is faster
    cur = copy.deepcopy(base)
    cur["families"]["F_linear"]["rungs"][1]["work"] = 10400
    cur["families"]["F_linear"]["rungs"][1]["excess_work"] = 400
    cur["families"]["F_linear"]["rungs"][2]["work"] = 11600
    cur["families"]["F_linear"]["rungs"][2]["excess_work"] = 1600
    cur["families"]["F_linear"]["rungs"][3]["work"] = 16400
    cur["families"]["F_linear"]["rungs"][3]["excess_work"] = 6400
    f, _, _ = compare_against_baseline(cur, base)
    require(any("excess-work slope" in msg for msg in f), f)
    # 3. Earlier cut rung hard-fails
    cur = copy.deepcopy(base)
    cur["families"]["F_linear"]["cut_rung"] = 16
    cur["families"]["F_linear"]["rungs"][3]["status"] = "declined"
    cur["families"]["F_linear"]["rungs"][3]["reason"] = "work-budget"
    f, _, _ = compare_against_baseline(cur, base)
    require(any("cut moved earlier" in msg for msg in f), f)
    # 4. Output SHA-256 mismatch hard-fails
    cur = copy.deepcopy(base)
    cur["setup"]["empty_history_013_transform"]["output_sha256"] = "bbb"
    f, _, _ = compare_against_baseline(cur, base)
    require(any("output_sha256 mismatch" in msg for msg in f), f)
    # 5. Cut resolution + flat collapse PASSES and reports improvements
    cur = copy.deepcopy(base)
    cur["families"]["F_linear"]["cut_rung"] = None
    for idx in (1, 2, 3, 4):
        cur["families"]["F_linear"]["rungs"][idx]["status"] = "accepted"
        cur["families"]["F_linear"]["rungs"][idx]["reason"] = "complete"
        cur["families"]["F_linear"]["rungs"][idx]["declarations"] = 5
        cur["families"]["F_linear"]["rungs"][idx]["work"] = 10500
        cur["families"]["F_linear"]["rungs"][idx]["excess_work"] = 500
        cur["families"]["F_linear"]["rungs"][idx]["calls"] = 105
    f, _, imp = compare_against_baseline(cur, base)
    require(not f and len(imp) >= 2, (f, imp))
    # 6. Noisy wall-time drift warns only (unless strict_wall=True)
    cur = copy.deepcopy(base)
    cur["setup"]["prepare"]["wall_s"] = 130.0
    f, w, _ = compare_against_baseline(cur, base, strict_wall=False)
    require(not f and len(w) == 1, (f, w))
    f2, _, _ = compare_against_baseline(cur, base, strict_wall=True)
    require(len(f2) == 1, f2)
    # A missing workload or different data is not a speed improvement.
    name = ARCHIVE_PASSING_ANCHORS[0][0]
    rung = base["families"]["F_linear"]["rungs"][0]
    rung["input_sha256"] = "input"
    base["archive_anchors"] = {"cases": {name: dict(rung, output_sha256="answer")}}
    require(compare_against_baseline(copy.deepcopy(base), base) == ([], [], []), base)
    for reason, mutate in (
        ("missing family", lambda d: d["families"].clear()),
        ("missing rung", lambda d: d["families"]["F_linear"]["rungs"].pop(0)),
        ("duplicate rung", lambda d: d["families"]["F_linear"]["rungs"].append(rung)),
        ("input_sha256 mismatch", lambda d: d["families"]["F_linear"]["rungs"][0].pop("input_sha256")),
        ("missing case", lambda d: d["archive_anchors"]["cases"].clear()),
        ("input_sha256 mismatch", lambda d: d["archive_anchors"]["cases"][name].update(input_sha256="other")),
        ("output_sha256 mismatch", lambda d: d["archive_anchors"]["cases"][name].update(output_sha256="other")),
    ):
        cur = copy.deepcopy(base)
        mutate(cur)
        f, _, _ = compare_against_baseline(cur, base)
        require(any(reason in msg for msg in f), (reason, f))
    print("Self-test passed (regression, improvement and workload identity checks).", flush=True)


def print_summary(report: dict):
    print(DISCLAIMER, flush=True)
    p = report["setup"]["prepare"]
    print(
        f"setup.prepare: wall={p['wall_s']:.2f}s "
        f"kernel={p['program_sha256'][:12]} reader={p['reader_sha256'][:12]}",
        flush=True,
    )
    for k in ("empty_history_013_json", "empty_history_013_transform"):
        r = report["setup"][k]
        print(
            f"setup.{k}: {r['status']} {r['reason']} work={r['work']} calls={r['calls']} "
            f"wall={r['wall_s']:.3f}s" + (f" sha={r['output_sha256'][:12]}" if "output_sha256" in r else ""),
            flush=True,
        )
    for fam, data in report["families"].items():
        extra = ""
        if "alpha_excess_work_vs_value" in data:
            extra = f" alpha_val={data['alpha_excess_work_vs_value']}"
        print(
            f"family {fam}: alpha_excess_work={data['alpha_excess_work']}{extra} cut_rung={data['cut_rung']}",
            flush=True,
        )
        for r in data["rungs"]:
            print(
                f"  n={r['n']:2d} {r['status']:8s} {r['reason']:12s} "
                f"work={r['work']:10d} dwork={r['excess_work']:10d} "
                f"calls={r['calls']:7d} wall={r['wall_s']:.3f}s rss={r['rss_kib']}KiB",
                flush=True,
            )
    if "archive_anchors" in report:
        print(f"archive_anchors ({report['archive_anchors']['archive_sha256'][:12]}):", flush=True)
        for name, r in report["archive_anchors"]["cases"].items():
            print(
                f"  {name}: {r['status']:8s} {r['reason']:12s} decls={r['declarations']:2d} "
                f"work={r['work']:10d} calls={r['calls']:7d} wall={r['wall_s']:.3f}s",
                flush=True,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("binary", type=Path, nargs="?", help="path to cetta binary")
    parser.add_argument("mettapedia", type=Path, nargs="?", help="path to MeTTapedia checkout")
    parser.add_argument("--baseline", type=Path, default=DEFAULT_BASELINE,
                        help=f"baseline JSON path (default: {DEFAULT_BASELINE.name})")
    parser.add_argument("--record", action="store_true",
                        help="record measurements to --baseline instead of gating against it")
    parser.add_argument("--archive", type=Path,
                        help="optional Arena tar archive for Tier-2 pinned anchor checks")
    parser.add_argument("--heavy-anchors", action="store_true",
                        help="include 082_RBTree.id_spec in Tier-2 archive anchors")
    parser.add_argument("--leanchecker", type=Path,
                        help="cross-check Lean ladder inputs against stock leanchecker")
    parser.add_argument("--archive-leanchecker", type=Path,
                        help="stock checker for the archived release when it differs from the synthetic tests")
    parser.add_argument("--strict-wall", action="store_true",
                        help="promote advisory wall-time warnings to hard failures")
    parser.add_argument("--self-test", action="store_true",
                        help="run synthetic gate self-tests (can run without binary/mettapedia)")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        if not args.binary:
            return
    require(args.binary and args.mettapedia, "binary and mettapedia arguments are required")

    binary = args.binary.resolve(strict=True)
    metta = args.mettapedia.resolve(strict=True) / "metta"
    checker = find_leanchecker(metta.parent / "lean/mettapedia", args.leanchecker)

    with tempfile.TemporaryDirectory(prefix="perf-ladder-") as td:
        work_dir = Path(td)
        setup, kernel = measure_setup(
            binary, metta / "mm0/lean/arena/013_thmProof.ndjson", work_dir, checker
        )
        families = {
            "A1_irrel": measure_lean_family(
                "A1_irrel", gen_a1_irrel, [0, 2, 4, 8, 16, 32], binary, kernel, checker
            ),
            "A2_discard": measure_lean_family(
                "A2_discard", gen_a2_discard, [0, 2, 4, 8, 16, 32], binary, kernel, checker
            ),
            "A3_nat_lit_add": measure_lean_family(
                "A3_nat_lit_add", gen_a3_nat_lit_add, [0, 2, 4, 8, 16, 32, 64], binary, kernel, checker,
                value_fn=lambda k: 0 if k == 0 else (1 << k) - 1,
            ),
            "A4_let_chain": measure_lean_family(
                "A4_let_chain", gen_a4_let_chain, [0, 4, 8, 16, 32, 64], binary, kernel, checker
            ),
            "B1_tcalc_compile": measure_b1_tcalc_compile(binary, work_dir, [0, 10, 20, 40, 80]),
            "B2_tcalc_collection_replay": measure_b2_tcalc_collection_replay(
                binary, work_dir, [0, 4, 8, 16, 32]
            ),
        }
        report = {
            "schema_version": 2,
            "note": DISCLAIMER,
            "binary_sha256": sha256_file(binary),
            "thresholds": {
                "work_ratio_limit": WORK_RATIO_LIMIT,
                "work_abs_slack": WORK_ABS_SLACK,
                "alpha_delta_limit": ALPHA_DELTA_LIMIT,
                "wall_ratio_limit": WALL_RATIO_LIMIT,
                "rss_ratio_limit": RSS_RATIO_LIMIT,
            },
            "setup": setup,
            "families": families,
        }
        if args.archive:
            report["archive_anchors"] = measure_archive_anchors(
                args.archive.resolve(strict=True), binary, kernel,
                args.archive_leanchecker.resolve(strict=True) if args.archive_leanchecker else checker,
                args.heavy_anchors
            )

    print_summary(report)

    if args.record:
        args.baseline.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        print(f"Recorded baseline to {args.baseline.name}", flush=True)
        return

    require(args.baseline.is_file(), f"baseline not found: {args.baseline} (run with --record first)")
    baseline = json.loads(args.baseline.read_text())
    require(baseline["schema_version"] == report["schema_version"], "incompatible measurement schema")
    failures, warnings, improvements = compare_against_baseline(
        report, baseline, strict_wall=args.strict_wall
    )
    for msg in improvements:
        print("IMPROVED:", msg, flush=True)
    for msg in warnings:
        print("WARN:", msg, flush=True)
    for msg in failures:
        print("FAIL:", msg, flush=True)
    require(not failures, f"{len(failures)} performance/correctness regression(s) detected")
    print("Performance-regression ladder PASSED.", flush=True)


if __name__ == "__main__":
    main()
