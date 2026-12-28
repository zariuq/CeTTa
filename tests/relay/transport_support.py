"""Run the dependent transport examples and measure checked observations."""
from pathlib import Path
from statistics import median
import subprocess
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from gslt2parse_schema_v1 import Symbol as S, parse_sexprs


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def run(binary, source):
    args = [str(source)] if isinstance(source, Path) else ["-e", source]
    proc = subprocess.run([binary, "--quiet", "--lang", "relay", *args],
                          cwd=ROOT, capture_output=True, text=True, timeout=60)
    check(proc.returncode == 0 and not proc.stderr,
          f"rc={proc.returncode} stderr={proc.stderr[:300]} stdout={proc.stdout[:300]}")
    return proc.stdout.splitlines()


def parse_row(row):
    check(row.startswith("[") and row.endswith("]"), f"unexpected row shape: {row[:200]}")
    value, = parse_sexprs(row[1:-1])
    return value


def measure_cmd(cmd, runs, expected_lines):
    rows = []
    for _ in range(runs):
        t0 = perf_counter()
        p = subprocess.run(
            ["perf", "stat", "-x,", "-e", "instructions:u", "--",
             "/usr/bin/time", "-f", "%M,RSS,", *cmd],
            cwd=ROOT, text=True, capture_output=True, timeout=60,
        )
        dt = perf_counter() - t0
        check(p.returncode == 0, f"bench failed: {p.stderr[:300]}")
        ins, rss, extra = [], [], []
        for line in p.stderr.splitlines():
            if ",instructions:u," in line:
                ins.append(int(line.split(",")[0]))
            elif ",RSS," in line:
                rss.append(int(line.split(",")[0]))
            elif line.strip():
                extra.append(line)
        check(not extra, f"unexpected stderr lines: {extra[:3]}")
        check(len(ins) == 1 and len(rss) == 1, f"unexpected perf/time stderr: {p.stderr[:300]}")
        out_lines = p.stdout.splitlines()
        check(out_lines == expected_lines, f"unexpected stdout: {out_lines[:3]} vs {expected_lines[:3]}")
        rows.append((ins[0], rss[0], dt))
    return tuple(map(median, zip(*rows)))


def explicit_j_lift(var_sym):
    return (
        S("J"), (S("Sort"), 0), S("Nat"),
        (S("fn"), S("z"), (S("Sort"), 0),
         (S("fn"), S("r"), (S("Id"), (S("Sort"), 0), S("Nat"), S("z")),
          (S("Id"), (S("Sort"), 1), S("Nat"), S("z")))),
        (S("Refl"), S("Nat")), S("Nat"), var_sym,
    )


def free_vars(expr):
    """Collect free names, including constants that must not be captured."""
    if isinstance(expr, S):
        return {expr.text}
    if not isinstance(expr, tuple) or not expr:
        return set()
    if expr[0] == S("fn") and len(expr) == 3 and isinstance(expr[1], S):
        return free_vars(expr[2]) - {expr[1].text}
    if expr[0] in (S("fn"), S("Pi"), S("Sigma")) and len(expr) == 4 and isinstance(expr[1], S):
        return free_vars(expr[2]) | (free_vars(expr[3]) - {expr[1].text})
    out = set()
    for part in expr:
        out |= free_vars(part)
    return out


def subst_free(expr, var_name, replacement, repl_fv=None):
    """Substitute one free variable in surface AST, rejecting variable capture."""
    if repl_fv is None:
        repl_fv = free_vars(replacement)
    if isinstance(expr, S):
        return replacement if expr.text == var_name else expr
    if not isinstance(expr, tuple) or not expr:
        return expr
    if expr[0] == S("fn") and len(expr) == 3 and isinstance(expr[1], S):
        if expr[1].text == var_name:
            return expr
        check(expr[1].text not in repl_fv,
              f"variable capture refused: binder {expr[1].text!r} captures {sorted(repl_fv)}")
        return (expr[0], expr[1], subst_free(expr[2], var_name, replacement, repl_fv))
    if expr[0] in (S("fn"), S("Pi"), S("Sigma")) and len(expr) == 4 and isinstance(expr[1], S):
        dom = subst_free(expr[2], var_name, replacement, repl_fv)
        if expr[1].text == var_name:
            return (expr[0], expr[1], dom, expr[3])
        check(expr[1].text not in repl_fv,
              f"variable capture refused: binder {expr[1].text!r} captures {sorted(repl_fv)}")
        return (expr[0], expr[1], dom, subst_free(expr[3], var_name, replacement, repl_fv))
    return tuple(subst_free(part, var_name, replacement, repl_fv) for part in expr)
