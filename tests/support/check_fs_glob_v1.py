#!/usr/bin/env python3
"""Differential verification of native fs:glob against CPython glob.glob across PeTTa, HE, and Prime."""

from __future__ import annotations

import argparse
import glob
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from engine_features import languages

IMPORTS = {
    "petta": "!(import! &self (library fs))\n!(import! &self (library binary))\n",
    "he": "!(import! &self fs)\n!(import! &self binary)\n",
    "prime": "!(import! &self fs)\n!(import! &self binary)\n",
}


def lit(text: str) -> str:
    return json.dumps(text)


def parse_glob_result(line: str) -> tuple[str, object]:
    """Parse (RESULT (fs:glob-matches (...))) or (RESULT (fs:failed KIND ...))."""
    assert line.startswith("(RESULT ") and line.endswith(")"), line
    body = line[len("(RESULT ") : -1]
    m_fail = re.match(r"^\(fs:failed (\S+) ", body)
    if m_fail:
        return ("failed", m_fail.group(1))
    assert body.startswith("(fs:glob-matches ") and body.endswith(")"), body
    inner = body[len("(fs:glob-matches ") : -1]
    if inner == "()":
        return ("matches", [])
    assert inner.startswith("(") and inner.endswith(")"), inner
    s = inner[1:-1]
    items: list[str] = []
    i = 0
    n = len(s)
    dec = json.JSONDecoder()
    while i < n:
        while i < n and s[i] == " ":
            i += 1
        if i >= n:
            break
        val, end = dec.raw_decode(s, i)
        if not isinstance(val, str):
            raise ValueError(f"expected string in glob matches, got {val!r}")
        items.append(val)
        i = end
    return ("matches", items)


def run_batch(binary: Path, dialect: str, exprs: list[str], cwd: Path, work: Path, tag: str) -> list[tuple[str, object]]:
    program = work / f"fs_glob_{dialect}_{tag}.metta"
    lines = [IMPORTS[dialect]]
    for expr in exprs:
        lines.append(f"!(println! (RESULT {expr}))\n")
    program.write_text("".join(lines), encoding="utf-8")
    proc = subprocess.run(
        [str(binary.resolve()), "--lang", dialect, str(program)],
        cwd=str(cwd),
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
    )
    if proc.returncode != 0:
        raise SystemExit(
            f"{dialect}/{tag}: exit {proc.returncode}\nSTDOUT:\n{proc.stdout[-2000:]}\nSTDERR:\n{proc.stderr[-2000:]}"
        )
    out = []
    for line in proc.stdout.splitlines():
        if line.startswith("(RESULT ") and line.endswith(")"):
            out.append(parse_glob_result(line))
    if len(out) != len(exprs):
        raise SystemExit(f"{dialect}/{tag}: expected {len(exprs)} results, got {len(out)}\n{proc.stdout[-2000:]}")
    return out


def bool_lit(dialect: str, flag: bool) -> str:
    return "True" if flag else "False"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--dialect", action="append", choices=sorted(IMPORTS))
    args = parser.parse_args()

    failures: list[tuple[str, str, object, object]] = []
    total = 0

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        tree = work / "tree"
        tree.mkdir()

        # Populate fixture covering dotfiles, nested dirs, symlinks, broken symlinks,
        # character classes, UTF-8 names, literal brackets/backslashes, unreadable dir, and symlink cycle.
        (tree / "alpha.txt").write_text("a")
        (tree / "beta.txt").write_text("b")
        (tree / "gamma.log").write_text("g")
        (tree / "a1").write_text("1")
        (tree / "a2").write_text("2")
        (tree / "a-").write_text("-")
        (tree / "a]").write_text("]")
        (tree / "a^").write_text("^")
        (tree / "a[b").write_text("[")
        (tree / "a\\b").write_text("\\")
        (tree / "café").write_text("u")
        (tree / "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab").write_text("redos")
        (tree / ".hidden").write_text("h")
        (tree / ".dotfile.txt").write_text("d")

        (tree / ".hdir").mkdir()
        (tree / ".hdir" / "inside").write_text("i")
        (tree / ".hdir" / ".deep").write_text("dd")

        (tree / "dir").mkdir()
        (tree / "dir" / "a").write_text("da")
        (tree / "dir" / "sub").mkdir()
        (tree / "dir" / "sub" / "a").write_text("dsa")
        (tree / "dir" / "sub" / ".secret").write_text("s")

        (tree / "empty_dir").mkdir()

        os.symlink(str(tree / "dir"), str(tree / "link_dir"))
        os.symlink(str(tree / "alpha.txt"), str(tree / "link_file"))
        os.symlink(str(tree / "does_not_exist"), str(tree / "broken"))
        os.symlink(str(tree / "broken_target_dir"), str(tree / "broken_dir"))

        noaccess = tree / "noaccess"
        noaccess.mkdir()
        (noaccess / "secret").write_text("x")
        os.chmod(noaccess, 0)

        exec_only = tree / "exec_only"
        exec_only.mkdir()
        (exec_only / "secret").write_text("x")
        os.chmod(exec_only, 0o111)

        read_only = tree / "read_only"
        read_only.mkdir()
        (read_only / "sub").mkdir()
        (read_only / "item").write_text("x")
        os.chmod(read_only, 0o444)

        cycle = work / "cycle"
        cycle.mkdir()
        (cycle / "leaf").write_text("l")
        os.symlink(str(cycle), str(cycle / "self"))

        t = str(tree)
        try:
            # 1-arg default glob(str(path)) cases (exact match against CPython glob.glob(pat))
            default_patterns = [
                "",
                t + "/missing",
                t + "/missing/*",
                t + "/missing/sub/file",
                t + "/dir/missing",
                t + "/noaccess",
                t + "/noaccess/",
                t + "/noaccess/*",
                t + "/noaccess/secret",
                t + "/exec_only",
                t + "/exec_only/",
                t + "/exec_only/*",
                t + "/exec_only/secret",
                t + "/read_only",
                t + "/read_only/",
                t + "/read_only/*",
                t + "/read_only/*/",
                t + "/read_only/item",
                t + "/alpha.txt",
                t + "/alpha.txt/",
                t + "/dir",
                t + "/dir/",
                t + "/dir//",
                t + "/dir//a",
                t + "/dir/./a",
                t + "/dir/../dir/a",
                t + "/dir//sub//a",
                t + "/dir/.",
                t + "/dir/..",
                t + "/link_dir",
                t + "/link_dir/",
                t + "/link_file",
                t + "/link_file/",
                t + "/broken",
                t + "/broken/",
                t + "/.hidden",
                t + "/.hdir",
                t + "/.hdir/",
                t + "/*",
                t + "/*/",
                t + "/*//",
                t + "/.*",
                t + "/.*/",
                t + "/[.]*",
                t + "/*/a",
                t + "/*//a",
                t + "/*/.",
                t + "/*/..",
                t + "/*/*/*",
                t + "/*.txt",
                t + "/a?",
                t + "/a[12]",
                t + "/a[!12]",
                t + "/a[^1]",
                t + "/a[]1]",
                t + "/a[!]1]",
                t + "/a[1-2]",
                t + "/a[2-1]",
                t + "/a[2-1-]",
                t + "/a[-1]",
                t + "/a[1-]",
                t + "/a[a-c-e-g]",
                t + "/a[--0]",
                t + "/a[0--]",
                t + "/a[0--1]",
                t + "/a[!0--]",
                t + "/a[b",
                t + "/a[]",
                t + "/a[!]",
                t + "/a\\b",
                t + "/caf?",
                t + "/caf??",
                t + "/a[*]*",
                t + "/*a*a*a*a*a*a*a*a*a*a*c",
                t + "/*a*a*a*a*a*a*a*a*a*a*b",
                t + "/**",
                "/dev/null",
                "/dev/null/*",
                "/",
                "//",
                "///",
            ]

            # Relative patterns executed with cwd=tree
            rel_patterns = [
                "*",
                "*/",
                "./*",
                "./*/",
                "./dir/",
                "./dir//a",
                "dir/./a",
                "dir/../dir/a",
                ".*",
                ".*/",
                "[.]*",
                "dir/",
                "alpha.txt/",
                "link_dir/",
                "link_file/",
                "broken",
                "broken/",
                "*/a",
                "dir/sub/*",
                ".",
                "..",
                "missing",
                "missing/*",
            ]

            # 3-arg (recursive, include_hidden) cases
            flag_cases = [
                (t + "/*", False, True),
                (t + "/*/", False, True),
                (t + "/**", True, False),
                (t + "/**/", True, False),
                (t + "/**/a", True, False),
                (t + "/**", True, True),
                (t + "/**/", True, True),
                (t + "/**/inside", True, False),
                (t + "/**/inside", True, True),
                (t + "/**/.secret", True, False),
                (t + "/**/.secret", True, True),
                (t + "/dir/**/a", True, False),
                (t + "/missing/**", True, False),
            ]

            # Relative recursive/include_hidden cases (cwd=tree)
            rel_flag_cases = [
                ("**", True, False),
                ("**/", True, False),
                ("**/a", True, False),
                ("**", True, True),
                ("**/inside", True, True),
                ("*", False, True),
            ]

            # 4-arg (root_dir) cases
            root_dir_cases = [
                ("*", False, False, t),
                ("*/", False, False, t),
                (".*", False, False, t),
                ("*", False, True, t),
                ("**/a", True, False, t),
                ("**", True, False, t),
                ("**/", True, False, t),
                ("", False, False, t),
                ("broken", False, False, t),
                ("broken/", False, False, t),
                (t + "/alpha.txt", False, False, str(work)),
                ("missing/*", False, False, t),
                ("*", False, False, str(work / "missing_root")),
            ]

            # Capture exact CPython reference outputs BEFORE running CeTTa on the exact same unchanged tree.
            py_default = [glob.glob(p) for p in default_patterns]
            py_flags = [glob.glob(p, recursive=r, include_hidden=h) for p, r, h in flag_cases]
            py_root = [glob.glob(p, recursive=r, include_hidden=h, root_dir=rd) for p, r, h, rd in root_dir_cases]

            old_cwd = os.getcwd()
            try:
                os.chdir(tree)
                py_rel = [glob.glob(p) for p in rel_patterns]
                py_rel_flags = [glob.glob(p, recursive=r, include_hidden=h) for p, r, h in rel_flag_cases]
            finally:
                os.chdir(old_cwd)

            # Symlink cycle safety check (must terminate cleanly and match CPython)
            py_cycle = glob.glob(str(cycle / "**/leaf"), recursive=True)

            for dialect in args.dialect or languages(args.binary.resolve()):
                exprs_abs = (
                    [f"(fs:glob {lit(p)})" for p in default_patterns]
                    + [
                        f"(fs:glob {lit(p)} {bool_lit(dialect, r)} {bool_lit(dialect, h)})"
                        for p, r, h in flag_cases
                    ]
                    + [
                        f"(fs:glob {lit(p)} {bool_lit(dialect, r)} {bool_lit(dialect, h)} {lit(rd)})"
                        for p, r, h, rd in root_dir_cases
                    ]
                    + [f"(fs:glob {lit(str(cycle / '**/leaf'))} {bool_lit(dialect, True)} {bool_lit(dialect, False)})"]
                    # Invalid arguments (YQBi decodes to b"a\x00b" with embedded NUL)
                    + [
                        "(fs:glob 42)",
                        "(fs:glob bare-symbol)",
                        '(fs:glob (binary:from-raw-bytes (binary:base64-decode "YQBi")))',
                        f"(fs:glob {lit(t + '/*')} maybe False)",
                        f"(fs:glob {lit(t + '/*')} False 123)",
                        f"(fs:glob {lit('*')} False False 99)",
                        '(fs:glob "*" False False (binary:from-raw-bytes (binary:base64-decode "YQBi")))',
                    ]
                )
                got_abs = run_batch(binary=args.binary, dialect=dialect, exprs=exprs_abs, cwd=work, work=work, tag="abs")
                expected_abs: list[tuple[str, tuple[str, object]]] = (
                    [(f"default:{p}", ("matches", w)) for p, w in zip(default_patterns, py_default)]
                    + [
                        (f"flags:{p}:rec={r}:hid={h}", ("matches", w))
                        for (p, r, h), w in zip(flag_cases, py_flags)
                    ]
                    + [
                        (f"root:{p}:rec={r}:hid={h}:rd={rd}", ("matches", w))
                        for (p, r, h, rd), w in zip(root_dir_cases, py_root)
                    ]
                    + [("symlink-cycle", ("matches", py_cycle))]
                    + [
                        ("invalid int pattern", ("failed", "fs:invalid-argument")),
                        ("invalid symbol pattern", ("failed", "fs:invalid-argument")),
                        ("invalid NUL in pattern", ("failed", "fs:invalid-argument")),
                        ("invalid recursive flag", ("failed", "fs:invalid-argument")),
                        ("invalid include-hidden flag", ("failed", "fs:invalid-argument")),
                        ("invalid int root-dir", ("failed", "fs:invalid-argument")),
                        ("invalid NUL in root-dir", ("failed", "fs:invalid-argument")),
                    ]
                )
                assert len(got_abs) == len(expected_abs)
                for (name, want), got in zip(expected_abs, got_abs):
                    total += 1
                    if got != want:
                        failures.append((dialect, name, got, want))

                exprs_rel = (
                    [f"(fs:glob {lit(p)})" for p in rel_patterns]
                    + [
                        f"(fs:glob {lit(p)} {bool_lit(dialect, r)} {bool_lit(dialect, h)})"
                        for p, r, h in rel_flag_cases
                    ]
                )
                got_rel = run_batch(binary=args.binary, dialect=dialect, exprs=exprs_rel, cwd=tree, work=work, tag="rel")
                expected_rel = (
                    [(f"rel:{p}", ("matches", w)) for p, w in zip(rel_patterns, py_rel)]
                    + [
                        (f"rel_flags:{p}:rec={r}:hid={h}", ("matches", w))
                        for (p, r, h), w in zip(rel_flag_cases, py_rel_flags)
                    ]
                )
                assert len(got_rel) == len(expected_rel)
                for (name, want), got in zip(expected_rel, got_rel):
                    total += 1
                    if got != want:
                        failures.append((dialect, name, got, want))
        finally:
            os.chmod(noaccess, 0o700)
            os.chmod(exec_only, 0o700)
            os.chmod(read_only, 0o700)

    for dialect, name, got, want in failures[:40]:
        print(f"FAIL [{dialect}] {name}:\n  got  {got!r}\n  want {want!r}")
    print(f"fs glob vs CPython: {total} checks, {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
