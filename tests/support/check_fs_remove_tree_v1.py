#!/usr/bin/env python3
"""Differential verification of descriptor-relative fs:remove-directory-at and
fs:remove-tree (strict and ignore-errors) against CPython 3.12 on copied
fixtures across PeTTa, HE, and Prime."""

from __future__ import annotations

import argparse
import base64
import errno
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from engine_features import languages

IMPORTS = {
    "petta": (
        "!(import! &self (library fs))\n"
        "!(import! &self (library binary))\n"
    ),
    "he": (
        "!(import! &self fs)\n"
        "!(import! &self binary)\n"
    ),
    "prime": (
        "!(import! &self fs)\n"
        "!(import! &self binary)\n"
    ),
}

HELPERS_STD = """
(= (raw $b64) (binary:from-raw-bytes (binary:base64-decode $b64)))
(= (id-tree $res)
   (case $res
     (((fs:tree-removed $rm $rf) (fs:tree-removed $rm $rf))
      ($o $o))))
(= (show-tree $res)
   (case (id-tree $res)
     (((fs:tree-removed $rm $rf) (TREE-OK $rm $rf))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $path $code $obs))
      ($o (RAW $o)))))
(= (show-unit $res)
   (case $res
     ((() UNIT-OK)
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $path $code $obs))
      ($o (SYM $o)))))
"""

HELPERS_PRIME = """
(= (raw $b64) (binary:from-raw-bytes (binary:base64-decode $b64)))
(= (id-tree $res)
   (case $res
     (((fs:tree-removed $rm $rf) (fs:tree-removed $rm $rf))
      ($o $o))){$rm $rf $o})
(= (show-tree $res)
   (case (id-tree $res)
     (((fs:tree-removed $rm $rf) (TREE-OK $rm $rf))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $path $code $obs))
      ($o (RAW $o)))){$rm $rf $kind $op $path $code $obs $pos $msg $o})
(= (show-unit $res)
   (case $res
     ((() UNIT-OK)
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $path $code $obs))
      ($o (SYM $o)))){$kind $op $path $code $obs $pos $msg $o})
"""

HELPERS = {
    "petta": HELPERS_STD,
    "he": HELPERS_STD,
    "prime": HELPERS_PRIME,
}


def b64(data: bytes) -> str:
    return base64.b64encode(data).decode("ascii")


def norm_sym(s: str) -> str:
    return s.replace(".", ":")


def let_chain(dialect: str, bindings: list[tuple[str, str]], body: str) -> str:
    out = body
    for var, expr in reversed(bindings):
        if dialect == "prime":
            out = f"(let {var} {expr} {out}){{{var}}}"
        else:
            out = f"(let {var} {expr} {out})"
    return f"!{out}\n"


def parse_line(line: str) -> tuple[str, object]:
    assert line.startswith("(RESULT ") and line.endswith(")"), line
    body = line[len("(RESULT ") : -1]
    if body == "UNIT-OK":
        return ("unit-ok", None)
    m = re.match(r"^\(SYM (\S+)\)$", body)
    if m:
        return ("sym", norm_sym(m.group(1)))
    m = re.match(r"^\(TREE-OK (-?\d+) (-?\d+)\)$", body)
    if m:
        return ("tree-ok", (int(m.group(1)), int(m.group(2))))
    m = re.match(r'^\(FAIL (\S+) (\S+) "([^"]*)" (-?\d+) (-?\d+)\)$', body)
    if m:
        return ("fail", (norm_sym(m.group(1)), m.group(2), m.group(3), int(m.group(4)), int(m.group(5))))
    return ("raw", body)


def run_prog(binary: Path, dialect: str, code: str, cwd: Path, work: Path, tag: str) -> list[tuple[str, object]]:
    prog = work / f"fs_rmtree_{dialect}_{tag}.metta"
    prog.write_text(IMPORTS[dialect] + HELPERS[dialect] + code, encoding="utf-8")
    proc = subprocess.run(
        [str(binary.resolve()), "--lang", dialect, str(prog)],
        cwd=str(cwd),
        capture_output=True,
        timeout=60,
    )
    stdout = proc.stdout.decode("utf-8", "surrogateescape")
    stderr = proc.stderr.decode("utf-8", "surrogateescape")
    if proc.returncode != 0:
        raise SystemExit(
            f"{dialect}/{tag}: exit {proc.returncode}\nSTDOUT:\n{stdout[-2000:]}\nSTDERR:\n{stderr[-2000:]}"
        )
    out = []
    for line in stdout.splitlines():
        if line.startswith("(RESULT ") and line.endswith(")"):
            out.append(parse_line(line))
    return out


def snapshot_tree(root: Path) -> set[tuple[str, str]]:
    """Snapshot relative paths & kinds beneath root without following symlinks."""
    if not os.path.lexists(root):
        return set()
    out: set[tuple[str, str]] = set()
    root_b = os.fsencode(str(root))
    stack: list[tuple[bytes, bytes]] = [(root_b, b"")]
    while stack:
        cur, rel = stack.pop()
        if rel:
            st = os.lstat(cur)
            kind = "lnk" if os.path.islink(cur) else ("dir" if os.path.isdir(cur) else "other")
            out.add((rel.decode("utf-8", "surrogateescape"), kind))
            if kind != "dir":
                continue
        try:
            names = os.listdir(cur)
        except PermissionError:
            out.add(((rel + b"/<unreadable>").decode("utf-8", "surrogateescape"), "perm"))
            continue
        for name in names:
            cpath = os.path.join(cur, name)
            crel = os.path.join(rel, name) if rel else name
            stack.append((cpath, crel))
    return out


def populate_rich_fixture(base: Path, external_dir: Path, external_file: Path) -> int:
    """Create a rich tree with nested dirs, files, FIFO, symlinks, and non-UTF8 bytes.
    Returns total removable entry+dir count (including base itself)."""
    base.mkdir()
    (base / "a.txt").write_bytes(b"alpha")
    (base / "empty_sub").mkdir()
    nested = base / "sub" / "inner"
    nested.mkdir(parents=True)
    (nested / "b.bin").write_bytes(b"\x00\x01\x02")
    os.mkfifo(base / "sub" / "pipe_in_tree")
    os.symlink(str(external_dir), base / "link_to_ext_dir")
    os.symlink(str(external_file), base / "sub" / "link_to_ext_file")
    os.symlink(str(base / "no_such_target"), base / "dangling_link")
    # Non-UTF8 directory & file inside tree
    raw_dir = os.path.join(os.fsencode(str(base)), b"raw\x80dir")
    os.mkdir(raw_dir)
    with open(os.path.join(raw_dir, b"raw\xfffile"), "wb") as f:
        f.write(b"raw")
    # Entries: a.txt, empty_sub, sub, inner, b.bin, pipe_in_tree,
    # link_to_ext_dir, link_to_ext_file, dangling_link, raw\x80dir, raw\xfffile, base = 12
    return 12


def populate_locked_fixture(base: Path) -> None:
    """Create a fixture with a 0500 subdir, a 0000 subdir, and deletable siblings."""
    (base / "a_locked").mkdir(parents=True)
    (base / "a_locked" / "stuck.txt").write_bytes(b"stuck")
    (base / "c_unreadable").mkdir(parents=True)
    (base / "c_unreadable" / "hidden.txt").write_bytes(b"hidden")
    (base / "b_deletable").mkdir(parents=True)
    (base / "b_deletable" / "bye.txt").write_bytes(b"bye")
    (base / "top_bye.txt").write_bytes(b"top")
    os.chmod(base / "a_locked", 0o500)
    os.chmod(base / "c_unreadable", 0o000)


def unlock_tree(base: Path) -> None:
    for sub in ("a_locked", "c_unreadable"):
        p = base / sub
        if os.path.lexists(p):
            try:
                os.chmod(p, 0o700)
            except OSError:
                pass


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--dialect", action="append", choices=sorted(IMPORTS))
    args = parser.parse_args()
    dialects = args.dialect or languages(args.binary.resolve())

    failures = []
    total = 0
    non_root = os.getuid() != 0

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        for dialect in dialects:
            d = root / f"case_{dialect}"
            d.mkdir()

            # External protected targets (MUST survive every tree removal untouched!)
            ext_dir = d / "ext_keep_dir"
            ext_dir.mkdir()
            (ext_dir / "keep.txt").write_bytes(b"never-touch")
            ext_file = d / "ext_keep_file.txt"
            ext_file.write_bytes(b"keep-file")

            # Twin fixtures for CPython oracle vs CeTTa
            rich_py = d / "rich_py"
            rich_cetta = d / "rich_cetta"
            rich_count = populate_rich_fixture(rich_py, ext_dir, ext_file)
            populate_rich_fixture(rich_cetta, ext_dir, ext_file)
            shutil.rmtree(rich_py)
            rich_py_after = snapshot_tree(rich_py)

            # Deep tree (40 nested dirs + leaf) under a parent directory-reader
            holder = d / "holder"
            holder.mkdir()
            cur = holder / "deep"
            cur.mkdir()
            for i in range(39):
                cur = cur / f"d{i}"
                cur.mkdir()
            (cur / "leaf.txt").write_bytes(b"bottom")
            deep_count = 40 + 1

            # Trailing-slash real dir
            (d / "trailing_real").mkdir()
            (d / "trailing_real" / "x.txt").write_bytes(b"x")

            # Top-level symlinks & non-dir targets (MUST NOT be deleted or followed!)
            os.symlink(str(ext_dir), d / "sym_to_dir")
            os.symlink(str(ext_file), d / "sym_to_file")
            os.symlink(str(d / "nonexistent_target"), d / "sym_dangling")
            reg = d / "regular.txt"
            reg.write_bytes(b"reg")

            # Guarded directory for "." / ".." checks
            guard = d / "guard_dir"
            guard.mkdir()
            (guard / "stay.txt").write_bytes(b"stay")

            # Empty/non-empty dirs for remove-directory-at
            (d / "empty_cwd").mkdir()
            (holder / "empty_rel").mkdir()
            (holder / "nonempty_rel").mkdir()
            (holder / "nonempty_rel" / "f.txt").write_bytes(b"f")

            # Locked permission fixtures (when non-root)
            locked_strict = d / "locked_strict"
            locked_ig_py = d / "locked_ig_py"
            locked_ig_cetta = d / "locked_ig_cetta"
            locked_ig_py_after: set[tuple[str, str]] = set()
            if non_root:
                populate_locked_fixture(locked_strict)
                populate_locked_fixture(locked_ig_py)
                populate_locked_fixture(locked_ig_cetta)
                shutil.rmtree(locked_ig_py, ignore_errors=True)
                locked_ig_py_after = snapshot_tree(locked_ig_py)

            blocks: list[str] = []
            expected: list[tuple[str, object]] = []

            try:
                # 1. remove-directory-at checks
                blocks.append(
                    let_chain(
                        dialect,
                        [
                            ("$h", '(fs:open-directory-at cwd "holder" ("no-follow"))'),
                            ("$_r1", '(println! (RESULT (show-unit (fs:remove-directory-at cwd "empty_cwd"))))'),
                            ("$_r2", '(println! (RESULT (show-unit (fs:remove-directory-at $h "empty_rel"))))'),
                            ("$_r3", '(println! (RESULT (show-unit (fs:remove-directory-at $h "nonempty_rel"))))'),
                            ("$_r4", '(println! (RESULT (show-unit (fs:remove-directory-at $h "missing_dir"))))'),
                            ("$_r5", '(println! (RESULT (show-unit (fs:remove-directory-at cwd "regular.txt"))))'),
                            ("$_r6", '(println! (RESULT (show-unit (fs:remove-directory-at cwd "sym_to_dir"))))'),
                            ("$_r7", f'(println! (RESULT (show-unit (fs:remove-directory-at cwd (raw "{b64(b"a\x00b")}")))))'),
                            ("$_ch", "(fs:close $h)"),
                            ("$_r8", '(println! (RESULT (show-unit (fs:remove-directory-at $h "nonempty_rel"))))'),
                        ],
                        "()",
                    )
                )
                expected.extend([
                    ("remove-directory-at cwd empty -> ok", ("unit-ok", None)),
                    ("remove-directory-at dir-reader empty -> ok", ("unit-ok", None)),
                    ("remove-directory-at non-empty -> ENOTEMPTY", ("fail-errno", "remove-directory-at", errno.ENOTEMPTY)),
                    ("remove-directory-at missing -> ENOENT", ("fail-errno", "remove-directory-at", errno.ENOENT)),
                    ("remove-directory-at regular file -> ENOTDIR", ("fail-errno", "remove-directory-at", errno.ENOTDIR)),
                    ("remove-directory-at symlink -> ENOTDIR", ("fail-errno", "remove-directory-at", errno.ENOTDIR)),
                    ("remove-directory-at NUL -> invalid-argument", ("fail-kind", "fs:invalid-argument", "remove-directory-at")),
                    ("remove-directory-at closed dir -> invalid-handle", ("fail-kind", "fs:invalid-handle", "remove-directory-at")),
                ])

                # 2. remove-tree rich tree, deep dir-reader tree, trailing slash, symlinks, non-dir, missing, safety guards
                blocks.append(
                    let_chain(
                        dialect,
                        [
                            ("$_t1", '(println! (RESULT (show-tree (fs:remove-tree cwd "rich_cetta" strict))))'),
                            ("$h", '(fs:open-directory-at cwd "holder" ("no-follow"))'),
                            ("$_t2", '(println! (RESULT (show-tree (fs:remove-tree $h "deep" strict))))'),
                            ("$_ch", "(fs:close $h)"),
                            ("$_t3", '(println! (RESULT (show-tree (fs:remove-tree cwd "trailing_real//" strict))))'),
                            # Top-level symlinks (strict + ignore-errors, including trailing slash!)
                            ("$_s1", '(println! (RESULT (show-tree (fs:remove-tree cwd "sym_to_dir" strict))))'),
                            ("$_s2", '(println! (RESULT (show-tree (fs:remove-tree cwd "sym_to_dir" ignore-errors))))'),
                            ("$_s3", '(println! (RESULT (show-tree (fs:remove-tree cwd "sym_to_dir/" strict))))'),
                            ("$_s4", '(println! (RESULT (show-tree (fs:remove-tree cwd "sym_to_file" strict))))'),
                            ("$_s5", '(println! (RESULT (show-tree (fs:remove-tree cwd "sym_dangling" strict))))'),
                            # Regular file & missing & empty path
                            ("$_f1", '(println! (RESULT (show-tree (fs:remove-tree cwd "regular.txt" strict))))'),
                            ("$_f2", '(println! (RESULT (show-tree (fs:remove-tree cwd "regular.txt" ignore-errors))))'),
                            ("$_m1", '(println! (RESULT (show-tree (fs:remove-tree cwd "no_such_tree" strict))))'),
                            ("$_m2", '(println! (RESULT (show-tree (fs:remove-tree cwd "no_such_tree" ignore-errors))))'),
                            ("$_m3", '(println! (RESULT (show-tree (fs:remove-tree cwd "" strict))))'),
                            # Safety guards for /, ., ..
                            ("$_g1", '(println! (RESULT (show-tree (fs:remove-tree cwd "/" strict))))'),
                            ("$_g2", '(println! (RESULT (show-tree (fs:remove-tree cwd "guard_dir/." strict))))'),
                            ("$_g3", '(println! (RESULT (show-tree (fs:remove-tree cwd "guard_dir/.." strict))))'),
                            ("$_g4", '(println! (RESULT (show-tree (fs:remove-tree cwd "guard_dir/." ignore-errors))))'),
                            # Closed handle & invalid args
                            ("$_iv1", '(println! (RESULT (show-tree (fs:remove-tree $h "deep" ignore-errors))))'),
                            ("$_iv2", '(println! (RESULT (show-tree (fs:remove-tree cwd "guard_dir" bogus-mode))))'),
                            ("$_iv3", f'(println! (RESULT (show-tree (fs:remove-tree cwd (raw "{b64(b"a\x00b")}") strict))))'),
                        ],
                        "()",
                    )
                )
                expected.extend([
                    ("remove-tree rich fixture strict", ("tree-ok", (rich_count, 0))),
                    ("remove-tree 40-deep via dir-reader", ("tree-ok", (deep_count, 0))),
                    ("remove-tree trailing slashes real dir", ("tree-ok", (2, 0))),
                    ("remove-tree top-level symlink-to-dir strict -> ELOOP", ("fail-path-errno", "remove-tree", "sym_to_dir", errno.ELOOP)),
                    ("remove-tree top-level symlink-to-dir ignore-errors", ("tree-ok", (0, 1))),
                    ("remove-tree top-level symlink-to-dir/ strict -> ELOOP", ("fail-path-errno", "remove-tree", "sym_to_dir", errno.ELOOP)),
                    ("remove-tree top-level symlink-to-file strict -> ELOOP", ("fail-path-errno", "remove-tree", "sym_to_file", errno.ELOOP)),
                    ("remove-tree top-level dangling symlink strict -> ELOOP", ("fail-path-errno", "remove-tree", "sym_dangling", errno.ELOOP)),
                    ("remove-tree regular file strict -> ENOTDIR", ("fail-path-errno", "remove-tree", "regular.txt", errno.ENOTDIR)),
                    ("remove-tree regular file ignore-errors", ("tree-ok", (0, 1))),
                    ("remove-tree missing strict -> ENOENT", ("fail-path-errno", "remove-tree", "no_such_tree", errno.ENOENT)),
                    ("remove-tree missing ignore-errors", ("tree-ok", (0, 1))),
                    ("remove-tree empty path strict -> ENOENT", ("fail-path-errno", "remove-tree", "", errno.ENOENT)),
                    ("remove-tree / refused -> EBUSY", ("fail-path-errno", "remove-tree", "/", errno.EBUSY)),
                    ("remove-tree guard_dir/. refused -> EINVAL", ("fail-path-errno", "remove-tree", "guard_dir/.", errno.EINVAL)),
                    ("remove-tree guard_dir/.. refused -> EINVAL", ("fail-path-errno", "remove-tree", "guard_dir/..", errno.EINVAL)),
                    ("remove-tree guard_dir/. ignore-errors -> (0 1)", ("tree-ok", (0, 1))),
                    ("remove-tree closed dir -> invalid-handle", ("fail-kind", "fs:invalid-handle", "remove-tree")),
                    ("remove-tree bogus mode -> invalid-argument", ("fail-kind", "fs:invalid-argument", "remove-tree")),
                    ("remove-tree NUL path -> invalid-argument", ("fail-kind", "fs:invalid-argument", "remove-tree")),
                ])

                # 3. Partial permission failures (strict vs ignore-errors) on copied locked fixtures
                if non_root:
                    blocks.append(
                        let_chain(
                            dialect,
                            [
                                ("$_ls", '(println! (RESULT (show-tree (fs:remove-tree cwd "locked_strict" strict))))'),
                                ("$_li", '(println! (RESULT (show-tree (fs:remove-tree cwd "locked_ig_cetta" ignore-errors))))'),
                            ],
                            "()",
                        )
                    )
                    expected.extend([
                        ("remove-tree locked strict -> EACCES inside locked_strict/", ("fail-prefix-errno", "remove-tree", "locked_strict/", errno.EACCES)),
                        ("remove-tree locked ignore-errors -> removed>0 refused>0", ("tree-partial", 3, 3)),
                    ])

                got_list = run_prog(binary=args.binary, dialect=dialect, code="".join(blocks), cwd=d, work=root, tag="all")
                if len(got_list) != len(expected):
                    raise SystemExit(f"{dialect}: expected {len(expected)} results, got {len(got_list)}\n{got_list}")

                for (label, want), got in zip(expected, got_list):
                    total += 1
                    kind = want[0]
                    if kind == "fail-errno":
                        _, op_name, want_code = want
                        if got[0] != "fail" or got[1][1] != op_name or got[1][3] != want_code:
                            failures.append((dialect, label, got, want))
                    elif kind == "fail-path-errno":
                        _, op_name, want_path, want_code = want
                        if got[0] != "fail" or got[1][1] != op_name or got[1][2] != want_path or got[1][3] != want_code:
                            failures.append((dialect, label, got, want))
                    elif kind == "fail-prefix-errno":
                        _, op_name, want_prefix, want_code = want
                        if (
                            got[0] != "fail"
                            or got[1][1] != op_name
                            or not got[1][2].startswith(want_prefix)
                            or got[1][3] != want_code
                        ):
                            failures.append((dialect, label, got, want))
                    elif kind == "fail-kind":
                        _, want_kind, op_name = want
                        if got[0] != "fail" or got[1][0] != want_kind or got[1][1] != op_name:
                            failures.append((dialect, label, got, want))
                    elif kind == "tree-partial":
                        _, min_rm, min_rf = want
                        if got[0] != "tree-ok" or got[1][0] < min_rm or got[1][1] < min_rf:
                            failures.append((dialect, label, got, want))
                    else:
                        if got != want:
                            failures.append((dialect, label, got, want))

                # Post-state filesystem verification vs CPython oracle!
                checks = [
                    ("disk: rich_cetta matches CPython post-state", snapshot_tree(rich_cetta), rich_py_after),
                    ("disk: ext_keep_dir/keep.txt intact", (ext_dir / "keep.txt").read_bytes(), b"never-touch"),
                    ("disk: ext_keep_file.txt intact", ext_file.read_bytes(), b"keep-file"),
                    ("disk: sym_to_dir intact", os.path.islink(d / "sym_to_dir"), True),
                    ("disk: sym_to_file intact", os.path.islink(d / "sym_to_file"), True),
                    ("disk: sym_dangling intact", os.path.islink(d / "sym_dangling"), True),
                    ("disk: regular.txt intact", reg.read_bytes(), b"reg"),
                    ("disk: guard_dir/stay.txt intact", (guard / "stay.txt").read_bytes(), b"stay"),
                    ("disk: holder/deep gone", os.path.lexists(holder / "deep"), False),
                    ("disk: trailing_real gone", os.path.lexists(d / "trailing_real"), False),
                ]
                if non_root:
                    checks.append(
                        (
                            "disk: locked_ig_cetta post-state matches CPython ignore_errors",
                            snapshot_tree(locked_ig_cetta),
                            locked_ig_py_after,
                        )
                    )
                for label, got_val, want_val in checks:
                    total += 1
                    if got_val != want_val:
                        failures.append((dialect, label, got_val, want_val))
            finally:
                if non_root:
                    unlock_tree(locked_strict)
                    unlock_tree(locked_ig_py)
                    unlock_tree(locked_ig_cetta)

    for dialect, label, got, want in failures[:40]:
        print(f"FAIL [{dialect}] {label}:\n  got  {got!r}\n  want {want!r}")
    print(f"fs remove-tree vs CPython: {total} checks ({','.join(dialects)}), {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
