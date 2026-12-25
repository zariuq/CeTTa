#!/usr/bin/env python3
"""Differential verification of explicit fs:glob representation modes
(raw, surrogatepass, bytes) against CPython 3.12 glob.glob across PeTTa, HE, and Prime."""

from __future__ import annotations

import argparse
import base64
import json
import os
import pty
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from engine_features import languages

IMPORTS = {
    "petta": (
        "!(import! &self (library fs))\n"
        "!(import! &self (library binary))\n"
        "!(import! &self (library str))\n"
    ),
    "he": (
        "!(import! &self fs)\n"
        "!(import! &self binary)\n"
        "!(import! &self str)\n"
    ),
    "prime": (
        "!(import! &self fs)\n"
        "!(import! &self binary)\n"
        "!(import! &self str)\n"
    ),
}

HELPERS_STD = """
(= (raw $b64) (binary:from-raw-bytes (binary:base64-decode $b64)))
(= (b64-list $xs)
   (if (== $xs ()) ()
     (let $h (binary:base64-encode (binary:raw-bytes (car-atom $xs)))
       (let $t (b64-list (cdr-atom $xs))
         (cons-atom $h $t)))))
(= (show-glob $res)
   (case $res
     (((fs:glob-matches $xs) (GLOB-OK (b64-list $xs)))
      ((fs:unicode-encode-error $s $e $cp $msg) (GLOB-UEE $s $e $cp $msg))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg) (GLOB-FAIL $kind $op $code $obs))
      ($other (GLOB-RAW $other)))))
(= (id-obs $res)
   (case $res
     (((fs:stream-observed $blk $tty) (fs:stream-observed $blk $tty))
      ($other $other))))
(= (show-sinfo $res)
   (case (id-obs $res)
     (((fs:stream-observed $blk $tty) (SINFO-OK $blk $tty))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg) (SINFO-FAIL $kind $op $code $obs))
      ($other (SINFO-RAW $other)))))
"""

HELPERS_PRIME = """
(= (raw $b64) (binary:from-raw-bytes (binary:base64-decode $b64)))
(= (b64-list $xs)
   (if (== $xs ()) ()
     (let $h (binary:base64-encode (binary:raw-bytes (car-atom $xs)))
       (let $t (b64-list (cdr-atom $xs))
         (cons-atom $h $t)){$t}){$h}))
(= (show-glob $res)
   (case $res
     (((fs:glob-matches $xs) (GLOB-OK (b64-list $xs)))
      ((fs:unicode-encode-error $s $e $cp $msg) (GLOB-UEE $s $e $cp $msg))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg) (GLOB-FAIL $kind $op $code $obs))
      ($other (GLOB-RAW $other)))){$xs $s $e $cp $msg $kind $op $path $code $obs $pos $other})
(= (id-obs $res)
   (case $res
     (((fs:stream-observed $blk $tty) (fs:stream-observed $blk $tty))
      ($other $other))){$blk $tty $other})
(= (show-sinfo $res)
   (case (id-obs $res)
     (((fs:stream-observed $blk $tty) (SINFO-OK $blk $tty))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg) (SINFO-FAIL $kind $op $code $obs))
      ($other (SINFO-RAW $other)))){$blk $tty $kind $op $path $code $obs $pos $other})
"""

HELPERS = {
    "petta": HELPERS_STD,
    "he": HELPERS_STD,
    "prime": HELPERS_PRIME,
}


def b64(data: bytes) -> str:
    return base64.b64encode(data).decode("ascii")


def surrpass(text: str) -> bytes:
    return text.encode("utf-8", "surrogatepass")


def metta_bool(flag: bool) -> str:
    return "True" if flag else "False"


def parse_line(line: str) -> tuple[str, object]:
    assert line.startswith("(RESULT ") and line.endswith(")"), line
    body = line[len("(RESULT ") : -1]
    if body == "(GLOB-OK ())":
        return ("ok", [])
    m = re.match(r"^\(GLOB-OK \((.*)\)\)$", body)
    if m:
        items = [base64.b64decode(x) for x in re.findall(r'"([^"]*)"', m.group(1))]
        return ("ok", items)
    m = re.match(r'^\(GLOB-UEE (\d+) (\d+) (\d+) "([^"]*)"\)$', body)
    if m:
        return ("uee", (int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(4)))
    m = re.match(r"^\(GLOB-FAIL (\S+) (\S+) (-?\d+) (-?\d+)\)$", body)
    if m:
        return ("fail", (m.group(1).replace(".", ":"), m.group(2), int(m.group(3)), int(m.group(4))))
    m = re.match(r"^\(SINFO-OK (-?\d+) (True|False|true|false)\)$", body)
    if m:
        return ("sinfo-ok", (int(m.group(1)), m.group(2).lower() == "true"))
    m = re.match(r"^\(SINFO-FAIL (\S+) (\S+) (-?\d+) (-?\d+)\)$", body)
    if m:
        return ("sinfo-fail", (m.group(1).replace(".", ":"), m.group(2), int(m.group(3)), int(m.group(4))))
    return ("raw", body)


def cpython_glob_str(pat: str, rec: bool, hid: bool, rd: str | None) -> tuple[str, object]:
    import glob

    try:
        res = glob.glob(pat, recursive=rec, include_hidden=hid, root_dir=rd if rd else None)
        return ("ok", [surrpass(x) for x in res])
    except UnicodeEncodeError as exc:
        return ("uee", (exc.start, exc.end, ord(exc.object[exc.start]), exc.reason))
    except ValueError:
        return ("fail", ("fs:value-error", "glob", 0, 0))


def cpython_glob_bytes(pat: bytes, rec: bool, hid: bool, rd: bytes | None) -> tuple[str, object]:
    import glob

    try:
        res = glob.glob(pat, recursive=rec, include_hidden=hid, root_dir=rd if rd else None)
        return ("ok", list(res))
    except ValueError:
        return ("fail", ("fs:value-error", "glob", 0, 0))


def run_dialect(binary: Path, dialect: str, stmts: list[str], cwd: Path, work: Path) -> list[tuple[str, object]]:
    prog = work / f"fs_glob_modes_{dialect}.metta"
    prog.write_text(IMPORTS[dialect] + HELPERS[dialect] + "".join(stmts), encoding="utf-8")
    proc = subprocess.run(
        [str(binary.resolve()), "--lang", dialect, str(prog)],
        cwd=str(cwd),
        capture_output=True,
        timeout=60,
    )
    stdout = proc.stdout.decode("utf-8", "surrogateescape")
    stderr = proc.stderr.decode("utf-8", "surrogateescape")
    if proc.returncode != 0:
        raise SystemExit(f"{dialect}: exit {proc.returncode}\nSTDOUT:\n{stdout[-2000:]}\nSTDERR:\n{stderr[-2000:]}")
    out: list[tuple[str, object]] = []
    for line in stdout.splitlines():
        if line.startswith("(RESULT ") and line.endswith(")"):
            out.append(parse_line(line))
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--dialect", action="append", choices=sorted(IMPORTS))
    args = parser.parse_args()
    dialects = args.dialect or languages(args.binary.resolve())

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        tree = root / "tree"
        tree.mkdir()
        tree_b = os.fsencode(str(tree))

        os.mkdir(os.path.join(tree_b, b"d1"))
        os.mkdir(os.path.join(tree_b, b"knowledge-priors"))
        os.mkdir(os.path.join(tree_b, b"bad\x80dir"))
        os.mkdir(os.path.join(tree_b, b"bad\x80dir", b"sub\xc3("))
        for rel in [
            b"d1/a.md",
            b"knowledge-priors/alpha.md",
            b"knowledge-priors/\xc3\xa9.md",
            b"knowledge-priors/\x80.md",
            b"knowledge-priors/a\x80.md",
            b"knowledge-priors/\xf0\x9f\x98\x80.md",
            b"bad\x80dir/ok.md",
            b"bad\x80dir/bad\xfffile.md",
            b"bad\x80dir/trunc\xe2\x82.md",
            b"bad\x80dir/wtf8\xed\xb2\x80.md",
            b"bad\x80dir/\x80start.md",
            b"bad\x80dir/\x90start.md",
            b"bad\x80dir/.hidden\x80.md",
            b"bad\x80dir/sub\xc3(/deep\xfe.md",
            b"\xc3\xa9.md",
            b"\x80.md",
            b"a\x80.md",
            b"\xf0\x9f\x98\x80.md",
        ]:
            with open(os.path.join(tree_b, rel), "wb") as f:
                f.write(b"x")
        os.symlink(b"bad\x80dir", os.path.join(tree_b, b"link_bad"))
        os.symlink(b"missing\xff", os.path.join(tree_b, b"broken\x80"))

        stmts: list[str] = []
        expected: list[tuple[str, tuple[str, object]]] = []

        old_cwd = os.getcwd()
        os.chdir(tree_b)
        try:
            # 1. surrogatepass mode vs CPython 3.12 glob.glob(str)
            str_cases: list[tuple[str, str, bool, bool, str]] = [
                ("knowledge-priors/*.md", "knowledge-priors/*.md", False, False, ""),
                ("bad_dir/*.md", "bad\udc80dir/*.md", False, False, ""),
                ("bad_dir/bad_ff*.md", "bad\udc80dir/bad\udcff*.md", False, False, ""),
                ("trunc ?? matches", "bad\udc80dir/trunc??.md", False, False, ""),
                ("trunc ? does not match", "bad\udc80dir/trunc?.md", False, False, ""),
                ("wtf8 ??? matches", "bad\udc80dir/wtf8???.md", False, False, ""),
                ("wtf8 ? does not match", "bad\udc80dir/wtf8?.md", False, False, ""),
                ("bracket [dc80-dc85]* exact (no false positive on dc90)", "bad\udc80dir/[\udc80-\udc85]*", False, False, ""),
                ("bracket [dc80-dcff]*", "bad\udc80dir/[\udc80-\udcff]*", False, False, ""),
                ("bracket [d800-dcff]* succeeds without UEE", "bad\udc80dir/[\ud800-\udcff]*", False, False, ""),
                ("bracket [!d800]*.md", "bad\udc80dir/[!\ud800]*.md", False, False, ""),
                ("bracket [u0080-u00ff]* empty", "bad\udc80dir/[\u0080-\u00ff]*", False, False, ""),
                ("bracket [a-dc85]*", "bad\udc80dir/[a-\udc85]*", False, False, ""),
                ("bracket [NUL]*", "[\x00]*", False, False, ""),
                ("bracket [!NUL]*.md", "[!\x00]*.md", False, False, ""),
                ("bracket [NUL-z]*.md", "[\x00-z]*.md", False, False, ""),
                ("udcc3* does not match e-acute.md", "\udcc3*", False, False, ""),
                ("literal udcc3+udca9.md matches e-acute preserving spelling", "\udcc3\udca9.md", False, False, ""),
                ("magic *udcc3+udca9.md empty", "*\udcc3\udca9.md", False, False, ""),
                ("trailing slash udcc3+udca9.md/ empty", "\udcc3\udca9.md/", False, False, ""),
                ("trailing slash bad_dir/", "bad\udc80dir/", False, False, ""),
                ("broken symlink literal broken_dc80", "broken\udc80", False, False, ""),
                ("recursive **/*.md across malformed subdirs and symlink", "**/*.md", True, False, ""),
                ("root_dir=bad_dir *.md", "*.md", False, False, "bad\udc80dir"),
                ("root_dir=bad_dir include_hidden=True", "*.md", False, True, "bad\udc80dir"),
                ("root_dir=bad_dir literal dc80start.md", "\udc80start.md", False, False, "bad\udc80dir"),
                ("root_dir=bad_dir magic *dc80*", "*\udc80*", False, False, "bad\udc80dir"),
                # Lone high/non-PEP-383 surrogates: non-scandir -> empty, scandir -> UEE
                ("lone high surr literal", "\ud800", False, False, ""),
                ("lone high surr dir/literal", "\ud800/a", False, False, ""),
                ("lone high surr */d800", "*/\ud800", False, False, ""),
                ("lone high surr *d800*", "*\ud800*", False, False, ""),
                ("lone high surr *d800/*", "*\ud800/*", False, False, ""),
                ("lone high surr */d800/*", "*/\ud800/*", False, False, ""),
                ("lone high surr **/d800", "**/\ud800", True, False, ""),
                ("lone high surr literal + bad root_dir", "ok.md", False, False, "\ud800"),
                ("absolute / overrides bad root_dir d800", "/", False, False, "\ud800"),
                ("lone high surr scandir d800/*", "\ud800/*", False, False, ""),
                ("lone high surr scandir d800/**", "\ud800/**", True, False, ""),
                ("lone high surr scandir d800/**/", "\ud800/**/", True, False, ""),
                ("lone high surr scandir foo/d800/*", "foo/\ud800/*", False, False, ""),
                ("lone high surr scandir bad_dir/d800/*", "bad\udc80dir/\ud800/*", False, False, ""),
                ("lone high surr scandir coalesced d800+dc80+d801/*", "\ud800\udc80\ud801/*", False, False, ""),
                ("lone high surr scandir root_dir=foo/d800 *", "*", False, False, "foo/\ud800"),
                ("lone high surr scandir root_dir=foo/d800 d1/*", "d1/*", False, False, "foo/\ud800"),
                ("lone high surr scandir root_dir=d800 **", "**", True, False, "\ud800"),
                ("lone high surr scandir root_dir=d800 **/", "**/", True, False, "\ud800"),
                # Embedded NUL exact CPython 3.12 split
                ("nul literal", "a\x00b", False, False, ""),
                ("nul trailing slash", "a\x00b/", False, False, ""),
                ("nul valid_dir/aNULb", "bad\udc80dir/a\x00b", False, False, ""),
                ("nul magic *NUL*", "*\x00*", False, False, ""),
                ("nul */aNULb", "*/a\x00b", False, False, ""),
                ("nul */aNULb/*", "*/a\x00b/*", False, False, ""),
                ("nul **/aNULb", "**/a\x00b", True, False, ""),
                ("nul root_dir + literal ok.md", "ok.md", False, False, "a\x00b"),
                ("nul root_dir + empty pat", "", False, False, "a\x00b"),
                ("nul root_dir + trailing slash", "ok/", False, False, "a\x00b"),
                ("absolute / overrides nul root_dir", "/", False, False, "a\x00b"),
                ("nul literal + valid root_dir", "a\x00b", False, False, "bad\udc80dir"),
                ("nul scandir aNULb/*", "a\x00b/*", False, False, ""),
                ("nul scandir aNULb/**", "a\x00b/**", True, False, ""),
                ("nul scandir aNULb/**/", "a\x00b/**/", True, False, ""),
                ("nul scandir aNULb/*/c", "a\x00b/*/c", False, False, ""),
                ("nul scandir aNULb/c/*", "a\x00b/c/*", False, False, ""),
                ("nul scandir root_dir + *.md", "*.md", False, False, "a\x00b"),
                ("nul scandir root_dir + **", "**", True, False, "a\x00b"),
                ("nul scandir root_dir + **/", "**/", True, False, "a\x00b"),
            ]
            for label, pat, rec, hid, rd in str_cases:
                want = cpython_glob_str(pat, rec, hid, rd)
                stmts.append(
                    f'!(println! (RESULT (show-glob (fs:glob (raw "{b64(surrpass(pat))}") '
                    f'{metta_bool(rec)} {metta_bool(hid)} (raw "{b64(surrpass(rd))}") surrogatepass))))\n'
                )
                expected.append((f"surrogatepass: {label}", want))

            # 2. bytes mode vs CPython 3.12 glob.glob(bytes) (both GV_STRING and U8 tensor)
            bytes_cases: list[tuple[str, bytes, bool, bool, bytes, bool]] = [
                ("xc3* matches e-acute.md (byte-wise!)", b"\xc3*", False, False, b"", False),
                ("xc3* via U8 tensor", b"\xc3*", False, False, b"", True),
                ("bad_x80_dir/*.md", b"bad\x80dir/*.md", False, False, b"", False),
                ("bad_x80_dir/[x80-x85]*", b"bad\x80dir/[\x80-\x85]*", False, False, b"", False),
                ("[!NUL]*.md", b"[!\x00]*.md", False, False, b"", False),
                ("trunc?.md empty", b"bad\x80dir/trunc?.md", False, False, b"", False),
                ("trunc??.md matches", b"bad\x80dir/trunc??.md", False, False, b"", False),
                ("recursive **/*.md", b"**/*.md", True, False, b"", False),
                ("root_dir=bad_x80_dir via U8", b"*.md", False, False, b"bad\x80dir", True),
                ("nul literal empty", b"a\x00b", False, False, b"", False),
                ("nul magic *NUL* empty", b"*\x00*", False, False, b"", True),
                ("nul root_dir + literal empty", b"ok.md", False, False, b"a\x00b", False),
                ("nul scandir aNULb/* -> ValueError", b"a\x00b/*", False, False, b"", False),
                ("nul scandir root_dir + *.md -> ValueError", b"*.md", False, False, b"a\x00b", True),
            ]
            for label, pat, rec, hid, rd, as_u8 in bytes_cases:
                want = cpython_glob_bytes(pat, rec, hid, rd)
                p_arg = f'(binary:base64-decode "{b64(pat)}")' if as_u8 else f'(raw "{b64(pat)}")'
                r_arg = f'(binary:base64-decode "{b64(rd)}")' if as_u8 else f'(raw "{b64(rd)}")'
                stmts.append(
                    f"!(println! (RESULT (show-glob (fs:glob {p_arg} {metta_bool(rec)} {metta_bool(hid)} {r_arg} bytes))))\n"
                )
                expected.append((f"bytes: {label}", want))

            # 3. Explicit raw mode & default raw preservation
            raw_expected_bad = cpython_glob_bytes(b"bad\x80dir/*.md", False, False, b"")
            stmts.append(f'!(println! (RESULT (show-glob (fs:glob (raw "{b64(b"bad\x80dir/*.md")}") False False "" raw))))\n')
            expected.append(("raw explicit: bad_x80_dir/*.md", raw_expected_bad))
            stmts.append(f'!(println! (RESULT (show-glob (fs:glob (raw "{b64(b"\xc3*")}") False False "" raw))))\n')
            expected.append(("raw explicit: xc3* does not match e-acute.md", ("ok", [])))
            stmts.append(f'!(println! (RESULT (show-glob (fs:glob (raw "{b64(b"a\x00b")}") False False "" raw))))\n')
            expected.append(("raw explicit: NUL refused up front", ("fail", ("fs:invalid-argument", "glob", 0, 0))))

            # 4. Negative controls: malformed UTF-8 in surrogatepass mode, wrong types, unknown mode
            stmts.append(f'!(println! (RESULT (show-glob (fs:glob (raw "{b64(b"bad\x80dir/*.md")}") False False "" surrogatepass))))\n')
            expected.append(("surrogatepass rejects raw malformed pattern", ("fail", ("fs:invalid-utf8", "glob", 3, 3))))
            stmts.append(f'!(println! (RESULT (show-glob (fs:glob "*.md" False False (raw "{b64(b"bad\x80dir")}") surrogatepass))))\n')
            expected.append(("surrogatepass rejects raw malformed root_dir", ("fail", ("fs:invalid-utf8", "glob", 3, 3))))
            stmts.append(f'!(println! (RESULT (show-glob (fs:glob (binary:base64-decode "{b64(b"*.md")}") False False "" surrogatepass))))\n')
            expected.append(("surrogatepass rejects U8 tensor pattern", ("fail", ("fs:invalid-argument", "glob", 0, 0))))
            stmts.append('!(println! (RESULT (show-glob (fs:glob "*.md" False False "" utf8))))\n')
            expected.append(("unknown mode symbol refused", ("fail", ("fs:invalid-argument", "glob", 0, 0))))
        finally:
            os.chdir(old_cwd)

        failures = []
        total = 0
        for dialect in dialects:
            got_list = run_dialect(args.binary, dialect, stmts, tree, root)
            if len(got_list) != len(expected):
                raise SystemExit(f"{dialect}: expected {len(expected)} results, got {len(got_list)}")
            for (label, want), got in zip(expected, got_list):
                total += 1
                if got != want:
                    failures.append((dialect, label, got, want))
            # Check sorted() codepoint order on knowledge-priors/*.md (index 0)
            total += 1
            kp_got = got_list[0]
            if kp_got[0] == "ok":
                kp_sorted = [b.decode("utf-8", "surrogatepass") for b in sorted(kp_got[1])]
                kp_want = sorted(
                    [
                        "knowledge-priors/alpha.md",
                        "knowledge-priors/a\udc80.md",
                        "knowledge-priors/é.md",
                        "knowledge-priors/\udc80.md",
                        "knowledge-priors/😀.md",
                    ]
                )
                if kp_sorted != kp_want:
                    failures.append((dialect, "knowledge-priors sorted() codepoint order", kp_sorted, kp_want))
            else:
                failures.append((dialect, "knowledge-priors sorted() codepoint order", kp_got, "ok"))

        # 5. fs:stream-info differential checks vs CPython os.fstat().st_blksize & os.isatty()
        reg_file = root / "stream_info_target.txt"
        reg_file.write_bytes(b"seed\n")
        reg_blk = os.stat(reg_file).st_blksize
        null_blk = os.stat("/dev/null").st_blksize
        pty_master = -1
        pty_slave = -1
        pty_path = None
        pty_blk = None
        try:
            pty_master, pty_slave = pty.openpty()
            pty_path = os.ttyname(pty_slave)
            pty_blk = os.fstat(pty_slave).st_blksize
            assert os.isatty(pty_slave) is True
        except OSError:
            pty_path = None

        try:
            for dialect in dialects:
                is_prime = dialect == "prime"
                reg_lit = json.dumps(str(reg_file))
                dir_lit = json.dumps(str(tree))
                s_stmts: list[str] = []
                s_expected: list[tuple[str, tuple[str, object]]] = []

                # Append writer: info before write, write, info after write, close, info on closed handle
                if not is_prime:
                    s_stmts.append(
                        f'!(let $w (fs:open-write {reg_lit} ("append" "create") 438) '
                        f'(let $_a (println! (RESULT (show-sinfo (fs:stream-info $w)))) '
                        f'(let $_b (fs:write-all $w "x") '
                        f'(let $_c (println! (RESULT (show-sinfo (fs:stream-info $w)))) '
                        f'(let $_d (fs:close $w) '
                        f'(println! (RESULT (show-sinfo (fs:stream-info $w)))))))))\n'
                    )
                    s_stmts.append(
                        f'!(let $r (fs:open-read {reg_lit} file) '
                        f'(let $_a (println! (RESULT (show-sinfo (fs:stream-info $r)))) '
                        f'(let $_b (fs:close $r) '
                        f'(println! (RESULT (show-sinfo (fs:stream-info $r)))))))\n'
                    )
                    s_stmts.append(
                        '!(let $n (fs:open-write "/dev/null" () 438) '
                        '(let $_a (println! (RESULT (show-sinfo (fs:stream-info $n)))) '
                        '(fs:close $n)))\n'
                    )
                    s_stmts.append(
                        f'!(let $d (fs:open-directory {dir_lit}) '
                        '(let $_a (println! (RESULT (show-sinfo (fs:stream-info $d)))) '
                        '(fs:close $d)))\n'
                    )
                else:
                    s_stmts.append(
                        f'!(let $w (fs:open-write {reg_lit} ("append" "create") 438) '
                        f'(let $_a (println! (RESULT (show-sinfo (fs:stream-info $w)))) '
                        f'(let $_b (fs:write-all $w "x") '
                        f'(let $_c (println! (RESULT (show-sinfo (fs:stream-info $w)))) '
                        f'(let $_d (fs:close $w) '
                        f'(println! (RESULT (show-sinfo (fs:stream-info $w))))){{$_d}}){{$_c}}){{$_b}}){{$_a}}){{$w}}\n'
                    )
                    s_stmts.append(
                        f'!(let $r (fs:open-read {reg_lit} file) '
                        f'(let $_a (println! (RESULT (show-sinfo (fs:stream-info $r)))) '
                        f'(let $_b (fs:close $r) '
                        f'(println! (RESULT (show-sinfo (fs:stream-info $r))))){{$_b}}){{$_a}}){{$r}}\n'
                    )
                    s_stmts.append(
                        '!(let $n (fs:open-write "/dev/null" () 438) '
                        '(let $_a (println! (RESULT (show-sinfo (fs:stream-info $n)))) '
                        '(fs:close $n)){$_a}){$n}\n'
                    )
                    s_stmts.append(
                        f'!(let $d (fs:open-directory {dir_lit}) '
                        '(let $_a (println! (RESULT (show-sinfo (fs:stream-info $d)))) '
                        '(fs:close $d)){$_a}){$d}\n'
                    )
                s_expected.extend([
                    ("stream-info writer regfile before write", ("sinfo-ok", (reg_blk, False))),
                    ("stream-info writer regfile after write", ("sinfo-ok", (reg_blk, False))),
                    ("stream-info closed writer -> invalid-handle", ("sinfo-fail", ("fs:invalid-handle", "stream-info", 0, 0))),
                    ("stream-info reader regfile", ("sinfo-ok", (reg_blk, False))),
                    ("stream-info closed reader -> invalid-handle", ("sinfo-fail", ("fs:invalid-handle", "stream-info", 0, 0))),
                    ("stream-info /dev/null writer", ("sinfo-ok", (null_blk, False))),
                    ("stream-info directory handle refused", ("sinfo-fail", ("fs:invalid-handle", "stream-info", 0, 0))),
                ])

                if pty_path is not None and pty_blk is not None:
                    pty_lit = json.dumps(pty_path)
                    if not is_prime:
                        s_stmts.append(
                            f'!(let $tw (fs:open-write {pty_lit} () 438) '
                            '(let $_a (println! (RESULT (show-sinfo (fs:stream-info $tw)))) '
                            '(fs:close $tw)))\n'
                        )
                        s_stmts.append(
                            f'!(let $tr (fs:open-read {pty_lit} file) '
                            '(let $_a (println! (RESULT (show-sinfo (fs:stream-info $tr)))) '
                            '(fs:close $tr)))\n'
                        )
                    else:
                        s_stmts.append(
                            f'!(let $tw (fs:open-write {pty_lit} () 438) '
                            '(let $_a (println! (RESULT (show-sinfo (fs:stream-info $tw)))) '
                            '(fs:close $tw)){$_a}){$tw}\n'
                        )
                        s_stmts.append(
                            f'!(let $tr (fs:open-read {pty_lit} file) '
                            '(let $_a (println! (RESULT (show-sinfo (fs:stream-info $tr)))) '
                            '(fs:close $tr)){$_a}){$tr}\n'
                        )
                    s_expected.extend([
                        ("stream-info PTY slave writer -> isatty True", ("sinfo-ok", (pty_blk, True))),
                        ("stream-info PTY slave reader -> isatty True", ("sinfo-ok", (pty_blk, True))),
                    ])

                # Non-handles refused cleanly
                s_stmts.append('!(println! (RESULT (show-sinfo (fs:stream-info "not-a-handle"))))\n')
                s_stmts.append("!(println! (RESULT (show-sinfo (fs:stream-info 42))))\n")
                s_expected.extend([
                    ("stream-info string refused", ("sinfo-fail", ("fs:invalid-handle", "stream-info", 0, 0))),
                    ("stream-info int refused", ("sinfo-fail", ("fs:invalid-handle", "stream-info", 0, 0))),
                ])

                s_got = run_dialect(args.binary, dialect, s_stmts, tree, root)
                if len(s_got) != len(s_expected):
                    raise SystemExit(f"{dialect}/stream-info: expected {len(s_expected)} results, got {len(s_got)}")
                for (label, want), got in zip(s_expected, s_got):
                    total += 1
                    if got != want:
                        failures.append((dialect, label, got, want))
            # Verify non-mutation: exactly one 'x' appended per dialect!
            total += 1
            want_bytes = b"seed\n" + (b"x" * len(dialects))
            got_bytes = reg_file.read_bytes()
            if got_bytes != want_bytes:
                failures.append(("all", "stream-info non-mutating append bytes", got_bytes, want_bytes))
        finally:
            if pty_slave >= 0:
                os.close(pty_slave)
            if pty_master >= 0:
                os.close(pty_master)

    for dialect, label, got, want in failures[:40]:
        print(f"FAIL [{dialect}] {label}:\n  got  {got!r}\n  want {want!r}")
    print(f"fs glob modes + stream-info vs CPython: {total} checks ({','.join(dialects)}), {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
