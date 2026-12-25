#!/usr/bin/env python3
"""Differential verification of descriptor-relative (*at), descriptor stat/truncate/
fchown, read-write handles, and descriptor xattr/ACL operations against CPython 3.12
across PeTTa, HE, and Prime."""

from __future__ import annotations

import argparse
import base64
import errno
import json
import os
import re
import stat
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
(= (id-stat $res)
   (case $res
     (((fs:stat-observed $k $m $sz $id $nl $u $g)
       (fs:stat-observed $k $m $sz $id $nl $u $g))
      ($o $o))))
(= (id-xattr $res)
   (case $res
     (((fs:xattr-value $v) (fs:xattr-value $v))
      ($o $o))))
(= (show-stat $res)
   (case (id-stat $res)
     (((fs:stat-observed $k $m $sz (fs:identity $dev $ino) $nl $u $g)
       (STAT-OK $k $m $sz $dev $ino $nl $u $g))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))))
(= (show-unit $res)
   (case $res
     ((() UNIT-OK)
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (SYM $o)))))
(= (show-xattr $res)
   (case (id-xattr $res)
     (((fs:xattr-value $v) (XATTR-OK (binary:base64-encode (binary:raw-bytes $v))))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))))
(= (show-handle-err $res)
   (case $res
     (((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o HANDLE-OK))))
(= (show-chunk $res)
   (case $res
     (((fs:chunk $bytes $off) (CHUNK-OK (binary:base64-encode (binary:raw-bytes $bytes)) $off))
      ((fs:end $off) (CHUNK-END $off))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))))
(= (show-sinfo $res)
   (case $res
     (((fs:stream-observed $blk $tty) (SINFO-OK $blk $tty))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))))
"""

HELPERS_PRIME = """
(= (raw $b64) (binary:from-raw-bytes (binary:base64-decode $b64)))
(= (id-stat $res)
   (case $res
     (((fs:stat-observed $k $m $sz $id $nl $u $g)
       (fs:stat-observed $k $m $sz $id $nl $u $g))
      ($o $o))){$k $m $sz $id $nl $u $g $o})
(= (id-xattr $res)
   (case $res
     (((fs:xattr-value $v) (fs:xattr-value $v))
      ($o $o))){$v $o})
(= (show-stat $res)
   (case (id-stat $res)
     (((fs:stat-observed $k $m $sz (fs:identity $dev $ino) $nl $u $g)
       (STAT-OK $k $m $sz $dev $ino $nl $u $g))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))){$k $m $sz $dev $ino $nl $u $g $kind $op $path $code $obs $pos $msg $o})
(= (show-unit $res)
   (case $res
     ((() UNIT-OK)
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (SYM $o)))){$kind $op $path $code $obs $pos $msg $o})
(= (show-xattr $res)
   (case (id-xattr $res)
     (((fs:xattr-value $v) (XATTR-OK (binary:base64-encode (binary:raw-bytes $v))))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))){$v $kind $op $path $code $obs $pos $msg $o})
(= (show-handle-err $res)
   (case $res
     (((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o HANDLE-OK))){$kind $op $path $code $obs $pos $msg $o})
(= (show-chunk $res)
   (case $res
     (((fs:chunk $bytes $off) (CHUNK-OK (binary:base64-encode (binary:raw-bytes $bytes)) $off))
      ((fs:end $off) (CHUNK-END $off))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))){$bytes $off $kind $op $path $code $obs $pos $msg $o})
(= (show-sinfo $res)
   (case $res
     (((fs:stream-observed $blk $tty) (SINFO-OK $blk $tty))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))){$blk $tty $kind $op $path $code $obs $pos $msg $o})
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
    if body == "HANDLE-OK":
        return ("handle-ok", None)
    m = re.match(r"^\(SYM (\S+)\)$", body)
    if m:
        return ("sym", norm_sym(m.group(1)))
    m = re.match(r"^\(FAIL (\S+) (\S+) (-?\d+)\)$", body)
    if m:
        return ("fail", (norm_sym(m.group(1)), m.group(2), int(m.group(3))))
    m = re.match(r'^\(STAT-OK (\S+) (-?\d+) (-?\d+) "([^"]*)" "([^"]*)" (-?\d+) (-?\d+) (-?\d+)\)$', body)
    if m:
        return (
            "stat-ok",
            (
                m.group(1),
                int(m.group(2)),
                int(m.group(3)),
                m.group(4),
                m.group(5),
                int(m.group(6)),
                int(m.group(7)),
                int(m.group(8)),
            ),
        )
    m = re.match(r'^\(XATTR-OK "([^"]*)"\)$', body)
    if m:
        return ("xattr-ok", base64.b64decode(m.group(1)))
    m = re.match(r'^\(CHUNK-OK "([^"]*)" (-?\d+)\)$', body)
    if m:
        return ("chunk-ok", (base64.b64decode(m.group(1)), int(m.group(2))))
    m = re.match(r"^\(CHUNK-END (-?\d+)\)$", body)
    if m:
        return ("chunk-end", int(m.group(1)))
    m = re.match(r"^\(SINFO-OK (-?\d+) (True|False|true|false)\)$", body)
    if m:
        return ("sinfo-ok", (int(m.group(1)), m.group(2).lower() == "true"))
    m = re.match(r"^\(BOOL (True|False|true|false)\)$", body)
    if m:
        return ("bool", m.group(1).lower() == "true")
    return ("raw", body)


def mode_kind_py(mode: int) -> str:
    if stat.S_ISREG(mode):
        return "regular"
    if stat.S_ISDIR(mode):
        return "directory"
    if stat.S_ISLNK(mode):
        return "symlink"
    if stat.S_ISFIFO(mode):
        return "fifo"
    if stat.S_ISSOCK(mode):
        return "socket"
    if stat.S_ISCHR(mode):
        return "character-device"
    if stat.S_ISBLK(mode):
        return "block-device"
    return "unknown"


def stat_tuple(st: os.stat_result) -> tuple[str, object]:
    return (
        "stat-ok",
        (
            mode_kind_py(st.st_mode),
            int(st.st_mode),
            int(st.st_size),
            str(st.st_dev),
            str(st.st_ino),
            int(st.st_nlink),
            int(st.st_uid),
            int(st.st_gid),
        ),
    )


def run_prog(binary: Path, dialect: str, code: str, cwd: Path, work: Path, tag: str) -> list[tuple[str, object]]:
    prog = work / f"fs_fd_at_{dialect}_{tag}.metta"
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
        raise SystemExit(f"{dialect}/{tag}: exit {proc.returncode}\nSTDOUT:\n{stdout[-2000:]}\nSTDERR:\n{stderr[-2000:]}")
    out = []
    for line in stdout.splitlines():
        if line.startswith("(RESULT ") and line.endswith(")"):
            out.append(parse_line(line))
    return out


def probe_host_xattr_errnos(root: Path) -> tuple[int | None, int | None, bool]:
    p = root / "_xattr_probe"
    p.write_bytes(b"p")
    fd = os.open(p, os.O_RDWR)
    posix_acl_err = None
    nfs4_acl_err = None
    user_xattr_ok = False
    try:
        try:
            os.getxattr(fd, "system.posix_acl_access")
        except OSError as exc:
            posix_acl_err = exc.errno
        try:
            os.getxattr(fd, "system.nfs4_acl")
        except OSError as exc:
            nfs4_acl_err = exc.errno
        try:
            os.setxattr(fd, "user.cetta_probe", b"ok")
            user_xattr_ok = os.getxattr(fd, "user.cetta_probe") == b"ok"
            os.removexattr(fd, "user.cetta_probe")
        except OSError:
            user_xattr_ok = False
    finally:
        os.close(fd)
        p.unlink()
    return posix_acl_err, nfs4_acl_err, user_xattr_ok


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--dialect", action="append", choices=sorted(IMPORTS))
    args = parser.parse_args()
    dialects = args.dialect or languages(args.binary.resolve())

    failures = []
    total = 0

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        posix_acl_err, nfs4_acl_err, user_xattr_ok = probe_host_xattr_errnos(root)
        uid = os.getuid()
        gid = os.getgid()

        for dialect in dialects:
            d = root / f"case_{dialect}"
            d.mkdir()
            (d / "realdir").mkdir()
            (d / "otherdir").mkdir()
            (d / "reg.txt").write_bytes(b"hello world")
            os.link(d / "reg.txt", d / "reg_hardlink.txt")
            os.symlink("realdir", d / "sym_dir")
            os.symlink("reg.txt", d / "sym_file")
            os.mkfifo(d / "pipe_fifo")

            # Oracle errnos for O_NOFOLLOW|O_DIRECTORY on sym_dir & reg.txt
            try:
                fd_tmp = os.open(d / "sym_dir", os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
                os.close(fd_tmp)
                sym_dir_nofollow_errno = 0
            except OSError as exc:
                sym_dir_nofollow_errno = exc.errno
            try:
                fd_tmp = os.open(d / "reg.txt", os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
                os.close(fd_tmp)
                reg_as_dir_errno = 0
            except OSError as exc:
                reg_as_dir_errno = exc.errno
            try:
                fd_tmp = os.open(d / "sym_file", os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
                os.close(fd_tmp)
                sym_file_nofollow_errno = 0
            except OSError as exc:
                sym_file_nofollow_errno = exc.errno

            st_reg = os.stat(d / "reg.txt")
            st_sym_nofollow = os.lstat(d / "sym_file")
            st_sym_follow = os.stat(d / "sym_file")
            st_realdir = os.stat(d / "realdir")

            blocks: list[str] = []
            expected: list[tuple[str, object]] = []

            # 1. Directory open-at & make-directory-at (including no-follow, malformed bytes, NUL, closed)
            blocks.append(
                let_chain(
                    dialect,
                    [
                        ("$_0", '(println! (RESULT (show-handle-err (fs:open-directory-at cwd "sym_dir" ("no-follow")))))'),
                        ("$_1", '(println! (RESULT (show-handle-err (fs:open-directory-at cwd "reg.txt" ("no-follow")))))'),
                        ("$sf", '(fs:open-directory-at cwd "sym_dir" ())'),
                        ("$_2", "(println! (RESULT (show-handle-err $sf)))"),
                        ("$_3", "(fs:close $sf)"),
                        ("$d0", '(fs:open-directory-at cwd "realdir" ("no-follow"))'),
                        ("$_4", "(println! (RESULT (show-stat (fs:fd-stat $d0))))"),
                        ("$_5", '(println! (RESULT (show-unit (fs:make-directory-at $d0 "sub" 493))))'),
                        ("$_6", '(println! (RESULT (show-unit (fs:make-directory-at $d0 "sub" 493))))'),
                        ("$_7", f'(println! (RESULT (show-unit (fs:make-directory-at $d0 (raw "{b64(b"bad\x80sub")}") 493))))'),
                        ("$_8", f'(println! (RESULT (show-unit (fs:make-directory-at $d0 (raw "{b64(b"a\x00b")}") 493))))'),
                        ("$d1", '(fs:open-directory-at $d0 "sub" ("no-follow"))'),
                        ("$_9", "(println! (RESULT (show-handle-err $d1)))"),
                        ("$_10", '(println! (RESULT (show-unit (fs:make-directory-at $d1 "leaf" 448))))'),
                        ("$_11", "(fs:close $d1)"),
                        ("$_12", '(println! (RESULT (show-unit (fs:make-directory-at $d1 "after_close" 493))))'),
                        ("$_13", "(fs:close $d0)"),
                    ],
                    "()",
                )
            )
            expected.extend([
                ("open-directory-at sym_dir no-follow -> ELOOP", ("fail-errno", "open-directory-at", sym_dir_nofollow_errno)),
                ("open-directory-at reg.txt -> ENOTDIR", ("fail-errno", "open-directory-at", reg_as_dir_errno)),
                ("open-directory-at sym_dir follow -> ok", ("handle-ok", None)),
                ("fd-stat on directory-reader", stat_tuple(st_realdir)),
                ("make-directory-at sub -> ok", ("unit-ok", None)),
                ("make-directory-at sub again -> EEXIST", ("fail-errno", "make-directory-at", errno.EEXIST)),
                ("make-directory-at raw malformed bytes -> ok", ("unit-ok", None)),
                ("make-directory-at NUL -> invalid-argument", ("fail-kind", "fs:invalid-argument", "make-directory-at")),
                ("open-directory-at nested sub -> ok", ("handle-ok", None)),
                ("make-directory-at leaf -> ok", ("unit-ok", None)),
                ("make-directory-at closed dir -> invalid-handle", ("fail-kind", "fs:invalid-handle", "make-directory-at")),
            ])

            # 2. stat-at (follow vs no-follow), open-at (read / no-follow / FIFO non-block / read-write)
            blocks.append(
                let_chain(
                    dialect,
                    [
                        ("$base", '(fs:open-directory-at cwd "." ("no-follow"))'),
                        ("$_0", '(println! (RESULT (show-stat (fs:stat-at $base "reg.txt" no-follow))))'),
                        ("$_1", '(println! (RESULT (show-stat (fs:stat-at $base "sym_file" no-follow))))'),
                        ("$_2", '(println! (RESULT (show-stat (fs:stat-at $base "sym_file" follow))))'),
                        ("$_3", '(println! (RESULT (show-handle-err (fs:open-at $base "sym_file" read ("no-follow" "non-block") 0))))'),
                        ("$fifo", '(fs:open-at $base "pipe_fifo" read ("no-follow" "non-block") 0)'),
                        ("$_4", "(println! (RESULT (show-stat (fs:fd-stat $fifo))))"),
                        ("$_5", '(println! (RESULT (show-unit (fs:write-all $fifo "nope"))))'),
                        ("$_6", "(println! (RESULT (show-unit (fs:truncate $fifo 0))))"),
                        ("$_7", "(fs:close $fifo)"),
                        # open-at read on directory succeeds (like POSIX openat) and fd-stat sees directory
                        ("$dirfd_ro", '(fs:open-at $base "realdir" read ("no-follow" "non-block") 0)'),
                        ("$_8a", "(println! (RESULT (show-stat (fs:fd-stat $dirfd_ro))))"),
                        ("$_8b", "(fs:close $dirfd_ro)"),
                        ("$_8c", "(println! (RESULT (show-stat (fs:fd-stat $dirfd_ro))))"),
                        # invalid-arg / ENOENT boundary checks
                        ("$_8d", '(println! (RESULT (show-stat (fs:stat-at $base "missing_file" no-follow))))'),
                        ("$_8e", '(println! (RESULT (show-stat (fs:stat-at $base "reg.txt" bogus-policy))))'),
                        ("$_8f", '(println! (RESULT (show-handle-err (fs:open-at $base "reg.txt" bogus-mode () 0))))'),
                        ("$_8g", '(println! (RESULT (show-handle-err (fs:open-at $base "reg.txt" read ("bogus-flag") 0))))'),
                        ("$_8h", '(println! (RESULT (show-handle-err (fs:open-directory-at $base "realdir" ("create")))))'),
                        ("$_8i", '(println! (RESULT (show-unit (fs:make-directory-at $base "badmode" 4096))))'),
                        ("$_8j", "(println! (RESULT (show-unit (fs:sync $base))))"),
                        ("$_8k", "(println! (RESULT (show-unit (fs:truncate $base 0))))"),
                        ("$_8l", "(println! (RESULT (show-unit (fs:set-owner $base -1 -1))))"),
                        ("$_8m", '(println! (RESULT (show-unit (fs:rename-at $base "missing_src" $base "missing_dst"))))'),
                        ("$_8", "(fs:close $base)"),
                    ],
                    "()",
                )
            )
            expected.extend([
                ("stat-at reg.txt no-follow (nlink=2)", stat_tuple(st_reg)),
                ("stat-at sym_file no-follow (symlink)", stat_tuple(st_sym_nofollow)),
                ("stat-at sym_file follow (regular)", stat_tuple(st_sym_follow)),
                ("open-at sym_file no-follow -> ELOOP", ("fail-errno", "open-at", sym_file_nofollow_errno)),
                ("open-at FIFO non-block -> fd-stat kind=fifo", ("stat-kind", "fifo")),
                ("write-all on file-reader refused", ("fail-kind", "fs:invalid-handle", "write-all")),
                ("truncate on file-reader refused", ("fail-kind", "fs:invalid-handle", "truncate")),
                ("open-at read on directory -> fd-stat kind=directory", ("stat-kind", "directory")),
                ("fd-stat on closed handle -> invalid-handle", ("fail-kind", "fs:invalid-handle", "fd-stat")),
                ("stat-at missing -> ENOENT", ("fail-errno", "stat-at", errno.ENOENT)),
                ("stat-at bogus policy -> invalid-argument", ("fail-kind", "fs:invalid-argument", "stat-at")),
                ("open-at bogus access -> invalid-argument", ("fail-kind", "fs:invalid-argument", "open-at")),
                ("open-at bogus flag -> invalid-argument", ("fail-kind", "fs:invalid-argument", "open-at")),
                ("open-directory-at bogus flag -> invalid-argument", ("fail-kind", "fs:invalid-argument", "open-directory-at")),
                ("make-directory-at mode 010000 -> invalid-argument", ("fail-kind", "fs:invalid-argument", "make-directory-at")),
                ("sync on open-directory-at -> synced", ("sym", "fs:synced")),
                ("truncate on directory-reader -> invalid-handle", ("fail-kind", "fs:invalid-handle", "truncate")),
                ("set-owner (-1, -1) on directory-reader -> owner-set", ("sym", "fs:owner-set")),
                ("rename-at missing -> ENOENT", ("fail-errno", "rename-at", errno.ENOENT)),
            ])

            # 3. file-read-write full lifecycle: create+excl, write, sync, seek, read, pread, flock, fchmod, stream-info, ftruncate, fchown, atomic rename-at, remove-at, anonymous temp file
            blocks.append(
                let_chain(
                    dialect,
                    [
                        ("$p", '(fs:open-directory-at cwd "realdir" ("no-follow"))'),
                        ("$o", '(fs:open-directory-at cwd "otherdir" ("no-follow"))'),
                        ("$rw", '(fs:open-at $p "stage.tmp" read-write ("create" "exclusive") 384)'),
                        ("$_dup", '(println! (RESULT (show-handle-err (fs:open-at $p "stage.tmp" read-write ("create" "exclusive") 384))))'),
                        ("$_w", '(fs:write-all $rw "abcdefghij")'),
                        ("$_sy", "(fs:sync $rw)"),
                        ("$_sk0", "(fs:seek $rw 0 set)"),
                        ("$_r1", "(println! (RESULT (show-chunk (fs:read-chunk $rw 4))))"),
                        ("$_r2", "(println! (RESULT (show-chunk (fs:read-chunk $rw 3 5))))"),
                        ("$_lk", "(println! (RESULT (show-unit (fs:lock $rw exclusive))))"),
                        ("$_ul", "(println! (RESULT (show-unit (fs:unlock $rw))))"),
                        ("$_cm", "(println! (RESULT (show-unit (fs:set-mode $rw 416))))"),
                        ("$_si", "(println! (RESULT (show-sinfo (fs:stream-info $rw))))"),
                        ("$_tr", "(println! (RESULT (show-unit (fs:truncate $rw 6))))"),
                        ("$_trn", "(println! (RESULT (show-unit (fs:truncate $rw -1))))"),
                        ("$_trb", "(println! (RESULT (show-unit (fs:truncate $rw 999999999999999999999999999999))))"),
                        ("$_st", "(println! (RESULT (show-stat (fs:fd-stat $rw))))"),
                        ("$_ow1", "(println! (RESULT (show-unit (fs:set-owner $rw -1 -1))))"),
                        ("$_ow2", f"(println! (RESULT (show-unit (fs:set-owner $rw {uid} {gid}))))"),
                        ("$_ow3", "(println! (RESULT (show-unit (fs:set-owner $rw -2 -1))))"),
                        ("$_ow4", "(println! (RESULT (show-unit (fs:set-owner $rw 4294967295 -1))))"),
                        ("$_ow5", "(println! (RESULT (show-unit (fs:set-owner $rw 4294967296 -1))))"),
                        ("$_ow6", "(println! (RESULT (show-unit (fs:set-owner $rw 18446744073709551616 -1))))"),
                        # write-only open-at: read-chunk refused, append + truncate work
                        ("$wo", '(fs:open-at $p "wo.bin" write ("create" "truncate") 384)'),
                        ("$_wor", "(println! (RESULT (show-chunk (fs:read-chunk $wo 4))))"),
                        ("$_wow", f'(fs:write-all $wo (raw "{b64(b"hi\x00!")}"))'),
                        ("$_wot", "(println! (RESULT (show-unit (fs:truncate $wo 3))))"),
                        ("$_wocl", "(fs:close $wo)"),
                        ("$wa", '(fs:open-at $p "wo.bin" read-write ("append") 0)'),
                        ("$_waw", '(fs:write-all $wa "Z")'),
                        ("$_wask", "(fs:seek $wa 0 set)"),
                        ("$_ward", "(println! (RESULT (show-chunk (fs:read-chunk $wa 16))))"),
                        ("$_wacl", "(fs:close $wa)"),
                        # Anonymous unlinked read-write temp file (tempfile.TemporaryFile pattern)
                        ("$tmp", '(fs:open-at $p ".anon.tmp" read-write ("create" "exclusive") 384)'),
                        ("$_rm_tmp", '(println! (RESULT (show-unit (fs:remove-at $p ".anon.tmp"))))'),
                        ("$_rm_dup", '(println! (RESULT (show-unit (fs:remove-at $p ".anon.tmp"))))'),
                        ("$_rm_dir", '(println! (RESULT (show-unit (fs:remove-at $p "sub"))))'),
                        ("$_tw", '(fs:write-all $tmp "anon-ok")'),
                        ("$_tsk", "(fs:seek $tmp 0 set)"),
                        ("$_trd", "(println! (RESULT (show-chunk (fs:read-chunk $tmp 16))))"),
                        ("$_tcl", "(fs:close $tmp)"),
                        # Atomic rename-at within same dir and across two dir handles
                        ("$_rn1", '(println! (RESULT (show-unit (fs:rename-at $p "stage.tmp" $p "final.txt"))))'),
                        ("$_rn2", '(println! (RESULT (show-unit (fs:rename-at $p "final.txt" $o "moved.txt"))))'),
                        ("$_clrw", "(fs:close $rw)"),
                        ("$_clo", "(fs:close $o)"),
                        ("$_clp", "(fs:close $p)"),
                    ],
                    "()",
                )
            )
            expected.extend([
                ("open-at exclusive existing -> EEXIST", ("fail-errno", "open-at", errno.EEXIST)),
                ("read-chunk sequential on read-write", ("chunk-ok", (b"abcd", 0))),
                ("read-chunk pread on read-write", ("chunk-ok", (b"fgh", 5))),
                ("lock exclusive on read-write", ("sym", "fs:locked")),
                ("unlock on read-write", ("sym", "fs:unlocked")),
                ("set-mode 0640 on read-write", ("sym", "fs:mode-set")),
                ("stream-info on read-write", ("sinfo-ok", (int(st_reg.st_blksize), False))),
                ("truncate 6 on read-write", ("sym", "fs:truncated")),
                ("truncate -1 refused", ("fail-kind", "fs:invalid-argument", "truncate")),
                ("truncate bigint -> EOVERFLOW", ("fail-errno", "truncate", errno.EOVERFLOW)),
                ("fd-stat after truncate(6) + chmod(0640)", ("stat-mode-size", 0o640, 6)),
                ("set-owner (-1, -1) -> owner-set", ("sym", "fs:owner-set")),
                ("set-owner (uid, gid) -> owner-set", ("sym", "fs:owner-set")),
                ("set-owner (-2, -1) -> EOVERFLOW", ("fail-errno", "set-owner", errno.EOVERFLOW)),
                ("set-owner (UINT32_MAX, -1) -> owner-set", ("sym", "fs:owner-set")),
                ("set-owner (UINT32_MAX+1, -1) -> EOVERFLOW", ("fail-errno", "set-owner", errno.EOVERFLOW)),
                ("set-owner (2^64, -1) -> EOVERFLOW", ("fail-errno", "set-owner", errno.EOVERFLOW)),
                ("read-chunk on write-only open-at refused", ("fail-kind", "fs:invalid-handle", "read-chunk")),
                ("truncate on write-only open-at -> truncated", ("sym", "fs:truncated")),
                ("append+binary+NUL roundtrip on read-write", ("chunk-ok", (b"hi\x00Z", 0))),
                ("remove-at .anon.tmp -> ok", ("unit-ok", None)),
                ("remove-at missing -> ENOENT", ("fail-errno", "remove-at", errno.ENOENT)),
                ("remove-at directory -> EISDIR", ("fail-errno", "remove-at", errno.EISDIR)),
                ("read-chunk on unlinked open temp file", ("chunk-ok", (b"anon-ok", 0))),
                ("rename-at same dir -> ok", ("unit-ok", None)),
                ("rename-at cross dir -> ok", ("unit-ok", None)),
            ])

            # 4. Descriptor xattr / ACL operations (ENODATA, ENOTSUP, binary+NUL copy, U8 tensor, empty value, remove)
            xattr_payload = b"\x00\x02\xffacl\x00end"
            x_bindings = [
                ("$src", '(fs:open-at cwd "reg.txt" read-write () 0)'),
                ("$dst", '(fs:open-at cwd "otherdir/moved.txt" read-write () 0)'),
                ("$_g_acl", '(println! (RESULT (show-xattr (fs:fd-getxattr $src "system.posix_acl_access"))))'),
                ("$_g_nfs", '(println! (RESULT (show-xattr (fs:fd-getxattr $src "system.nfs4_acl"))))'),
                ("$_g_nul", f'(println! (RESULT (show-xattr (fs:fd-getxattr $src (raw "{b64(b"user.a\x00b")}")))))'),
                ("$_s_bad", '(println! (RESULT (show-unit (fs:fd-setxattr $src "user.cetta_bad" 42))))'),
            ]
            x_expected: list[tuple[str, object]] = [
                ("fd-getxattr system.posix_acl_access matches host errno", ("fail-errno", "fd-getxattr", posix_acl_err)),
                ("fd-getxattr system.nfs4_acl matches host errno", ("fail-errno", "fd-getxattr", nfs4_acl_err)),
                ("fd-getxattr NUL attr name refused", ("fail-kind", "fs:invalid-argument", "fd-getxattr")),
                ("fd-setxattr non-bytes value refused", ("fail-kind", "fs:invalid-argument", "fd-setxattr")),
            ]
            if user_xattr_ok:
                x_bindings.extend([
                    ("$_s1", f'(println! (RESULT (show-unit (fs:fd-setxattr $src "user.cetta_bin" (raw "{b64(xattr_payload)}")))))'),
                    ("$_g1", '(println! (RESULT (show-xattr (fs:fd-getxattr $src "user.cetta_bin"))))'),
                    # Copy from $src to $dst via U8 tensor too
                    ("$_s2", f'(println! (RESULT (show-unit (fs:fd-setxattr $dst "user.cetta_bin" (binary:base64-decode "{b64(xattr_payload)}")))))'),
                    ("$_g2", '(println! (RESULT (show-xattr (fs:fd-getxattr $dst "user.cetta_bin"))))'),
                    # Empty 0-byte xattr
                    ("$_s0", '(println! (RESULT (show-unit (fs:fd-setxattr $dst "user.cetta_empty" ""))))'),
                    ("$_g0", '(println! (RESULT (show-xattr (fs:fd-getxattr $dst "user.cetta_empty"))))'),
                    # Remove + second remove ENODATA
                    ("$_rm1", '(println! (RESULT (show-unit (fs:fd-removexattr $dst "user.cetta_bin"))))'),
                    ("$_rm2", '(println! (RESULT (show-unit (fs:fd-removexattr $dst "user.cetta_bin"))))'),
                ])
                x_expected.extend([
                    ("fd-setxattr raw binary+NUL -> xattr-set", ("sym", "fs:xattr-set")),
                    ("fd-getxattr raw binary+NUL roundtrip", ("xattr-ok", xattr_payload)),
                    ("fd-setxattr U8 tensor binary+NUL -> xattr-set", ("sym", "fs:xattr-set")),
                    ("fd-getxattr copied binary+NUL roundtrip", ("xattr-ok", xattr_payload)),
                    ("fd-setxattr empty value -> xattr-set", ("sym", "fs:xattr-set")),
                    ("fd-getxattr empty value roundtrip", ("xattr-ok", b"")),
                    ("fd-removexattr -> xattr-removed", ("sym", "fs:xattr-removed")),
                    ("fd-removexattr second time -> ENODATA", ("fail-errno", "fd-removexattr", errno.ENODATA)),
                ])
            x_bindings.extend([
                ("$_c1", "(fs:close $src)"),
                ("$_c2", "(fs:close $dst)"),
                ("$_g_cl", '(println! (RESULT (show-xattr (fs:fd-getxattr $src "user.cetta_bin"))))'),
            ])
            x_expected.append(("fd-getxattr closed handle -> invalid-handle", ("fail-kind", "fs:invalid-handle", "fd-getxattr")))
            blocks.append(let_chain(dialect, x_bindings, "()"))
            expected.extend(x_expected)

            # A file given away without the right to do so: EPERM, or EINVAL
            # in a user namespace that has no uid 0; CPython meets the same.
            try:
                os.chown(d / "reg.txt", 0, 0)
                give_away_errno = 0
            except OSError as exc:
                give_away_errno = exc.errno
            if give_away_errno:
                blocks.append(
                    let_chain(
                        dialect,
                        [
                            ("$f", '(fs:open-at cwd "reg.txt" read-write () 0)'),
                            ("$_p", "(println! (RESULT (show-unit (fs:set-owner $f 0 0))))"),
                            ("$_c", "(fs:close $f)"),
                        ],
                        "()",
                    )
                )
                expected.append(("set-owner (0, 0) as non-root matches host errno",
                                 ("fail-errno", "set-owner", give_away_errno)))

            got_list = run_prog(binary=args.binary, dialect=dialect, code="".join(blocks), cwd=d, work=root, tag="all")
            if len(got_list) != len(expected):
                raise SystemExit(f"{dialect}: expected {len(expected)} results, got {len(got_list)}\n{got_list}")

            for (label, want), got in zip(expected, got_list):
                total += 1
                kind = want[0]
                if kind == "fail-errno":
                    _, op_name, want_code = want
                    if got[0] != "fail" or got[1][1] != op_name or got[1][2] != want_code:
                        failures.append((dialect, label, got, want))
                elif kind == "fail-kind":
                    _, want_kind, op_name = want
                    if got[0] != "fail" or got[1][0] != want_kind or got[1][1] != op_name:
                        failures.append((dialect, label, got, want))
                elif kind == "stat-kind":
                    if got[0] != "stat-ok" or got[1][0] != want[1]:
                        failures.append((dialect, label, got, want))
                elif kind == "stat-mode-size":
                    _, want_perm, want_size = want
                    if got[0] != "stat-ok" or (got[1][1] & 0o777) != want_perm or got[1][2] != want_size:
                        failures.append((dialect, label, got, want))
                else:
                    if got != want:
                        failures.append((dialect, label, got, want))

            # Verify final on-disk state after all operations
            total += 4
            if not (d / "realdir" / "sub" / "leaf").is_dir():
                failures.append((dialect, "disk: realdir/sub/leaf created", False, True))
            if not os.path.isdir(os.path.join(os.fsencode(str(d / "realdir")), b"bad\x80sub")):
                failures.append((dialect, "disk: realdir/bad\\x80sub created", False, True))
            if (d / "realdir" / "stage.tmp").exists() or (d / "realdir" / "final.txt").exists():
                failures.append((dialect, "disk: renamed sources absent", True, False))
            moved = d / "otherdir" / "moved.txt"
            if not moved.is_file() or moved.read_bytes() != b"abcdef":
                failures.append((dialect, "disk: otherdir/moved.txt == b'abcdef'", moved.read_bytes() if moved.exists() else None, b"abcdef"))

    for dialect, label, got, want in failures[:40]:
        print(f"FAIL [{dialect}] {label}:\n  got  {got!r}\n  want {want!r}")
    print(f"fs fd/at/acl vs CPython: {total} checks ({','.join(dialects)}, xattr={user_xattr_ok}), {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
