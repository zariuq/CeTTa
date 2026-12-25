#!/usr/bin/env python3
"""Differential verification of generic buffered/unbuffered file streams,
descriptor ownership/borrowing, shared offsets, flush visibility, truncate,
descriptor number identity, and anonymous temporary files against CPython 3.12
across PeTTa, HE, and Prime."""

from __future__ import annotations

import argparse
import base64
import errno
import os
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
(= (id-fd $res)
   (case $res
     (((fs:fd-observed $n) (fs:fd-observed $n))
      ($o $o))))
(= (id-off $res)
   (case $res
     (((fs:offset $p) (fs:offset $p))
      ($o $o))))
(= (show-fd $res)
   (case (id-fd $res)
     (((fs:fd-observed $n) (FD-OK $n))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))))
(= (show-off $res)
   (case (id-off $res)
     (((fs:offset $p) (OFF-OK $p))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))))
(= (show-unit $res)
   (case $res
     ((() UNIT-OK)
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (SYM $o)))))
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
(= (show-written $res)
   (case $res
     (((fs:written $n) (WRITTEN-OK $n))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))))
(= (show-stat-brief $res)
   (case $res
     (((fs:stat-observed $k $m $sz (fs:identity $dev $ino) $nl $u $g)
       (STAT-BRIEF $k $sz $nl))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))))
(= (show-bool $b) (BOOL $b))
(= (make-owned-stream $path)
   (let $h (fs:open-at cwd $path read-write () 0)
     (fs:open-stream $h read-write 16 True)))
(= (copy-loop $src $dst)
   (case (fs:read-chunk $src 4)
     (((fs:chunk $bytes $off)
       (let $_w (fs:write-all $dst $bytes)
         (copy-loop $src $dst)))
      ((fs:end $off) COPY-OK)
      ($o $o))))
"""

HELPERS_PRIME = """
(= (raw $b64) (binary:from-raw-bytes (binary:base64-decode $b64)))
(= (id-fd $res)
   (case $res
     (((fs:fd-observed $n) (fs:fd-observed $n))
      ($o $o))){$n $o})
(= (id-off $res)
   (case $res
     (((fs:offset $p) (fs:offset $p))
      ($o $o))){$p $o})
(= (show-fd $res)
   (case (id-fd $res)
     (((fs:fd-observed $n) (FD-OK $n))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))){$n $kind $op $path $code $obs $pos $msg $o})
(= (show-off $res)
   (case (id-off $res)
     (((fs:offset $p) (OFF-OK $p))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))){$p $kind $op $path $code $obs $pos $msg $o})
(= (show-unit $res)
   (case $res
     ((() UNIT-OK)
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (SYM $o)))){$kind $op $path $code $obs $pos $msg $o})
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
(= (show-written $res)
   (case $res
     (((fs:written $n) (WRITTEN-OK $n))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))){$n $kind $op $path $code $obs $pos $msg $o})
(= (show-stat-brief $res)
   (case $res
     (((fs:stat-observed $k $m $sz (fs:identity $dev $ino) $nl $u $g)
       (STAT-BRIEF $k $sz $nl))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (FAIL $kind $op $code))
      ($o (RAW $o)))){$k $m $sz $dev $ino $nl $u $g $kind $op $path $code $obs $pos $msg $o})
(= (show-bool $b) (BOOL $b))
(= (make-owned-stream $path)
   (let $h (fs:open-at cwd $path read-write () 0)
     (fs:open-stream $h read-write 16 True)){$h})
(= (copy-loop $src $dst)
   (case (fs:read-chunk $src 4)
     (((fs:chunk $bytes $off)
       (let $_w (fs:write-all $dst $bytes)
         (copy-loop $src $dst)){$_w})
      ((fs:end $off) COPY-OK)
      ($o $o))){$bytes $off $o})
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
    m = re.match(r"^\(FD-OK (-?\d+)\)$", body)
    if m:
        return ("fd-ok", int(m.group(1)))
    m = re.match(r"^\(OFF-OK (-?\d+)\)$", body)
    if m:
        return ("off-ok", int(m.group(1)))
    m = re.match(r"^\(WRITTEN-OK (-?\d+)\)$", body)
    if m:
        return ("written-ok", int(m.group(1)))
    m = re.match(r"^\(STAT-BRIEF (\S+) (-?\d+) (-?\d+)\)$", body)
    if m:
        return ("stat-brief", (m.group(1), int(m.group(2)), int(m.group(3))))
    m = re.match(r'^\(CHUNK-OK "([^"]*)" (-?\d+)\)$', body)
    if m:
        return ("chunk-ok", (base64.b64decode(m.group(1)), int(m.group(2))))
    m = re.match(r"^\(CHUNK-END (-?\d+)\)$", body)
    if m:
        return ("chunk-end", int(m.group(1)))
    m = re.match(r"^\(BOOL (True|False|true|false)\)$", body)
    if m:
        return ("bool", m.group(1).lower() == "true")
    return ("raw", body)


def run_prog(binary: Path, dialect: str, code: str, cwd: Path, work: Path, tag: str) -> list[tuple[str, object]]:
    prog = work / f"fs_stream_{dialect}_{tag}.metta"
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


def cpython_oracle_buffered_random(root: Path) -> dict[str, object]:
    """Run the exact same buffered r+b transition sequence in CPython 3.12."""
    p = root / "_oracle_br.bin"
    p.write_bytes(b"0123456789")
    fd = os.open(p, os.O_RDWR)
    res: dict[str, object] = {}
    try:
        with os.fdopen(fd, "r+b", buffering=8, closefd=False) as s:
            res["r1"] = s.read(2)
            res["t1"] = s.tell()
            res["k1"] = os.lseek(fd, 0, os.SEEK_CUR)
            res["sk1"] = s.seek(2, os.SEEK_CUR)
            res["r2"] = s.read(2)
            res["w1"] = s.write(b"ZZ")
            res["t2"] = s.tell()
            res["sk2"] = s.seek(-1, os.SEEK_CUR)
            res["k2"] = os.lseek(fd, 0, os.SEEK_CUR)
            res["r3"] = s.read(2)
            s.seek(0)
            s.write(b"ABCDEFG")
            res["t3"] = s.tell()
            res["pre_before_trunc"] = os.pread(fd, 16, 0)
            s.truncate(4)
            res["t4"] = s.tell()
            res["pre_after_trunc4"] = os.pread(fd, 16, 0)
            s.seek(0)
            res["r4"] = s.read(2)
            s.truncate()
            res["t5"] = s.tell()
            res["pre_after_trunc_cur"] = os.pread(fd, 16, 0)
            s.truncate(6)
            res["t6"] = s.tell()
            res["pre_after_trunc6"] = os.pread(fd, 16, 0)
    finally:
        os.close(fd)
        p.unlink()
    return res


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
        br_oracle = cpython_oracle_buffered_random(root)

        for dialect in dialects:
            d = root / f"case_{dialect}"
            d.mkdir()
            (d / "subdir").mkdir()
            (d / "shared.bin").write_bytes(b"0123456789abcdef")
            (d / "br.bin").write_bytes(b"0123456789")
            (d / "owned.bin").write_bytes(b"KEEPME")
            (d / "owned_gc.bin").write_bytes(b"SURVIVE")
            (d / "append.bin").write_bytes(b"012345")
            (d / "close_first.bin").write_bytes(b"abcdef")
            (d / "research.txt").write_bytes(b"ORIGINAL-CONTENT-12345")

            blocks: list[str] = []
            expected: list[tuple[str, object]] = []

            # 1. rb unbuffered closefd=False + borrowed r+b sharing exact fd & offset + fd-number identity
            blocks.append(
                let_chain(
                    dialect,
                    [
                        ("$fd", '(fs:open-at cwd "shared.bin" read-write () 0)'),
                        ("$rb", "(fs:open-stream $fd read 0 False)"),
                        ("$n_fd", "(fs:fd-number $fd)"),
                        ("$n_rb", "(fs:fd-number $rb)"),
                        ("$_eq1", "(println! (RESULT (show-bool (== $n_fd $n_rb))))"),
                        ("$_f1", "(println! (RESULT (show-fd $n_rb)))"),
                        # rb is read-only: write & truncate refused
                        ("$_rbw", '(println! (RESULT (show-written (fs:write-all $rb "no"))))'),
                        ("$_rbt", "(println! (RESULT (show-unit (fs:truncate $rb 0))))"),
                        # flock & fstat work directly on rb stream
                        ("$_rblk", "(println! (RESULT (show-unit (fs:lock $rb exclusive))))"),
                        ("$_rbul", "(println! (RESULT (show-unit (fs:unlock $rb))))"),
                        ("$_rbst", "(println! (RESULT (show-stat-brief (fs:fd-stat $rb))))"),
                        # read(4) advances shared kernel offset to 4
                        ("$_rbr1", "(println! (RESULT (show-chunk (fs:read-chunk $rb 4))))"),
                        ("$_rbt1", "(println! (RESULT (show-off (fs:tell $rb))))"),
                        ("$_fdt1", "(println! (RESULT (show-off (fs:tell $fd))))"),
                        # Open borrowed buffered r+b directly from $rb (fileio.py existing.fileno() pattern)
                        ("$rw", "(fs:open-stream $rb read-write -1 False)"),
                        ("$_eq2", "(println! (RESULT (show-bool (== $n_fd (fs:fd-number $rw)))))"),
                        ("$_rwt0", "(println! (RESULT (show-off (fs:tell $rw))))"),
                        ("$_rwsk", "(fs:seek $rw 0 set)"),
                        ("$_rww", '(println! (RESULT (show-written (fs:write-all $rw "HELLO"))))'),
                        # Before flush: tell is 5, kernel offset still 0, pread sees old bytes
                        ("$_rwt1", "(println! (RESULT (show-off (fs:tell $rw))))"),
                        ("$_fdt2", "(println! (RESULT (show-off (fs:tell $fd))))"),
                        ("$_pre0", "(println! (RESULT (show-chunk (fs:read-chunk $fd 16 0))))"),
                        # truncate(current) flushes HELLO and truncates to 5, keeping tell=5
                        ("$_rwtr", "(println! (RESULT (show-unit (fs:truncate $rw current))))"),
                        ("$_rwt2", "(println! (RESULT (show-off (fs:tell $rw))))"),
                        ("$_pre1", "(println! (RESULT (show-chunk (fs:read-chunk $fd 16 0))))"),
                        ("$_rwfl", "(println! (RESULT (show-unit (fs:flush $rw))))"),
                        # Read-ahead then close(closefd=False) rewinds kernel fd back to logical offset
                        ("$_rwsk2", "(fs:seek $rw 0 set)"),
                        ("$_rwr1", "(println! (RESULT (show-chunk (fs:read-chunk $rw 3))))"),
                        ("$_rwcl", "(println! (RESULT (show-unit (fs:close $rw))))"),
                        ("$_fdt3", "(println! (RESULT (show-off (fs:tell $fd))))"),
                        # $rb is still open & usable after $rw borrowed close
                        ("$_rbsk", "(fs:seek $rb 0 set)"),
                        ("$_rbr2", "(println! (RESULT (show-chunk (fs:read-chunk $rb 16))))"),
                        ("$_rbcl", "(println! (RESULT (show-unit (fs:close $rb))))"),
                        # Closed $rb rejects further ops, while original $fd remains open & usable!
                        ("$_rbcl_n", "(println! (RESULT (show-fd (fs:fd-number $rb))))"),
                        ("$_fdst", "(println! (RESULT (show-stat-brief (fs:fd-stat $fd))))"),
                        ("$_fdsy", "(println! (RESULT (show-unit (fs:sync $fd))))"),
                        ("$_fdcl", "(println! (RESULT (show-unit (fs:close $fd))))"),
                    ],
                    "()",
                )
            )
            expected.extend([
                ("fd-number($fd) == fd-number($rb)", ("bool", True)),
                ("fd-number($rb) >= 3", ("fd-ge", 3)),
                ("write-all on rb stream refused", ("fail-kind", "fs:invalid-argument", "write-all")),
                ("truncate on rb stream refused", ("fail-kind", "fs:invalid-argument", "truncate")),
                ("flock exclusive on rb stream", ("sym", "fs:locked")),
                ("unlock on rb stream", ("sym", "fs:unlocked")),
                ("fd-stat on rb stream", ("stat-brief", ("regular", 16, 1))),
                ("rb read(4)", ("chunk-ok", (b"0123", 0))),
                ("rb tell after read(4)", ("off-ok", 4)),
                ("shared fd tell after rb read(4)", ("off-ok", 4)),
                ("fd-number($fd) == fd-number($rw)", ("bool", True)),
                ("r+b initial tell inherits shared offset 4", ("off-ok", 4)),
                ("r+b write HELLO", ("written-ok", 5)),
                ("r+b tell=5 before flush", ("off-ok", 5)),
                ("kernel offset still 0 before flush", ("off-ok", 0)),
                ("pread sees old bytes before flush", ("chunk-ok", (b"0123456789abcdef", 0))),
                ("r+b truncate(current) -> truncated", ("sym", "fs:truncated")),
                ("r+b tell=5 after truncate(current)", ("off-ok", 5)),
                ("pread sees HELLO (size 5) after truncate(current)", ("chunk-ok", (b"HELLO", 0))),
                ("r+b flush -> flushed", ("sym", "fs:flushed")),
                ("r+b read(3) before close", ("chunk-ok", (b"HEL", 0))),
                ("r+b close(closefd=False) -> closed", ("sym", "fs:closed")),
                ("kernel offset rewound to 3 after borrowed r+b close", ("off-ok", 3)),
                ("rb still reads HELLO after borrowed r+b close", ("chunk-ok", (b"HELLO", 0))),
                ("rb close(closefd=False) -> closed", ("sym", "fs:closed")),
                ("closed rb fd-number -> invalid-handle", ("fail-kind", "fs:invalid-handle", "fd-number")),
                ("original $fd still stat-able after borrowed closes", ("stat-brief", ("regular", 5, 1))),
                ("original $fd still fsync-able after borrowed closes", ("sym", "fs:synced")),
                ("original $fd closes cleanly", ("sym", "fs:closed")),
            ])

            # 2. BufferedRandom exact CPython 3.12 parity (buffering=8)
            blocks.append(
                let_chain(
                    dialect,
                    [
                        ("$fd", '(fs:open-at cwd "br.bin" read-write () 0)'),
                        ("$s", "(fs:open-stream $fd read-write 8 False)"),
                        ("$_r1", "(println! (RESULT (show-chunk (fs:read-chunk $s 2))))"),
                        ("$_t1", "(println! (RESULT (show-off (fs:tell $s))))"),
                        ("$_k1", "(println! (RESULT (show-off (fs:tell $fd))))"),
                        ("$_sk1", "(println! (RESULT (show-off (fs:seek $s 2 current))))"),
                        ("$_r2", "(println! (RESULT (show-chunk (fs:read-chunk $s 2))))"),
                        ("$_w1", '(println! (RESULT (show-written (fs:write-all $s "ZZ"))))'),
                        ("$_t2", "(println! (RESULT (show-off (fs:tell $s))))"),
                        ("$_sk2", "(println! (RESULT (show-off (fs:seek $s -1 current))))"),
                        ("$_k2", "(println! (RESULT (show-off (fs:tell $fd))))"),
                        ("$_r3", "(println! (RESULT (show-chunk (fs:read-chunk $s 2))))"),
                        ("$_sk0", "(fs:seek $s 0 set)"),
                        ("$_w2", '(fs:write-all $s "ABCDEFG")'),
                        ("$_t3", "(println! (RESULT (show-off (fs:tell $s))))"),
                        ("$_p0", "(println! (RESULT (show-chunk (fs:read-chunk $fd 16 0))))"),
                        ("$_tr4", "(fs:truncate $s 4)"),
                        ("$_t4", "(println! (RESULT (show-off (fs:tell $s))))"),
                        ("$_p1", "(println! (RESULT (show-chunk (fs:read-chunk $fd 16 0))))"),
                        ("$_sk0b", "(fs:seek $s 0 set)"),
                        ("$_r4", "(println! (RESULT (show-chunk (fs:read-chunk $s 2))))"),
                        ("$_trc", "(fs:truncate $s current)"),
                        ("$_t5", "(println! (RESULT (show-off (fs:tell $s))))"),
                        ("$_p2", "(println! (RESULT (show-chunk (fs:read-chunk $fd 16 0))))"),
                        ("$_tr6", "(fs:truncate $s 6)"),
                        ("$_t6", "(println! (RESULT (show-off (fs:tell $s))))"),
                        ("$_p3", "(println! (RESULT (show-chunk (fs:read-chunk $fd 16 0))))"),
                        ("$_cs", "(fs:close $s)"),
                        ("$_cf", "(fs:close $fd)"),
                    ],
                    "()",
                )
            )
            expected.extend([
                ("br r1 == oracle", ("chunk-ok", (br_oracle["r1"], 0))),
                ("br t1 == oracle", ("off-ok", br_oracle["t1"])),
                ("br k1 == oracle (read-ahead=8)", ("off-ok", br_oracle["k1"])),
                ("br seek(2, CUR) == oracle", ("off-ok", br_oracle["sk1"])),
                ("br r2 == oracle", ("chunk-ok", (br_oracle["r2"], 4))),
                ("br write(ZZ) == oracle", ("written-ok", br_oracle["w1"])),
                ("br t2 == oracle", ("off-ok", br_oracle["t2"])),
                ("br seek(-1, CUR) == oracle", ("off-ok", br_oracle["sk2"])),
                ("br k2 == oracle", ("off-ok", br_oracle["k2"])),
                ("br r3 == oracle", ("chunk-ok", (br_oracle["r3"], 7))),
                ("br t3 (buffered write < buf_cap=8) == oracle", ("off-ok", br_oracle["t3"])),
                ("br pread before trunc(4) == oracle", ("chunk-ok", (br_oracle["pre_before_trunc"], 0))),
                ("br t4 after trunc(4) == oracle", ("off-ok", br_oracle["t4"])),
                ("br pread after trunc(4) == oracle", ("chunk-ok", (br_oracle["pre_after_trunc4"], 0))),
                ("br r4 == oracle", ("chunk-ok", (br_oracle["r4"], 0))),
                ("br t5 after trunc(current) == oracle", ("off-ok", br_oracle["t5"])),
                ("br pread after trunc(current) == oracle", ("chunk-ok", (br_oracle["pre_after_trunc_cur"], 0))),
                ("br t6 after trunc(6) == oracle", ("off-ok", br_oracle["t6"])),
                ("br pread after trunc(6) == oracle (NUL-extended)", ("chunk-ok", (br_oracle["pre_after_trunc6"], 0))),
            ])

            # 3. w+b owned (closefd=True): does NOT truncate on open, original fd usable while open, EBADF after stream close; plus GC survival of owned stream!
            blocks.append(
                let_chain(
                    dialect,
                    [
                        ("$fd", '(fs:open-at cwd "owned.bin" read-write () 0)'),
                        ("$s", "(fs:open-stream $fd read-write -1 True)"),
                        # fdopen w+b does not truncate existing bytes
                        ("$_r0", "(println! (RESULT (show-chunk (fs:read-chunk $s 16))))"),
                        ("$_sk0", "(fs:seek $s 0 set)"),
                        ("$_w", '(fs:write-all $s "NEW-DATA")'),
                        ("$_fl", "(println! (RESULT (show-unit (fs:flush $s))))"),
                        # Original $fd handle still works for fstat / fchmod / fsync while owned stream is open!
                        ("$_st1", "(println! (RESULT (show-stat-brief (fs:fd-stat $fd))))"),
                        ("$_cm", "(println! (RESULT (show-unit (fs:set-mode $fd 384))))"),
                        ("$_sy", "(println! (RESULT (show-unit (fs:sync $fd))))"),
                        # Close owned stream -> closes underlying OS fd!
                        ("$_cls", "(println! (RESULT (show-unit (fs:close $s))))"),
                        ("$_st2", "(println! (RESULT (show-stat-brief (fs:fd-stat $fd))))"),
                        ("$_fn2", "(println! (RESULT (show-fd (fs:fd-number $fd))))"),
                        ("$_clf", "(println! (RESULT (show-unit (fs:close $fd))))"),
                        # Owned stream returned from helper survives original handle going out of scope
                        ("$sgc", '(make-owned-stream "owned_gc.bin")'),
                        ("$_rgc", "(println! (RESULT (show-chunk (fs:read-chunk $sgc 16))))"),
                        ("$_cgc", "(println! (RESULT (show-unit (fs:close $sgc))))"),
                    ],
                    "()",
                )
            )
            expected.extend([
                ("owned open-stream preserves KEEPME", ("chunk-ok", (b"KEEPME", 0))),
                ("owned stream flush", ("sym", "fs:flushed")),
                ("original $fd fstat succeeds while owned stream open", ("stat-brief", ("regular", 8, 1))),
                ("original $fd fchmod succeeds while owned stream open", ("sym", "fs:mode-set")),
                ("original $fd fsync succeeds while owned stream open", ("sym", "fs:synced")),
                ("owned stream close -> closed", ("sym", "fs:closed")),
                ("original $fd fstat after owned stream close -> EBADF", ("fail-errno", "fd-stat", errno.EBADF)),
                ("original $fd fd-number after owned stream close -> EBADF", ("fail-errno", "fd-number", errno.EBADF)),
                ("original $fd close after owned stream close -> EBADF", ("fail-errno", "close", errno.EBADF)),
                ("owned stream from helper reads SURVIVE", ("chunk-ok", (b"SURVIVE", 0))),
                ("owned stream from helper closes cleanly", ("sym", "fs:closed")),
            ])

            # 4. Borrowed stream after original fd closed first -> EBADF; a+b / write-only; directory EISDIR & validation
            blocks.append(
                let_chain(
                    dialect,
                    [
                        # Original closed while borrowed stream still exists
                        ("$f0", '(fs:open-at cwd "close_first.bin" read-write () 0)'),
                        ("$b0", "(fs:open-stream $f0 read-write 8 False)"),
                        ("$_cf0", "(fs:close $f0)"),
                        ("$_bt0", "(println! (RESULT (show-off (fs:tell $b0))))"),
                        ("$_br0", "(println! (RESULT (show-chunk (fs:read-chunk $b0 4))))"),
                        ("$_bs0", "(println! (RESULT (show-stat-brief (fs:fd-stat $b0))))"),
                        ("$_cb0", "(println! (RESULT (show-unit (fs:close $b0))))"),
                        # a+b seeks to EOF at open; write-only refuses read
                        ("$fa", '(fs:open-at cwd "append.bin" read-write () 0)'),
                        ("$sa", "(fs:open-stream $fa append-read-write 8 False)"),
                        ("$_at0", "(println! (RESULT (show-off (fs:tell $sa))))"),
                        ("$_aw1", '(fs:write-all $sa "!")'),
                        ("$_afl", "(fs:flush $sa)"),
                        ("$_ask", "(fs:seek $sa 0 set)"),
                        ("$_ard", "(println! (RESULT (show-chunk (fs:read-chunk $sa 16))))"),
                        ("$_csa", "(fs:close $sa)"),
                        ("$sw", "(fs:open-stream $fa write 8 True)"),
                        ("$_swr", "(println! (RESULT (show-chunk (fs:read-chunk $sw 4))))"),
                        ("$_csw", "(fs:close $sw)"),
                        # directory-reader & open-at directory -> EISDIR
                        ("$dh", '(fs:open-directory-at cwd "subdir" ("no-follow"))'),
                        ("$_ed1", "(println! (RESULT (show-handle-err (fs:open-stream $dh read 0 False))))"),
                        ("$_dhst", "(println! (RESULT (show-stat-brief (fs:fd-stat $dh))))"),
                        ("$_cdh", "(fs:close $dh)"),
                        ("$dro", '(fs:open-at cwd "subdir" read ("no-follow") 0)'),
                        ("$_ed2", "(println! (RESULT (show-handle-err (fs:open-stream $dro read 0 False))))"),
                        ("$_cdro", "(fs:close $dro)"),
                        # Invalid arguments
                        ("$fv", '(fs:open-at cwd "append.bin" read () 0)'),
                        ("$_iv1", "(println! (RESULT (show-handle-err (fs:open-stream $fv bogus-mode 0 False))))"),
                        ("$_iv2", "(println! (RESULT (show-handle-err (fs:open-stream $fv read -2 False))))"),
                        ("$_iv3", "(println! (RESULT (show-handle-err (fs:open-stream $fv read 9999999999999999999999 False))))"),
                        ("$_iv4", "(println! (RESULT (show-handle-err (fs:open-stream $fv read 0 not-a-bool))))"),
                        ("$_cfv", "(fs:close $fv)"),
                    ],
                    "()",
                )
            )
            expected.extend([
                ("borrowed tell after owner close -> EBADF", ("fail-errno", "tell", errno.EBADF)),
                ("borrowed read after owner close -> EBADF", ("fail-errno", "read-chunk", errno.EBADF)),
                ("borrowed fd-stat after owner close -> EBADF", ("fail-errno", "fd-stat", errno.EBADF)),
                ("borrowed close after owner close -> closed", ("sym", "fs:closed")),
                ("a+b initial tell == 6", ("off-ok", 6)),
                ("a+b appended read == 012345!", ("chunk-ok", (b"012345!", 0))),
                ("write-only stream read refused", ("fail-kind", "fs:invalid-argument", "read-chunk")),
                ("open-stream on directory-reader -> EISDIR", ("fail-errno", "open-stream", errno.EISDIR)),
                ("directory-reader stays open after EISDIR", ("stat-brief", ("directory", -1, -1))),
                ("open-stream on open-at directory -> EISDIR", ("fail-errno", "open-stream", errno.EISDIR)),
                ("open-stream bogus mode -> invalid-argument", ("fail-kind", "fs:invalid-argument", "open-stream")),
                ("open-stream buffering -2 -> invalid-argument", ("fail-kind", "fs:invalid-argument", "open-stream")),
                ("open-stream buffering bigint -> EOVERFLOW", ("fail-errno", "open-stream", errno.EOVERFLOW)),
                ("open-stream non-bool close-fd -> invalid-argument", ("fail-kind", "fs:invalid-argument", "open-stream")),
            ])

            # 5. Anonymous temporary files (default, directory-reader, path, unbuffered/buffered, binary+NUL & U8 tensor)
            tmp_payload = b"\x00anon\xffpayload\x00!"
            blocks.append(
                let_chain(
                    dialect,
                    [
                        ("$t1", "(fs:open-temp-file default -1)"),
                        ("$_t1st", "(println! (RESULT (show-stat-brief (fs:fd-stat $t1))))"),
                        ("$_t1w1", f'(println! (RESULT (show-written (fs:write-all $t1 (raw "{b64(tmp_payload)}")))))'),
                        ("$_t1w2", f'(println! (RESULT (show-written (fs:write-all $t1 (binary:base64-decode "{b64(b"U8")}")))))'),
                        ("$_t1sk", "(fs:seek $t1 0 set)"),
                        ("$_t1rd", "(println! (RESULT (show-chunk (fs:read-chunk $t1 64))))"),
                        ("$_t1cl", "(println! (RESULT (show-unit (fs:close $t1))))"),
                        # Temp file in explicit directory-reader (unbuffered)
                        ("$sd", '(fs:open-directory-at cwd "subdir" ("no-follow"))'),
                        ("$t2", "(fs:open-temp-file $sd 0)"),
                        ("$_t2st", "(println! (RESULT (show-stat-brief (fs:fd-stat $t2))))"),
                        ("$_t2w", '(fs:write-all $t2 "unbuf-tmp")'),
                        ("$_t2sk", "(fs:seek $t2 0 set)"),
                        ("$_t2rd", "(println! (RESULT (show-chunk (fs:read-chunk $t2 32))))"),
                        ("$_t2cl", "(fs:close $t2)"),
                        ("$_csd", "(fs:close $sd)"),
                        # Error cases: missing dir, file as dir, closed dir handle
                        ("$_te1", '(println! (RESULT (show-handle-err (fs:open-temp-file "no_such_dir" -1))))'),
                        ("$_te2", '(println! (RESULT (show-handle-err (fs:open-temp-file "append.bin" -1))))'),
                        ("$_te3", "(println! (RESULT (show-handle-err (fs:open-temp-file $sd -1))))"),
                    ],
                    "()",
                )
            )
            expected.extend([
                ("open-temp-file default -> regular, size=0, nlink=0", ("stat-brief", ("regular", 0, 0))),
                ("open-temp-file write raw binary+NUL", ("written-ok", len(tmp_payload))),
                ("open-temp-file write U8 tensor", ("written-ok", 2)),
                ("open-temp-file readback exact bytes", ("chunk-ok", (tmp_payload + b"U8", 0))),
                ("open-temp-file close -> closed", ("sym", "fs:closed")),
                ("open-temp-file dir-reader unbuffered -> regular, size=0, nlink=0", ("stat-brief", ("regular", 0, 0))),
                ("open-temp-file unbuffered readback", ("chunk-ok", (b"unbuf-tmp", 0))),
                ("open-temp-file missing dir -> ENOENT", ("fail-errno", "open-temp-file", errno.ENOENT)),
                ("open-temp-file file-as-dir -> ENOTDIR", ("fail-errno", "open-temp-file", errno.ENOTDIR)),
                ("open-temp-file closed dir -> invalid-handle", ("fail-kind", "fs:invalid-handle", "open-temp-file")),
            ])

            # 6. Full end-to-end overwrite + rollback recovery simulation (exact fileio.py pattern)
            blocks.append(
                let_chain(
                    dialect,
                    [
                        ("$orig_fd", '(fs:open-at cwd "research.txt" read-write ("no-follow" "non-block") 0)'),
                        ("$existing", "(fs:open-stream $orig_fd read 0 False)"),
                        ("$_lk", "(println! (RESULT (show-unit (fs:lock $existing exclusive))))"),
                        ("$backup", "(fs:open-temp-file default -1)"),
                        ("$_sk_e0", "(fs:seek $existing 0 set)"),
                        ("$_cp1", "(println! (RESULT (show-unit (copy-loop $existing $backup))))"),
                        # Overwrite via borrowed buffered r+b stream opened from $existing
                        ("$wr", "(fs:open-stream $existing read-write -1 False)"),
                        ("$_sk_w0", "(fs:seek $wr 0 set)"),
                        ("$_ww", '(fs:write-all $wr "SHORT")'),
                        ("$_wtr", "(fs:truncate $wr current)"),
                        ("$_wfl", "(fs:flush $wr)"),
                        ("$_wcl", "(fs:close $wr)"),
                        ("$_sy1", "(fs:sync $existing)"),
                        ("$_sk_e1", "(fs:seek $existing 0 set)"),
                        ("$_rd1", "(println! (RESULT (show-chunk (fs:read-chunk $existing 64))))"),
                        # Roll back from anonymous backup file
                        ("$_sk_b0", "(fs:seek $backup 0 set)"),
                        ("$rs", "(fs:open-stream $existing read-write -1 False)"),
                        ("$_sk_r0", "(fs:seek $rs 0 set)"),
                        ("$_cp2", "(println! (RESULT (show-unit (copy-loop $backup $rs))))"),
                        ("$_rtr", "(fs:truncate $rs current)"),
                        ("$_rfl", "(fs:flush $rs)"),
                        ("$_rcl", "(fs:close $rs)"),
                        ("$_sy2", "(fs:sync $existing)"),
                        ("$_sk_e2", "(fs:seek $existing 0 set)"),
                        ("$_rd2", "(println! (RESULT (show-chunk (fs:read-chunk $existing 64))))"),
                        ("$_clb", "(fs:close $backup)"),
                        ("$_cle", "(fs:close $existing)"),
                        ("$_clo", "(println! (RESULT (show-unit (fs:close $orig_fd))))"),
                    ],
                    "()",
                )
            )
            expected.extend([
                ("recovery: lock exclusive on existing", ("sym", "fs:locked")),
                ("recovery: backup copy-loop ok", ("sym", "COPY-OK")),
                ("recovery: overwritten readback == SHORT", ("chunk-ok", (b"SHORT", 0))),
                ("recovery: restore copy-loop ok", ("sym", "COPY-OK")),
                ("recovery: restored readback == ORIGINAL-CONTENT-12345", ("chunk-ok", (b"ORIGINAL-CONTENT-12345", 0))),
                ("recovery: orig_fd closes cleanly after all borrowed streams closed", ("sym", "fs:closed")),
            ])

            got_list = run_prog(binary=args.binary, dialect=dialect, code="".join(blocks), cwd=d, work=root, tag="all")
            if len(got_list) != len(expected):
                raise SystemExit(
                    f"{dialect}: expected {len(expected)} results, got {len(got_list)}\n{got_list}"
                )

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
                elif kind == "fd-ge":
                    if got[0] != "fd-ok" or got[1] < want[1]:
                        failures.append((dialect, label, got, want))
                elif kind == "stat-brief" and want[1][1] == -1:
                    if got[0] != "stat-brief" or got[1][0] != want[1][0]:
                        failures.append((dialect, label, got, want))
                else:
                    if got != want:
                        failures.append((dialect, label, got, want))

            # Verify final on-disk contents match expectations and subdir has no stray temp files!
            total += 4
            if (d / "shared.bin").read_bytes() != b"HELLO":
                failures.append((dialect, "disk: shared.bin == b'HELLO'", (d / "shared.bin").read_bytes(), b"HELLO"))
            if (d / "owned.bin").read_bytes() != b"NEW-DATA":
                failures.append((dialect, "disk: owned.bin == b'NEW-DATA'", (d / "owned.bin").read_bytes(), b"NEW-DATA"))
            if (d / "research.txt").read_bytes() != b"ORIGINAL-CONTENT-12345":
                failures.append(
                    (dialect, "disk: research.txt restored", (d / "research.txt").read_bytes(), b"ORIGINAL-CONTENT-12345")
                )
            if list((d / "subdir").iterdir()) != []:
                failures.append((dialect, "disk: subdir has no leaked temp files", list((d / "subdir").iterdir()), []))

    for dialect, label, got, want in failures[:40]:
        print(f"FAIL [{dialect}] {label}:\n  got  {got!r}\n  want {want!r}")
    print(f"fs stream vs CPython: {total} checks ({','.join(dialects)}), {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
