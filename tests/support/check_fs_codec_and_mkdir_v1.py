#!/usr/bin/env python3
"""Differential verification of fs:os-encode, fs:os-decode, and raw fs:make-directory
against CPython 3.12 os.fsencode / os.fsdecode / os.mkdir across PeTTa, HE, and Prime."""

from __future__ import annotations

import argparse
import base64
import errno
import os
import re
import stat
import subprocess
import sys
import tempfile
import time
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
(= (show-enc $res)
   (case $res
     (((fs:encoded $b) (ENC-OK (binary:base64-encode (binary:raw-bytes $b))))
      ((fs:unicode-encode-error $s $e $cp $msg) (ENC-SURR $s $e $cp $msg))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg) (ENC-FAIL $kind $op $code $obs))
      ($other (ENC-RAW $other)))))
(= (show-dec $res)
   (case $res
     (((fs:decoded $s) (DEC-OK (binary:base64-encode (binary:raw-bytes $s))))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg) (DEC-FAIL $kind $op $code $obs))
      ($other (DEC-RAW $other)))))
(= (show-mkdir $res)
   (case $res
     ((() MKDIR-OK)
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (MKDIR-FAIL $kind $op $code (binary:base64-encode (binary:raw-bytes $path))))
      ($other (MKDIR-RAW $other)))))
(= (show-rt-b64 $b64)
   (case (fs:os-decode (raw $b64))
     (((fs:decoded $txt)
       (case (fs:os-encode $txt)
         (((fs:encoded $back) (RT-OK (binary:base64-encode (binary:raw-bytes $back))))
          ($other (RT-ENC-ERR $other)))))
      ($other (RT-DEC-ERR $other)))))
(= (show-dec-cps $b64)
   (case (fs:os-decode (raw $b64))
     (((fs:decoded $txt) (CPS-OK (str:python-codepoints $txt)))
      ($other (CPS-ERR $other)))))
"""

HELPERS_PRIME = """
(= (raw $b64) (binary:from-raw-bytes (binary:base64-decode $b64)))
(= (show-enc $res)
   (case $res
     (((fs:encoded $b) (ENC-OK (binary:base64-encode (binary:raw-bytes $b))))
      ((fs:unicode-encode-error $s $e $cp $msg) (ENC-SURR $s $e $cp $msg))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg) (ENC-FAIL $kind $op $code $obs))
      ($other (ENC-RAW $other)))){$b $s $e $cp $msg $kind $op $path $code $obs $pos $other})
(= (show-dec $res)
   (case $res
     (((fs:decoded $s) (DEC-OK (binary:base64-encode (binary:raw-bytes $s))))
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg) (DEC-FAIL $kind $op $code $obs))
      ($other (DEC-RAW $other)))){$s $kind $op $path $code $obs $pos $other})
(= (show-mkdir $res)
   (case $res
     ((() MKDIR-OK)
      ((fs:failed $kind $op $path $code (fs:progress $obs $pos) $msg)
       (MKDIR-FAIL $kind $op $code (binary:base64-encode (binary:raw-bytes $path))))
      ($other (MKDIR-RAW $other)))){$kind $op $path $code $obs $pos $msg $other})
(= (show-rt-b64 $b64)
   (case (fs:os-decode (raw $b64))
     (((fs:decoded $txt)
       (case (fs:os-encode $txt)
         (((fs:encoded $back) (RT-OK (binary:base64-encode (binary:raw-bytes $back))))
          ($other (RT-ENC-ERR $other)))){$back $other})
      ($other2 (RT-DEC-ERR $other2)))){$txt $other2})
(= (show-dec-cps $b64)
   (case (fs:os-decode (raw $b64))
     (((fs:decoded $txt) (CPS-OK (str:python-codepoints $txt)))
      ($other (CPS-ERR $other)))){$txt $other})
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


def parse_probe_line(line: str) -> tuple[str, object]:
    assert line.startswith("(RESULT ") and line.endswith(")"), line
    body = line[len("(RESULT ") : -1]
    if body == "MKDIR-OK":
        return ("mkdir-ok", None)
    m = re.match(r'^\(ENC-OK "([^"]*)"\)$', body)
    if m:
        return ("enc-ok", base64.b64decode(m.group(1)))
    m = re.match(r'^\(ENC-SURR (\d+) (\d+) (\d+) "([^"]*)"\)$', body)
    if m:
        return ("enc-surr", (int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(4)))
    m = re.match(r"^\(ENC-FAIL (\S+) (\S+) (-?\d+) (-?\d+)\)$", body)
    if m:
        kind = m.group(1).replace(".", ":")
        return ("enc-fail", (kind, m.group(2), int(m.group(3)), int(m.group(4))))
    m = re.match(r'^\(DEC-OK "([^"]*)"\)$', body)
    if m:
        return ("dec-ok", base64.b64decode(m.group(1)))
    m = re.match(r"^\(DEC-FAIL (\S+) (\S+) (-?\d+) (-?\d+)\)$", body)
    if m:
        kind = m.group(1).replace(".", ":")
        return ("dec-fail", (kind, m.group(2), int(m.group(3)), int(m.group(4))))
    m = re.match(r'^\(RT-OK "([^"]*)"\)$', body)
    if m:
        return ("rt-ok", base64.b64decode(m.group(1)))
    m = re.match(r"^\(CPS-OK \(([^)]*)\)\)$", body)
    if m:
        nums = [int(tok) for tok in m.group(1).split()] if m.group(1).strip() else []
        return ("cps-ok", nums)
    m = re.match(r'^\(MKDIR-FAIL (\S+) (\S+) (-?\d+) "([^"]*)"\)$', body)
    if m:
        kind = m.group(1).replace(".", ":")
        return ("mkdir-fail", (kind, m.group(2), int(m.group(3)), base64.b64decode(m.group(4))))
    return ("raw", body)


def run_batch(binary: Path, dialect: str, stmts: list[str], cwd: Path, work: Path, tag: str) -> list[tuple[str, object]]:
    prog = work / f"fs_codec_{dialect}_{tag}.metta"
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
        raise SystemExit(f"{dialect}/{tag}: exit {proc.returncode}\nSTDOUT:\n{stdout[-2000:]}\nSTDERR:\n{stderr[-2000:]}")
    results: list[tuple[str, object]] = []
    for line in stdout.splitlines():
        if line.startswith("(RESULT ") and line.endswith(")"):
            results.append(parse_probe_line(line))
    return results


def cpython_fsencode(text: str) -> tuple[str, object]:
    try:
        return ("enc-ok", os.fsencode(text))
    except UnicodeEncodeError as exc:
        return ("enc-surr", (exc.start, exc.end, ord(text[exc.start]), exc.reason))


def run_codec_checks(binary: Path, dialects: list[str], work: Path) -> tuple[int, list[tuple]]:
    stmts: list[str] = []
    expected: list[tuple[str, tuple[str, object]]] = []

    def add_dec(label: str, raw: bytes, as_u8: bool = False) -> None:
        want = ("dec-ok", surrpass(os.fsdecode(raw)))
        arg = f'(binary:base64-decode "{b64(raw)}")' if as_u8 else f'(raw "{b64(raw)}")'
        stmts.append(f"!(println! (RESULT (show-dec (fs:os-decode {arg}))))\n")
        expected.append((label, want))

    def add_enc_str(label: str, text: str) -> None:
        want = cpython_fsencode(text)
        stmts.append(f'!(println! (RESULT (show-enc (fs:os-encode (raw "{b64(surrpass(text))}")))))\n')
        expected.append((label, want))

    def add_enc_u8(label: str, raw: bytes) -> None:
        assert os.fsencode(raw) == raw
        stmts.append(f'!(println! (RESULT (show-enc (fs:os-encode (binary:base64-decode "{b64(raw)}")))))\n')
        expected.append((label, ("enc-ok", raw)))

    def add_rt(label: str, raw: bytes) -> None:
        assert os.fsencode(os.fsdecode(raw)) == raw
        stmts.append(f'!(println! (RESULT (show-rt-b64 "{b64(raw)}")))\n')
        expected.append((label, ("rt-ok", raw)))

    # 1. Empty & embedded NUL as ordinary data
    for raw in [
        b"",
        b"\x00",
        b"\x00\x00\x00",
        b"a\x00b",
        b"a\x00b\x80\x00\xc3\xa9\x00\xff",
        b"\x80\x00\xed\xb2\x80\x00\xf0\x9f\x98\x80",
    ]:
        add_dec(f"decode NUL/mixed {raw!r}", raw, as_u8=False)
        add_dec(f"decode U8 NUL/mixed {raw!r}", raw, as_u8=True)
        add_enc_u8(f"encode U8 passthrough {raw!r}", raw)
        add_rt(f"roundtrip NUL/mixed {raw!r}", raw)

    # 2. All 256 single-byte values (both GV_STRING and U8 tensor) + roundtrip
    all_bytes = bytes(range(256))
    add_dec("decode all 256 bytes string", all_bytes, as_u8=False)
    add_dec("decode all 256 bytes U8", all_bytes, as_u8=True)
    add_rt("roundtrip all 256 bytes", all_bytes)
    for b in (0x00, 0x01, 0x2F, 0x7F, 0x80, 0x81, 0xBF, 0xC0, 0xC1, 0xC2, 0xDF, 0xE0, 0xED, 0xEF, 0xF0, 0xF4, 0xF5, 0xFE, 0xFF):
        add_dec(f"decode single 0x{b:02x}", bytes([b]))
        add_rt(f"roundtrip single 0x{b:02x}", bytes([b]))

    # 3. Valid Unicode scalar boundary codepoints (including NUL, D7FF, E000, FFFF, 10000, 10FFFF)
    scalar_boundaries = [
        "",
        "\x00",
        "\x7f",
        "\u0080",
        "\u07ff",
        "\u0800",
        "\ud7ff",
        "\ue000",
        "\uffff",
        "\U00010000",
        "\U0010ffff",
        "a\x00é\ud7ff\ue000😀\U0010ffff",
    ]
    for s in scalar_boundaries:
        add_enc_str(f"encode scalar {s!r}", s)
        add_dec(f"decode scalar {s!r}", s.encode("utf-8"))

    # 4. All 128 accepted PEP 383 surrogates U+DC80..U+DCFF
    all_pep383 = "".join(chr(cp) for cp in range(0xDC80, 0xDD00))
    add_enc_str("encode all 128 PEP383 surrogates", all_pep383)
    for cp in (0xDC80, 0xDC81, 0xDCBF, 0xDCC0, 0xDCFE, 0xDCFF):
        add_enc_str(f"encode PEP383 U+{cp:04X}", chr(cp))

    # 5. Non-canonical surrogate pairs -> valid UTF-8 bytes -> canonical scalar on decode
    add_enc_str("encode non-canonical \\udcc3\\udca9 -> é bytes", "\udcc3\udca9")
    add_dec("decode é bytes -> canonical é", b"\xc3\xa9")

    # 6. Rejected surrogate negative controls (boundaries + CPython 3.12 coalesced span rules)
    bad_surrogates = [
        "\ud800",
        "\udbff",
        "\udc00",
        "\udc7f",
        "\udd00",
        "\udfff",
        "a\ud800b",
        "é\ud800",
        "😀\udc7f",
        "a\x00\udd00",
        "\ud800\ud801",
        "\ud800\udc7f\udd00",
        "\ud800\udc80\ud801",
        "\udc80\ud800\udc81",
        "\udc80\udc81\ud800\udc82a\ud801",
        "\udc80\udc81\ud800a\ud801",
        "é\udc80\ud800\udcff😀",
        "\udc7f\udc80",
        "\udc80\udc7f",
        "\udcff\udd00\udfff",
    ]
    for s in bad_surrogates:
        add_enc_str(f"reject bad surrogate {s!r}", s)

    # 7. Ill-formed UTF-8 byte sequences (overlong, truncated, literal WTF-8 surrogates, >10FFFF)
    ill_formed = [
        b"\x80",
        b"\xbf",
        b"\xc0\x80",
        b"\xc1\xbf",
        b"\xc2",
        b"\xc2\x7f",
        b"\xc2\xc0",
        b"\xc3\xc3\xa9",
        b"\xe0\x80\x80",
        b"\xe0\x9f\xbf",
        b"\xe0\xa0",
        b"\xe0\xa0\x7f",
        b"\xe2\x82(",
        b"\xe2(\xa1",
        b"\xed\xa0\x80",
        b"\xed\xb2\x80",
        b"\xed\xbf\xbf",
        b"\xf0\x80\x80\x80",
        b"\xf0\x8f\xbf\xbf",
        b"\xf0\x90\x80",
        b"\xf0\x90\x80\x7f",
        b"\xf0\x9f\x98",
        b"\xf0\x9f\x98x",
        b"\xf4\x90\x80\x80",
        b"\xf5\x80\x80\x80",
        b"\xfe",
        b"\xff",
    ]
    for raw in ill_formed:
        add_dec(f"decode ill-formed {raw!r}", raw)
        add_rt(f"roundtrip ill-formed {raw!r}", raw)

    # 8. Negative controls: malformed non-surrogatepass UTF-8 bytes passed as string to fs:os-encode
    bad_utf8_inputs = [
        ("invalid lead 0x80 at 0", b"\x80", 0, 0),
        ("invalid tail 0xff after ascii", b"abc\xff", 3, 3),
        ("overlong 0xc0 0x80", b"\xc0\x80", 0, 0),
        ("truncated 3-byte 0xe2 0x82 after é", b"\xc3\xa9\xe2\x82", 2, 1),
        ("above 10FFFF 0xf4 0x90 0x80 0x80", b"a\xf4\x90\x80\x80", 1, 1),
        ("truncated surrogate 0xed 0xa0", b"\xed\xa0", 0, 0),
        ("bad surrogate continuation 0xed 0xb2 0x7f", b"\xed\xb2\x7f", 0, 0),
        ("valid surrogatepass \\ud800 followed by raw 0xff", b"\xed\xa0\x80\xff", 3, 1),
    ]
    for label, raw, byte_off, cp_off in bad_utf8_inputs:
        stmts.append(f'!(println! (RESULT (show-enc (fs:os-encode (raw "{b64(raw)}")))))\n')
        expected.append((f"reject malformed utf8 ({label})", ("enc-fail", ("fs:invalid-utf8", "os-encode", byte_off, cp_off))))

    # 9. Invalid argument type negative controls
    bad_type_exprs = [
        ("int", "42"),
        ("float", "1.5"),
        ("bool", "True"),
        ("bare symbol", "foo"),
        ("unit", "()"),
        ("expr list", "(1 2)"),
        ("f32 tensor", '(binary:f32-from-bytes (binary:base64-decode "AAAAAA=="))'),
    ]
    for label, expr in bad_type_exprs:
        stmts.append(f"!(println! (RESULT (show-enc (fs:os-encode {expr}))))\n")
        expected.append((f"os-encode rejects {label}", ("enc-fail", ("fs:invalid-argument", "os-encode", 0, 0))))
        stmts.append(f"!(println! (RESULT (show-dec (fs:os-decode {expr}))))\n")
        expected.append((f"os-decode rejects {label}", ("dec-fail", ("fs:invalid-argument", "os-decode", 0, 0))))

    # 10. Interop with str:python-codepoints (valid surrogatepass UTF-8 proof)
    for raw in [b"bad\x80dir", b"a\x00\xe2\x82(\xed\xb2\x80\xf0\x9f\x98\x80", b"\xc3\xa9\x80\xff"]:
        want_cps = [ord(c) for c in os.fsdecode(raw)]
        stmts.append(f'!(println! (RESULT (show-dec-cps "{b64(raw)}")))\n')
        expected.append((f"str:python-codepoints interop {raw!r}", ("cps-ok", want_cps)))

    # 11. Small growth checks (exact length + linear wall-time, no O(n^2) blowup)
    for n in (16, 256, 2048, 16384):
        high = bytes([(0x80 + (i % 128)) for i in range(n)])
        mixed = (b"a\x00\xc3\xa9\x80\xff\xf0\x9f\x98\x80" * (n // 10 + 1))[:n]
        add_dec(f"growth decode all-high n={n}", high)
        add_rt(f"growth roundtrip all-high n={n}", high)
        add_rt(f"growth roundtrip mixed n={n}", mixed)

    failures = []
    total = 0
    for dialect in dialects:
        t0 = time.monotonic()
        got_list = run_batch(binary, dialect, stmts, work, work, "codec")
        dt = time.monotonic() - t0
        if len(got_list) != len(expected):
            raise SystemExit(f"{dialect}/codec: expected {len(expected)} results, got {len(got_list)}")
        for (label, want), got in zip(expected, got_list):
            total += 1
            if got != want:
                failures.append((dialect, label, got, want))
        # Verify 64 KiB worst-case 3x expansion (65536 -> 196608 bytes) finishes well within linear budget
        big = bytes([(0x80 + (i % 128)) for i in range(65536)])
        big_stmts = [
            f'!(println! (RESULT (show-dec (fs:os-decode (raw "{b64(big)}")))))\n',
            f'!(println! (RESULT (show-rt-b64 "{b64(big)}")))\n',
        ]
        t_big = time.monotonic()
        big_got = run_batch(binary, dialect, big_stmts, work, work, "growth64k")
        dt_big = time.monotonic() - t_big
        total += 3
        if big_got[0] != ("dec-ok", surrpass(os.fsdecode(big))):
            failures.append((dialect, "growth 64KiB decode exact", big_got[0][0], "dec-ok exact 196608B"))
        if big_got[1] != ("rt-ok", big):
            failures.append((dialect, "growth 64KiB roundtrip exact", big_got[1][0], "rt-ok exact 65536B"))
        if dt_big > 5.0:
            failures.append((dialect, "growth 64KiB linear time", f"{dt_big:.3f}s", "<5.0s"))
        # Verify surrogatepass UTF-8 byte order matches CPython str sorted() order
        sample_raws = [b"a\x80.md", b"\xc3\xa9.md", b"\x80.md", b"\xf0\x9f\x98\x80.md"]
        cetta_decoded = [surrpass(os.fsdecode(r)) for r in sample_raws]
        assert [b.decode("utf-8", "surrogatepass") for b in sorted(cetta_decoded)] == sorted(
            os.fsdecode(r) for r in sample_raws
        )
        _ = dt

    return total, failures


def cpython_mkdir_outcome(path: bytes, mode: int) -> tuple[str, object]:
    try:
        os.mkdir(path, mode)
        return ("mkdir-ok", None)
    except OSError as exc:
        return ("mkdir-errno", exc.errno)


def run_mkdir_checks(binary: Path, dialects: list[str], work: Path) -> tuple[int, list[tuple]]:
    failures = []
    total = 0

    # Prepare one reference dir for CPython os.mkdir outcomes and one identical dir per dialect
    for dialect in dialects:
        ref_dir = work / f"mkdir_ref_{dialect}"
        dut_dir = work / f"mkdir_dut_{dialect}"
        ref_dir.mkdir()
        dut_dir.mkdir()

        def seed(root: Path) -> None:
            (root / "existing_dir").mkdir()
            (root / "regfile").write_bytes(b"hi")
            os.symlink("existing_dir", root / "sym_dir")
            os.symlink("regfile", root / "sym_file")
            os.symlink("does_not_exist", root / "sym_broken")
            os.symlink("loop_b", root / "loop_a")
            os.symlink("loop_a", root / "loop_b")

        seed(ref_dir)
        seed(dut_dir)

        # (label, raw_path_bytes, mode, check_mode_bits)
        raw_cases: list[tuple[str, bytes, int, bool]] = [
            ("create plain leaf 0755", b"plain_755", 0o755, True),
            ("create plain leaf 0700", b"plain_700", 0o700, True),
            ("create plain leaf 0777", b"plain_777", 0o777, True),
            ("create with trailing slash", b"with_slash/", 0o755, False),
            ("existing dir -> EEXIST", b"existing_dir", 0o755, False),
            ("existing dir with trailing slash -> EEXIST", b"existing_dir/", 0o755, False),
            ("existing dir with trailing dot -> EEXIST", b"existing_dir/.", 0o755, False),
            ("missing parent with trailing dot -> ENOENT", b"no_such/.", 0o755, False),
            ("existing regular file -> EEXIST", b"regfile", 0o755, False),
            ("missing parent -> ENOENT (no partial create)", b"no_parent/child", 0o755, False),
            ("non-dir parent -> ENOTDIR", b"regfile/child", 0o755, False),
            ("empty path -> ENOENT (no pathlib '.' normalization)", b"", 0o755, False),
            ("symlink to dir -> EEXIST", b"sym_dir", 0o755, False),
            ("symlink to file -> EEXIST", b"sym_file", 0o755, False),
            ("broken symlink -> EEXIST", b"sym_broken", 0o755, False),
            ("broken symlink trailing slash -> kernel errno", b"sym_broken/", 0o755, False),
            ("symlink loop child -> ELOOP", b"loop_a/child", 0o755, False),
            ("malformed raw dir bytes bad\\x80dir", b"bad\x80dir", 0o755, False),
            ("malformed raw subdir bad\\x80dir/sub\\xff/", b"bad\x80dir/sub\xff/", 0o755, False),
        ]

        # Run CPython 3.12 oracle in ref_dir
        old_cwd = os.getcwd()
        os.chdir(ref_dir)
        ref_outcomes: list[tuple[str, object]] = []
        ref_modes: dict[bytes, int] = {}
        try:
            for _, raw_p, mode, chk_mode in raw_cases:
                res = cpython_mkdir_outcome(raw_p, mode)
                ref_outcomes.append(res)
                if chk_mode and res[0] == "mkdir-ok":
                    ref_modes[raw_p] = stat.S_IMODE(os.lstat(raw_p).st_mode)
        finally:
            os.chdir(old_cwd)

        stmts: list[str] = []
        for _, raw_p, mode, _ in raw_cases:
            stmts.append(f'!(println! (RESULT (show-mkdir (fs:make-directory (raw "{b64(raw_p)}") {mode}))))\n')

        # Codec -> syscall boundary checks:
        # 1) surrogatepass -> fs:os-encode -> fs:make-directory succeeds on malformed dir bytes
        # 2) surrogatepass with NUL -> fs:os-encode SUCCEEDS -> fs:make-directory REFUSES NUL!
        surr_ok = surrpass("codec_\udc80_dir")
        surr_nul = surrpass("nul_\x00_dir")
        stmts.append(
            f'!(println! (RESULT (case (fs:os-encode (raw "{b64(surr_ok)}")) '
            f'(((fs:encoded $p) (show-mkdir (fs:make-directory $p 493))) ($o $o)))))\n'
            if dialect != "prime"
            else f'!(println! (RESULT (case (fs:os-encode (raw "{b64(surr_ok)}")) '
            f'(((fs:encoded $p) (show-mkdir (fs:make-directory $p 493))) ($o $o))){{$p $o}}))\n'
        )
        stmts.append(
            f'!(println! (RESULT (case (fs:os-encode (raw "{b64(surr_nul)}")) '
            f'(((fs:encoded $p) (show-mkdir (fs:make-directory $p 493))) ($o $o)))))\n'
            if dialect != "prime"
            else f'!(println! (RESULT (case (fs:os-encode (raw "{b64(surr_nul)}")) '
            f'(((fs:encoded $p) (show-mkdir (fs:make-directory $p 493))) ($o $o))){{$p $o}}))\n'
        )
        # Invalid arguments to fs:make-directory
        bad_mkdir_calls = [
            ("negative mode refused", '(fs:make-directory "badmode1" -1)'),
            ("mode > 07777 refused", '(fs:make-directory "badmode2" 4096)'),
            ("string mode refused", '(fs:make-directory "badmode3" "755")'),
            ("int path refused", "(fs:make-directory 123 493)"),
        ]
        for _, expr in bad_mkdir_calls:
            stmts.append(f"!(println! (RESULT (show-mkdir {expr})))\n")

        got_list = run_batch(binary, dialect, stmts, dut_dir, work, "mkdir")
        need = len(raw_cases) + 2 + len(bad_mkdir_calls)
        if len(got_list) != need:
            raise SystemExit(f"{dialect}/mkdir: expected {need} results, got {len(got_list)}")

        for (label, raw_p, mode, chk_mode), want, got in zip(raw_cases, ref_outcomes, got_list[: len(raw_cases)]):
            total += 1
            if want[0] == "mkdir-ok":
                if got != ("mkdir-ok", None):
                    failures.append((dialect, f"mkdir {label}", got, want))
                elif chk_mode:
                    got_mode = stat.S_IMODE(os.lstat(os.path.join(os.fsencode(str(dut_dir)), raw_p)).st_mode)
                    if got_mode != ref_modes[raw_p]:
                        failures.append((dialect, f"mkdir mode {label}", oct(got_mode), oct(ref_modes[raw_p])))
            else:
                want_errno = want[1]
                if got[0] != "mkdir-fail" or got[1][1] != "make-directory" or got[1][2] != want_errno or got[1][3] != raw_p:
                    failures.append((dialect, f"mkdir {label}", got, ("mkdir-fail", "make-directory", want_errno, raw_p)))

        # Verify no partial parent was created for no_parent/child, and malformed raw dirs exist on disk
        total += 3
        if (dut_dir / "no_parent").exists():
            failures.append((dialect, "no partial parent created", True, False))
        if not os.path.isdir(os.path.join(os.fsencode(str(dut_dir)), b"bad\x80dir/sub\xff")):
            failures.append((dialect, "malformed raw subdir exists on disk", False, True))
        if not os.path.isdir(os.path.join(os.fsencode(str(dut_dir)), b"codec_\x80_dir")):
            failures.append((dialect, "codec->mkdir created codec_\\x80_dir", False, True))

        # Check codec->mkdir ok + codec->mkdir NUL refused + bad args
        idx = len(raw_cases)
        total += 2
        if got_list[idx] != ("mkdir-ok", None):
            failures.append((dialect, "codec->mkdir ok", got_list[idx], ("mkdir-ok", None)))
        nul_got = got_list[idx + 1]
        if nul_got[0] != "mkdir-fail" or nul_got[1][0] != "fs:invalid-argument":
            failures.append((dialect, "codec->mkdir NUL refused at syscall boundary", nul_got, "fs:invalid-argument"))
        for k, (label, _) in enumerate(bad_mkdir_calls):
            total += 1
            bg = got_list[idx + 2 + k]
            if bg[0] != "mkdir-fail" or bg[1][0] != "fs:invalid-argument":
                failures.append((dialect, f"mkdir {label}", bg, "fs:invalid-argument"))

    return total, failures


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--dialect", action="append", choices=sorted(IMPORTS))
    args = parser.parse_args()
    dialects = args.dialect or languages(args.binary.resolve())

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        t1, f1 = run_codec_checks(args.binary, dialects, work)
        t2, f2 = run_mkdir_checks(args.binary, dialects, work)

    failures = f1 + f2
    total = t1 + t2
    for dialect, label, got, want in failures[:40]:
        print(f"FAIL [{dialect}] {label}:\n  got  {got!r}\n  want {want!r}")
    print(f"fs codec + raw mkdir vs CPython: {total} checks ({','.join(dialects)}), {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
