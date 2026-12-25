#!/usr/bin/env python3
"""Verify owned incremental SHA-256 in lib/crypto across PeTTa, HE, and Prime."""

import argparse
import base64
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from engine_features import languages

IMPORTS = {
    "petta": (
        "!(import! &self (library crypto))\n"
        "!(import! &self (library fs))\n"
        "!(import! &self (library str))\n"
        "!(import! &self (library binary))\n"
        "!(import! &self (library host_io))\n"
    ),
    "he": (
        "!(import! &self crypto)\n"
        "!(import! &self fs)\n"
        "!(import! &self str)\n"
        "!(import! &self binary)\n"
        "!(import! &self host_io)\n"
    ),
    "prime": (
        "!(import! &self crypto)\n"
        "!(import! &self fs)\n"
        "!(import! &self str)\n"
        "!(import! &self binary)\n"
        "!(import! &self host_io)\n"
    ),
}


def lit(text: str) -> str:
    return json.dumps(text)


def normalize(text: str) -> str:
    m = re.match(r"^\(crypto:failed (\S+) ", text)
    if m:
        return "failed:" + m.group(1)
    if text in ("True", "true", "False", "false"):
        return text.lower()
    if len(text) >= 2 and text[0] == '"' and text[-1] == '"':
        try:
            return json.loads(text)
        except ValueError:
            return text
    return text


def seq(steps: list[tuple[str | None, str]]) -> str:
    """Build nested lets with fresh ignored variable names (safe in HE, PeTTa, and Prime)."""
    out = "()"
    for idx in range(len(steps) - 1, -1, -1):
        name, expr = steps[idx]
        var = name if name is not None else f"$_s{idx}"
        out = f"(let {var} {expr}\n  {out})"
    return "!" + out + "\n"


def emit(expr: str) -> tuple[None, str]:
    return (None, f"(println! (RESULT {expr}))")


def run_metta(binary: Path, dialect: str, body: str, work: Path, tag: str) -> list[str]:
    program = work / f"sha256_{dialect}_{tag}.metta"
    program.write_text(IMPORTS[dialect] + body, encoding="utf-8")
    proc = subprocess.run(
        [str(binary.resolve()), "--lang", dialect, str(program)],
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
            out.append(normalize(line[len("(RESULT ") : -1]))
    return out


def build_program(bin_file: Path, raw_sample: bytes, big_file: Path) -> tuple[str, list[tuple[str, str]]]:
    raw_b64 = base64.b64encode(raw_sample).decode("ascii")
    raw_digest_b64 = base64.b64encode(hashlib.sha256(raw_sample).digest()).decode("ascii")
    raw_hex = hashlib.sha256(raw_sample).hexdigest()
    slice_sub = raw_sample[3 : 3 + 19]
    slice_hex = hashlib.sha256(slice_sub).hexdigest()
    empty_hex = hashlib.sha256(b"").hexdigest()
    empty_digest_b64 = base64.b64encode(hashlib.sha256(b"").digest()).decode("ascii")
    foo_hex = hashlib.sha256(b"foo").hexdigest()
    foo_digest_b64 = base64.b64encode(hashlib.sha256(b"foo").digest()).decode("ascii")
    foobar_hex = hashlib.sha256(b"foobar").hexdigest()
    foobarbaz_hex = hashlib.sha256(b"foobarbaz").hexdigest()
    abc_hex = hashlib.sha256(b"abc").hexdigest()
    fips448 = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
    fips448_hex = hashlib.sha256(fips448).hexdigest()
    big_bytes = big_file.read_bytes()
    big_hex = hashlib.sha256(big_bytes).hexdigest()
    big_digest_b64 = base64.b64encode(hashlib.sha256(big_bytes).digest()).decode("ascii")
    pa_hex = hashlib.sha256(b"prefix-A").hexdigest()
    pb_hex = hashlib.sha256(b"prefix-B").hexdigest()
    pbc_hex = hashlib.sha256(b"prefix-B-tail").hexdigest()
    zeros6_hex = hashlib.sha256(b"\x00" * 6).hexdigest()

    helpers = """
(= (stream-file-into $reader $hasher $chunk-size)
   (case (fs:read-chunk $reader $chunk-size)
     (((fs:chunk $bytes $_off)
       (let $_u (crypto:sha256-update $hasher $bytes)
         (stream-file-into $reader $hasher $chunk-size)))
      ((fs:end $_off) True)
      ($other $other))))

(= (digest-b64 $h)
   (binary:base64-encode (binary:raw-bytes (crypto:sha256-digest $h))))
"""

    blocks = [
        # 1. Non-consuming snapshot lifecycle & empty/block-boundary updates
        seq([
            ("$h", "(crypto:sha256-new)"),
            emit("(crypto:sha256-hexdigest $h)"),
            emit("(str:byte-length (crypto:sha256-digest $h))"),
            emit("(digest-b64 $h)"),
            emit('(crypto:sha256-update $h "")'),
            emit("(crypto:sha256-hexdigest $h)"),
            emit('(crypto:sha256-update $h "foo")'),
            emit("(crypto:sha256-hexdigest $h)"),
            emit("(digest-b64 $h)"),
            emit("(crypto:sha256-hexdigest $h)"),
            emit('(crypto:sha256-update $h "bar")'),
            emit("(crypto:sha256-hexdigest $h)"),
            emit('(crypto:sha256-update $h "")'),
            emit('(crypto:sha256-update $h "baz")'),
            emit("(crypto:sha256-hexdigest $h)"),
            emit("(crypto:sha256-close $h)"),
        ]),
        # 2. FIPS 180-4 multi-chunk splits ("abc" and 56-byte boundary)
        seq([
            ("$h1", "(crypto:sha256-new)"),
            (None, '(crypto:sha256-update $h1 "a")'),
            (None, '(crypto:sha256-update $h1 "b")'),
            (None, '(crypto:sha256-update $h1 "c")'),
            emit("(crypto:sha256-hexdigest $h1)"),
            (None, "(crypto:sha256-close $h1)"),
        ]),
        seq([
            ("$h2", "(crypto:sha256-new)"),
            (None, '(crypto:sha256-update $h2 "abcdbcdecdefdefgefghfghighij")'),
            (None, '(crypto:sha256-update $h2 "hijkijkljklmklmnlmnomnopnopq")'),
            emit("(crypto:sha256-hexdigest $h2)"),
            (None, "(crypto:sha256-close $h2)"),
        ]),
        # 3. Exact raw-byte carriers: U8 tensor, raw byte-string, fixed host-buffer, and slices
        seq([
            ("$u8", f"(binary:base64-decode {lit(raw_b64)})"),
            ("$raw", "(binary:from-raw-bytes $u8)"),
            ("$buf", f"(buffer:new-zeros {len(raw_sample)})"),
            (None, "(buffer:write-bytes $buf 0 $u8)"),
            ("$zero-buf", "(buffer:new-zeros 0)"),
            ("$ht", "(crypto:sha256-new)"),
            (None, "(crypto:sha256-update $ht $u8)"),
            emit("(crypto:sha256-hexdigest $ht)"),
            emit("(digest-b64 $ht)"),
            ("$hs", "(crypto:sha256-new)"),
            (None, "(crypto:sha256-update $hs $raw)"),
            emit("(crypto:sha256-hexdigest $hs)"),
            emit("(crypto:compare-digest (crypto:sha256-digest $ht) (crypto:sha256-digest $hs))"),
            ("$hb", "(crypto:sha256-new)"),
            (None, "(crypto:sha256-update $hb $zero-buf)"),
            (None, "(crypto:sha256-update $hb $buf)"),
            emit("(crypto:sha256-hexdigest $hb)"),
            ("$hs1", "(crypto:sha256-new)"),
            (None, "(crypto:sha256-update-slice $hs1 $raw 3 19)"),
            emit("(crypto:sha256-hexdigest $hs1)"),
            ("$hs2", "(crypto:sha256-new)"),
            (None, "(crypto:sha256-update-slice $hs2 $u8 3 19)"),
            emit("(crypto:sha256-hexdigest $hs2)"),
            ("$hs3", "(crypto:sha256-new)"),
            (None, "(crypto:sha256-update-slice $hs3 $buf 3 19)"),
            (None, f"(crypto:sha256-update-slice $hs3 $buf {len(raw_sample)} 0)"),
            emit("(crypto:sha256-hexdigest $hs3)"),
            ("$hz", "(crypto:sha256-new)"),
            ("$z6", "(buffer:new-zeros 6)"),
            (None, "(crypto:sha256-update $hz $z6)"),
            emit("(crypto:sha256-hexdigest $hz)"),
            (None, "(host:close $z6)"),
            (None, "(host:close $zero-buf)"),
            (None, "(host:close $buf)"),
            (None, "(crypto:sha256-close $ht)"),
            (None, "(crypto:sha256-close $hs)"),
            (None, "(crypto:sha256-close $hb)"),
            (None, "(crypto:sha256-close $hs1)"),
            (None, "(crypto:sha256-close $hs2)"),
            (None, "(crypto:sha256-close $hs3)"),
            (None, "(crypto:sha256-close $hz)"),
        ]),
        # 4. Streaming binary files via fs:open-read + fs:read-chunk
        seq([
            ("$r1", f"(fs:open-read {lit(str(bin_file))})"),
            ("$hf1", "(crypto:sha256-new)"),
            (None, "(stream-file-into $r1 $hf1 17)"),
            (None, "(fs:close $r1)"),
            emit("(crypto:sha256-hexdigest $hf1)"),
            (None, "(crypto:sha256-close $hf1)"),
        ]),
        seq([
            ("$r2", f"(fs:open-read {lit(str(big_file))})"),
            ("$hf2", "(crypto:sha256-new)"),
            (None, "(stream-file-into $r2 $hf2 8192)"),
            (None, "(fs:close $r2)"),
            emit("(crypto:sha256-hexdigest $hf2)"),
            emit("(digest-b64 $hf2)"),
            (None, "(crypto:sha256-close $hf2)"),
        ]),
        # 5. Copy independence, alias-close invalidation, and interleaved multi-hasher
        seq([
            ("$c1", "(crypto:sha256-new)"),
            (None, '(crypto:sha256-update $c1 "prefix-")'),
            ("$c2", "(crypto:sha256-copy $c1)"),
            ("$c1-alias", "$c1"),
            (None, '(crypto:sha256-update $c1 "A")'),
            (None, '(crypto:sha256-update $c2 "B")'),
            emit("(crypto:sha256-hexdigest $c1)"),
            emit("(crypto:sha256-hexdigest $c2)"),
            (None, "(crypto:sha256-close $c1)"),
            (None, '(crypto:sha256-update $c2 "-tail")'),
            emit("(crypto:sha256-hexdigest $c2)"),
            emit("(crypto:sha256-hexdigest $c1)"),
            emit("(crypto:sha256-hexdigest $c1-alias)"),
            emit("(crypto:sha256-digest $c1)"),
            emit('(crypto:sha256-update $c1 "x")'),
            emit("(crypto:sha256-copy $c1)"),
            emit("(crypto:sha256-close $c1)"),
            emit("(crypto:sha256-close $c1-alias)"),
            (None, "(crypto:sha256-close $c2)"),
        ]),
        # 5b. Large (>5000B) U8 tensor and fixed-buffer slice + fs:sha256-file cross-check
        seq([
            ("$rf", f"(fs:open-read {lit(str(big_file))})"),
            ("$chunk5000", "(fs:read-chunk $rf 5000)"),
            (None, "(fs:close $rf)"),
            ("$big-str", "(case $chunk5000 (((fs:chunk $b $_o) $b) ($x $x)))"),
            ("$big-u8", "(binary:raw-bytes $big-str)"),
            ("$big-buf", "(buffer:new-zeros 5000)"),
            (None, "(buffer:write-bytes $big-buf 0 $big-u8)"),
            ("$hu", "(crypto:sha256-new)"),
            (None, "(crypto:sha256-update $hu $big-u8)"),
            ("$hb2", "(crypto:sha256-new)"),
            (None, "(crypto:sha256-update-slice $hb2 $big-buf 0 1234)"),
            (None, "(crypto:sha256-update-slice $hb2 $big-buf 1234 3766)"),
            emit("(crypto:sha256-hexdigest $hu)"),
            emit("(crypto:sha256-hexdigest $hb2)"),
            ("$fsh", f"(fs:sha256-file {lit(str(big_file))})"),
            emit("(case $fsh (((fs:hashed-v1 $d $_m) $d) ($x $x)))"),
            (None, "(host:close $big-buf)"),
            (None, "(crypto:sha256-close $hu)"),
            (None, "(crypto:sha256-close $hb2)"),
        ]),
        # 6. Ownership / forged handles / invalid inputs / range errors (live state preserved!)
        seq([
            ("$live", "(crypto:sha256-new)"),
            (None, '(crypto:sha256-update $live "a")'),
            ("$gap", '(buffer:new 16 "bytes")'),
            ("$f32", '(binary:from-f32-le (binary:raw-bytes "ABCD"))'),
            ("$closed-buf", "(buffer:new-zeros 4)"),
            (None, "(host:close $closed-buf)"),
            emit("(crypto:sha256-close (NativeHandle crypto-sha256 1))"),
            emit("(crypto:sha256-hexdigest (NativeHandle crypto-sha256 1))"),
            emit('(crypto:sha256-update (NativeHandle crypto-sha256 999999) "x")'),
            emit("(crypto:sha256-hexdigest $gap)"),
            emit("(crypto:sha256-update $live $live)"),
            emit("(crypto:sha256-update $live bare-symbol)"),
            emit("(crypto:sha256-update $live 42)"),
            emit("(crypto:sha256-update $live $f32)"),
            emit("(crypto:sha256-update $live $gap)"),
            emit("(crypto:sha256-update $live $closed-buf)"),
            emit('(crypto:sha256-update-slice $live "bc" -1 1)'),
            emit('(crypto:sha256-update-slice $live "bc" 0 -1)'),
            emit('(crypto:sha256-update-slice $live "bc" 3 0)'),
            emit('(crypto:sha256-update-slice $live "bc" 1 2)'),
            emit('(crypto:sha256-update-slice $live "bc" 9223372036854775807 2)'),
            emit('(crypto:sha256-update-slice $live "bc" 18446744073709551616 0)'),
            ("$u8s", '(binary:raw-bytes "bc")'),
            ("$b2", "(buffer:new-zeros 2)"),
            emit("(crypto:sha256-update-slice $live $u8s 1 2)"),
            emit("(crypto:sha256-update-slice $live $b2 1 2)"),
            (None, "(host:close $b2)"),
            (None, '(crypto:sha256-update $live "bc")'),
            emit("(crypto:sha256-hexdigest $live)"),
            (None, "(host:close $gap)"),
            ("$_unclosed", "(crypto:sha256-new)"),
            (None, "(crypto:sha256-close $live)"),
        ]),
    ]

    expected = [
        ("empty hexdigest", empty_hex),
        ("empty digest byte-length", "32"),
        ("empty digest raw", empty_digest_b64),
        ("update empty", "true"),
        ("still empty hexdigest", empty_hex),
        ("update foo", "true"),
        ("foo hexdigest", foo_hex),
        ("foo digest raw", foo_digest_b64),
        ("foo hexdigest repeat (non-consuming)", foo_hex),
        ("update bar", "true"),
        ("foobar hexdigest", foobar_hex),
        ("update empty after data", "true"),
        ("update baz", "true"),
        ("foobarbaz hexdigest", foobarbaz_hex),
        ("close live handle", "true"),
        ("abc chunked", abc_hex),
        ("fips 56-byte boundary chunked", fips448_hex),
        ("raw sample via U8 tensor hex", raw_hex),
        ("raw sample via U8 tensor digest", raw_digest_b64),
        ("raw sample via raw string hex", raw_hex),
        ("compare-digest U8 vs raw string", "true"),
        ("raw sample via fixed buffer + zero-len buffer", raw_hex),
        ("slice raw string", slice_hex),
        ("slice U8 tensor", slice_hex),
        ("slice fixed buffer + empty tail slice", slice_hex),
        ("zero-filled 6-byte buffer", zeros6_hex),
        ("stream 256-byte binary file in 17-byte chunks", raw_hex),
        ("stream 70KiB binary file in 8192-byte chunks hex", big_hex),
        ("stream 70KiB binary file in 8192-byte chunks digest", big_digest_b64),
        ("copy c1 prefix-A", pa_hex),
        ("copy c2 prefix-B", pb_hex),
        ("copy c2 continues after c1 closed", pbc_hex),
        ("use-after-close hexdigest", "failed:crypto:invalid-handle"),
        ("alias invalidated after close", "failed:crypto:invalid-handle"),
        ("use-after-close digest", "failed:crypto:invalid-handle"),
        ("use-after-close update", "failed:crypto:invalid-handle"),
        ("use-after-close copy", "failed:crypto:invalid-handle"),
        ("double-close", "failed:crypto:invalid-handle"),
        ("alias double-close", "failed:crypto:invalid-handle"),
        ("5000B U8 tensor hash", hashlib.sha256(big_bytes[:5000]).hexdigest()),
        ("5000B fixed buffer split slice hash", hashlib.sha256(big_bytes[:5000]).hexdigest()),
        ("fs:sha256-file cross-check", big_hex),
        ("forged handle close refused", "failed:crypto:invalid-handle"),
        ("forged handle hexdigest refused", "failed:crypto:invalid-handle"),
        ("forged handle update refused", "failed:crypto:invalid-handle"),
        ("wrong handle kind refused", "failed:crypto:invalid-handle"),
        ("self-handle as bytes refused", "failed:crypto:invalid-argument"),
        ("bare symbol refused", "failed:crypto:invalid-argument"),
        ("int refused", "failed:crypto:invalid-argument"),
        ("f32 tensor refused", "failed:crypto:invalid-argument"),
        ("non-fixed gap buffer refused", "failed:crypto:invalid-argument"),
        ("closed buffer refused", "failed:crypto:invalid-argument"),
        ("slice negative offset refused", "failed:crypto:invalid-argument"),
        ("slice negative len refused", "failed:crypto:invalid-argument"),
        ("slice offset past end refused", "failed:crypto:out-of-range"),
        ("slice offset+len past end refused", "failed:crypto:out-of-range"),
        ("slice overflow offset+len refused", "failed:crypto:out-of-range"),
        ("slice bigint > size_t offset refused", "failed:crypto:invalid-argument"),
        ("slice U8 tensor out-of-range refused", "failed:crypto:out-of-range"),
        ("slice fixed buffer out-of-range refused", "failed:crypto:out-of-range"),
        ("live hasher intact after all refused calls", abc_hex),
    ]
    return helpers + "\n".join(blocks), expected


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--dialect", action="append", choices=sorted(IMPORTS))
    args = parser.parse_args()

    raw_sample = bytes(range(256)) + b"\x00\xff\x80\xfe\x00\x01\x7f"
    big_payload = (raw_sample * 270) + b"\x00tail\xff\xfe"

    failures = []
    total = 0
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        bin_file = work / "all_bytes.bin"
        bin_file.write_bytes(raw_sample)
        big_file = work / "big_binary.bin"
        big_file.write_bytes(big_payload)

        code, expected = build_program(bin_file, raw_sample, big_file)
        for dialect in args.dialect or languages(args.binary.resolve()):
            got_list = run_metta(args.binary, dialect, code, work, "stream")
            if len(got_list) != len(expected):
                raise SystemExit(
                    f"{dialect}: expected {len(expected)} results, got {len(got_list)}\n{got_list}"
                )
            for (name, want), got in zip(expected, got_list):
                total += 1
                if got != want:
                    failures.append((dialect, name, got, want))

    for dialect, name, got, want in failures[:40]:
        print(f"FAIL [{dialect}] {name}:\n  got  {got!r}\n  want {want!r}")
    print(f"crypto sha256 stream: {total} checks, {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
