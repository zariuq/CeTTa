#!/usr/bin/env python3
"""Verify owned incremental MD5 (RFC 1321) in lib/crypto across PeTTa, HE, and Prime."""

from __future__ import annotations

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

RFC1321_VECTORS = [
    (b"", "d41d8cd98f00b204e9800998ecf8427e"),
    (b"a", "0cc175b9c0f1b6a831c399e269772661"),
    (b"abc", "900150983cd24fb0d6963f7d28e17f72"),
    (b"message digest", "f96b697d7cb7938d525a2f31aaf161d0"),
    (b"abcdefghijklmnopqrstuvwxyz", "c3fcd3d76192e4007dfb496cca67e13b"),
    (b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789", "d174ab98d277d9f5a5611c2c9f419d9f"),
    (b"1234567890" * 8, "57edf4a22be3c955ac49da2e2107b67a"),
]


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
    program = work / f"md5_{dialect}_{tag}.metta"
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


def build_program(dialect: str, bin_file: Path, raw_sample: bytes, big_file: Path) -> tuple[str, list[tuple[str, str]]]:
    for payload, want in RFC1321_VECTORS:
        assert hashlib.md5(payload).hexdigest() == want

    raw_b64 = base64.b64encode(raw_sample).decode("ascii")
    raw_digest_b64 = base64.b64encode(hashlib.md5(raw_sample).digest()).decode("ascii")
    raw_hex = hashlib.md5(raw_sample).hexdigest()
    slice_sub = raw_sample[3 : 3 + 19]
    slice_hex = hashlib.md5(slice_sub).hexdigest()
    empty_hex = hashlib.md5(b"").hexdigest()
    empty_digest_b64 = base64.b64encode(hashlib.md5(b"").digest()).decode("ascii")
    foo_hex = hashlib.md5(b"foo").hexdigest()
    foo_digest_b64 = base64.b64encode(hashlib.md5(b"foo").digest()).decode("ascii")
    foobar_hex = hashlib.md5(b"foobar").hexdigest()
    foobarbaz_hex = hashlib.md5(b"foobarbaz").hexdigest()
    big_bytes = big_file.read_bytes()
    big_hex = hashlib.md5(big_bytes).hexdigest()
    big_digest_b64 = base64.b64encode(hashlib.md5(big_bytes).digest()).decode("ascii")
    pa_hex = hashlib.md5(b"prefix-A").hexdigest()
    pb_hex = hashlib.md5(b"prefix-B").hexdigest()
    pbc_hex = hashlib.md5(b"prefix-B-tail").hexdigest()
    zeros6_hex = hashlib.md5(b"\x00" * 6).hexdigest()

    if dialect == "prime":
        helpers = """
(= (stream-file-into $reader $hasher $chunk-size)
   (case (fs:read-chunk $reader $chunk-size)
     (((fs:chunk $bytes $_off)
       (let $_u (crypto:md5-update $hasher $bytes)
         (stream-file-into $reader $hasher $chunk-size)))
      ((fs:end $_off) True)
      ($other $other))){$bytes,$_off,$other})

(= (digest-b64 $h)
   (binary:base64-encode (binary:raw-bytes (crypto:md5-digest $h))))
"""
    else:
        helpers = """
(= (stream-file-into $reader $hasher $chunk-size)
   (case (fs:read-chunk $reader $chunk-size)
     (((fs:chunk $bytes $_off)
       (let $_u (crypto:md5-update $hasher $bytes)
         (stream-file-into $reader $hasher $chunk-size)))
      ((fs:end $_off) True)
      ($other $other))))

(= (digest-b64 $h)
   (binary:base64-encode (binary:raw-bytes (crypto:md5-digest $h))))
"""

    expected: list[tuple[str, str]] = []
    blocks: list[str] = []

    # 1. Non-consuming snapshot lifecycle & incremental updates
    blocks.append(
        seq(
            [
                ("$h", "(crypto:md5-new)"),
                emit("(crypto:md5-hexdigest $h)"),
                emit("(str:byte-length (crypto:md5-digest $h))"),
                emit("(digest-b64 $h)"),
                emit('(crypto:md5-update $h "")'),
                emit("(crypto:md5-hexdigest $h)"),
                emit('(crypto:md5-update $h "foo")'),
                emit("(crypto:md5-hexdigest $h)"),
                emit("(digest-b64 $h)"),
                emit("(crypto:md5-hexdigest $h)"),
                emit('(crypto:md5-update $h "bar")'),
                emit("(crypto:md5-hexdigest $h)"),
                emit('(crypto:md5-update $h "")'),
                emit('(crypto:md5-update $h "baz")'),
                emit("(crypto:md5-hexdigest $h)"),
                emit("(crypto:md5-close $h)"),
            ]
        )
    )
    expected.extend(
        [
            ("empty-hex", empty_hex),
            ("empty-digest-len", "16"),
            ("empty-digest-b64", empty_digest_b64),
            ("update-empty", "true"),
            ("still-empty-hex", empty_hex),
            ("update-foo", "true"),
            ("foo-hex-1", foo_hex),
            ("foo-digest-b64", foo_digest_b64),
            ("foo-hex-2-nonconsuming", foo_hex),
            ("update-bar", "true"),
            ("foobar-hex", foobar_hex),
            ("update-empty-mid", "true"),
            ("update-baz", "true"),
            ("foobarbaz-hex", foobarbaz_hex),
            ("close-h", "true"),
        ]
    )

    # 2. All 7 RFC 1321 official test vectors (single + split-chunk)
    rfc_steps: list[tuple[str | None, str]] = []
    for idx, (payload, want) in enumerate(RFC1321_VECTORS):
        text = payload.decode("ascii")
        mid = len(text) // 2
        rfc_steps.append((f"$rv{idx}", "(crypto:md5-new)"))
        if mid > 0:
            rfc_steps.append((None, f"(crypto:md5-update $rv{idx} {lit(text[:mid])})"))
        if len(text) > mid:
            rfc_steps.append((None, f"(crypto:md5-update $rv{idx} {lit(text[mid:])})"))
        rfc_steps.append(emit(f"(crypto:md5-hexdigest $rv{idx})"))
        rfc_steps.append((None, f"(crypto:md5-close $rv{idx})"))
        expected.append((f"rfc1321-{idx}", want))
    blocks.append(seq(rfc_steps))

    # 3. Padding block-boundary lengths (55, 56, 57, 63, 64, 65, 119, 120, 128, 129)
    bd_steps: list[tuple[str | None, str]] = []
    for n in (55, 56, 57, 63, 64, 65, 119, 120, 128, 129):
        payload = bytes((i * 37 + 11) % 256 for i in range(n))
        b64 = base64.b64encode(payload).decode("ascii")
        bd_steps.append((f"$bu{n}", f"(binary:base64-decode {lit(b64)})"))
        bd_steps.append((f"$bh{n}", "(crypto:md5-new)"))
        bd_steps.append((None, f"(crypto:md5-update $bh{n} $bu{n})"))
        bd_steps.append(emit(f"(crypto:md5-hexdigest $bh{n})"))
        bd_steps.append((None, f"(crypto:md5-close $bh{n})"))
        expected.append((f"boundary-{n}", hashlib.md5(payload).hexdigest()))
    blocks.append(seq(bd_steps))

    # 4. Exact raw-byte carriers (U8 tensor, raw byte-string with NUL & non-UTF-8, fixed host-buffer, slices)
    blocks.append(
        seq(
            [
                ("$u8", f"(binary:base64-decode {lit(raw_b64)})"),
                ("$raw", "(binary:from-raw-bytes $u8)"),
                ("$buf", f"(buffer:new-zeros {len(raw_sample)})"),
                (None, "(buffer:write-bytes $buf 0 $u8)"),
                ("$zero-buf", "(buffer:new-zeros 0)"),
                ("$ht", "(crypto:md5-new)"),
                (None, "(crypto:md5-update $ht $u8)"),
                emit("(crypto:md5-hexdigest $ht)"),
                emit("(digest-b64 $ht)"),
                ("$hs", "(crypto:md5-new)"),
                (None, "(crypto:md5-update $hs $raw)"),
                emit("(crypto:md5-hexdigest $hs)"),
                emit("(crypto:compare-digest (crypto:md5-digest $ht) (crypto:md5-digest $hs))"),
                ("$hb", "(crypto:md5-new)"),
                (None, "(crypto:md5-update $hb $zero-buf)"),
                (None, "(crypto:md5-update $hb $buf)"),
                emit("(crypto:md5-hexdigest $hb)"),
                ("$hs1", "(crypto:md5-new)"),
                (None, "(crypto:md5-update-slice $hs1 $raw 3 19)"),
                emit("(crypto:md5-hexdigest $hs1)"),
                ("$hs2", "(crypto:md5-new)"),
                (None, "(crypto:md5-update-slice $hs2 $u8 3 19)"),
                emit("(crypto:md5-hexdigest $hs2)"),
                ("$hs3", "(crypto:md5-new)"),
                (None, "(crypto:md5-update-slice $hs3 $buf 3 19)"),
                (None, f"(crypto:md5-update-slice $hs3 $buf {len(raw_sample)} 0)"),
                emit("(crypto:md5-hexdigest $hs3)"),
                ("$hz", "(crypto:md5-new)"),
                ("$z6", "(buffer:new-zeros 6)"),
                (None, "(crypto:md5-update $hz $z6)"),
                emit("(crypto:md5-hexdigest $hz)"),
                (None, "(host:close $z6)"),
                (None, "(host:close $zero-buf)"),
                (None, "(host:close $buf)"),
                (None, "(crypto:md5-close $ht)"),
                (None, "(crypto:md5-close $hs)"),
                (None, "(crypto:md5-close $hb)"),
                (None, "(crypto:md5-close $hs1)"),
                (None, "(crypto:md5-close $hs2)"),
                (None, "(crypto:md5-close $hs3)"),
                (None, "(crypto:md5-close $hz)"),
            ]
        )
    )
    expected.extend(
        [
            ("u8-hex", raw_hex),
            ("u8-digest-b64", raw_digest_b64),
            ("raw-str-hex", raw_hex),
            ("u8-vs-raw-compare", "true"),
            ("host-buf-hex", raw_hex),
            ("slice-raw-hex", slice_hex),
            ("slice-u8-hex", slice_hex),
            ("slice-buf-hex", slice_hex),
            ("zeros6-hex", zeros6_hex),
        ]
    )

    # 5. Streaming binary files via fs:open-read + fs:read-chunk (small & >200 KiB)
    blocks.append(
        seq(
            [
                ("$r1", f"(fs:open-read {lit(str(bin_file))})"),
                ("$hf1", "(crypto:md5-new)"),
                (None, "(stream-file-into $r1 $hf1 17)"),
                (None, "(fs:close $r1)"),
                emit("(crypto:md5-hexdigest $hf1)"),
                (None, "(crypto:md5-close $hf1)"),
            ]
        )
    )
    expected.append(("stream-small-bin", raw_hex))

    blocks.append(
        seq(
            [
                ("$r2", f"(fs:open-read {lit(str(big_file))})"),
                ("$hf2", "(crypto:md5-new)"),
                (None, "(stream-file-into $r2 $hf2 8192)"),
                (None, "(fs:close $r2)"),
                emit("(crypto:md5-hexdigest $hf2)"),
                emit("(digest-b64 $hf2)"),
                (None, "(crypto:md5-close $hf2)"),
            ]
        )
    )
    expected.extend([("stream-big-hex", big_hex), ("stream-big-b64", big_digest_b64)])

    # 6. Copy independence, alias-close invalidation, cross-kind handle isolation, and error refusals
    blocks.append(
        seq(
            [
                ("$c1", "(crypto:md5-new)"),
                (None, '(crypto:md5-update $c1 "prefix-")'),
                ("$c2", "(crypto:md5-copy $c1)"),
                ("$c1-alias", "$c1"),
                (None, '(crypto:md5-update $c1 "A")'),
                (None, '(crypto:md5-update $c2 "B")'),
                emit("(crypto:md5-hexdigest $c1)"),
                emit("(crypto:md5-hexdigest $c2)"),
                (None, "(crypto:md5-close $c1)"),
                (None, '(crypto:md5-update $c2 "-tail")'),
                emit("(crypto:md5-hexdigest $c2)"),
                emit("(crypto:md5-hexdigest $c1)"),
                emit("(crypto:md5-hexdigest $c1-alias)"),
                emit("(crypto:md5-digest $c1)"),
                emit('(crypto:md5-update $c1 "x")'),
                emit("(crypto:md5-copy $c1)"),
                emit("(crypto:md5-close $c1)"),
                emit("(crypto:md5-close $c1-alias)"),
                # Cross-kind isolation: sha256 handle refused by md5 ops and md5 handle refused by sha256 ops
                ("$sha", "(crypto:sha256-new)"),
                emit('(crypto:md5-update $sha "x")'),
                emit("(crypto:md5-hexdigest $sha)"),
                emit("(crypto:md5-copy $sha)"),
                emit("(crypto:md5-close $sha)"),
                emit('(crypto:sha256-update $c2 "x")'),
                emit("(crypto:sha256-hexdigest $c2)"),
                # Out-of-range & invalid arguments
                emit('(crypto:md5-update $c2 42)'),
                emit('(crypto:md5-update-slice $c2 "abc" -1 1)'),
                emit('(crypto:md5-update-slice $c2 "abc" 2 2)'),
                emit('(crypto:md5-update-slice $c2 "abc" 4 0)'),
                emit('(crypto:md5-hexdigest "not-a-handle")'),
                (None, "(crypto:sha256-close $sha)"),
                (None, "(crypto:md5-close $c2)"),
            ]
        )
    )
    expected.extend(
        [
            ("copy-c1", pa_hex),
            ("copy-c2", pb_hex),
            ("copy-c2-tail", pbc_hex),
            ("closed-hexdigest", "failed:crypto:invalid-handle"),
            ("closed-alias-hexdigest", "failed:crypto:invalid-handle"),
            ("closed-digest", "failed:crypto:invalid-handle"),
            ("closed-update", "failed:crypto:invalid-handle"),
            ("closed-copy", "failed:crypto:invalid-handle"),
            ("closed-reclose", "failed:crypto:invalid-handle"),
            ("closed-alias-reclose", "failed:crypto:invalid-handle"),
            ("cross-sha-to-md5-update", "failed:crypto:invalid-handle"),
            ("cross-sha-to-md5-hex", "failed:crypto:invalid-handle"),
            ("cross-sha-to-md5-copy", "failed:crypto:invalid-handle"),
            ("cross-sha-to-md5-close", "failed:crypto:invalid-handle"),
            ("cross-md5-to-sha-update", "failed:crypto:invalid-handle"),
            ("cross-md5-to-sha-hex", "failed:crypto:invalid-handle"),
            ("bad-src-int", "failed:crypto:invalid-argument"),
            ("bad-slice-neg", "failed:crypto:invalid-argument"),
            ("bad-slice-oor", "failed:crypto:out-of-range"),
            ("bad-slice-off-oor", "failed:crypto:out-of-range"),
            ("bad-handle-str", "failed:crypto:invalid-handle"),
        ]
    )

    return helpers + "\n".join(blocks), expected


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--dialect", action="append", choices=sorted(IMPORTS))
    args = parser.parse_args()
    dialects = args.dialect or languages(args.binary.resolve())

    checks = 0
    with tempfile.TemporaryDirectory(prefix="cetta_crypto_md5_") as td:
        work = Path(td)
        raw_sample = bytes([0, 1, 2, 0x80, 0xFF, 0xFE, 0, 13, 10]) + bytes(range(256))
        bin_file = work / "sample.bin"
        bin_file.write_bytes(raw_sample)
        big_file = work / "big.bin"
        big_file.write_bytes(bytes((i * 131 + (i >> 3)) & 0xFF for i in range(210_003)))

        for dialect in dialects:
            body, expected = build_program(dialect, bin_file, raw_sample, big_file)
            got = run_metta(args.binary, dialect, body, work, "all")
            if len(got) != len(expected):
                raise SystemExit(f"{dialect}: expected {len(expected)} results, got {len(got)}\n{got}")
            for (name, want), actual in zip(expected, got):
                assert actual == want, f"{dialect}/{name}: expected {want!r}, got {actual!r}"
                checks += 1

    print(f"crypto md5 stream: {checks} checks ({','.join(dialects)}), 0 failures")
    return 0


if __name__ == "__main__":
    sys.exit(main())
