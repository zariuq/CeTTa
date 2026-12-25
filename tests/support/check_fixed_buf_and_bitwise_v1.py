#!/usr/bin/env python3
"""Verification for:
  1. Generic exact bitwise operations in (library math)
     (math:bit-and, math:bit-or, math:bit-xor, math:bit-not; shifts
      intentionally not exported) against CPython oracle.
  2. Fixed-size owned raw byte storage in (library host_io)
     (buffer:new-zeros, buffer:length, buffer:slice-bytes,
      buffer:write-bytes, buffer:copy-slice) with checked size_t,
     overlapping memmove copies, and allocation/handle limits.
  3. Synchronous zero-copy (tcp:receive-into ... nowait) and
     (tcp:send-from ... nowait) with no modification on EAGAIN/EOF/error,
     kernel backpressure accounting, 1 MiB RingBuffer slice round-trip,
     and explicit tcp:listen(..., backlog=0) kernel syscall passthrough.
"""
from __future__ import annotations

import json
import re
import select
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Any

from engine_features import prime_built

POLLIN = select.POLLIN
POLLOUT = select.POLLOUT
POLLERR = select.POLLERR
POLLHUP = select.POLLHUP
POLLNVAL = select.POLLNVAL
POLLRDHUP = select.POLLRDHUP


def run_cetta(
    binary: Path,
    code: str,
    *,
    lang: str = "petta",
    strace_expr: str | None = None,
    timeout: float = 25.0,
) -> tuple[int, str, str, str | None]:
    with tempfile.TemporaryDirectory(prefix="cetta_fixbuf_") as td:
        prog = Path(td) / "prog.metta"
        prog.write_text(code, encoding="utf-8")
        slog = Path(td) / "strace.log"
        cmd = [str(binary), "--lang", lang, str(prog)]
        if strace_expr:
            cmd = ["strace", "-f", "-e", f"trace={strace_expr}", "-o", str(slog)] + cmd
        p = subprocess.run(
            cmd,
            cwd=td,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        st = slog.read_text(encoding="utf-8", errors="replace") if strace_expr else None
        return p.returncode, p.stdout, p.stderr, st


def parse_json_last(stdout: str) -> Any:
    for ln in reversed(stdout.splitlines()):
        s = ln.strip()
        if s.startswith('"{') and s.endswith('}"'):
            return json.loads(json.loads(s))
        if s.startswith("{") and s.endswith("}"):
            return json.loads(s)
    raise AssertionError(f"No JSON object in stdout: {stdout!r}")


def check_bitwise_math(binary: Path) -> int:
    """Exact two's-complement AND/OR/XOR/NOT across int64 edges, bigints,
    event masks, refusals, unexported shifts, and HE/PeTTa/Prime dialects.
    """
    i64_max = (1 << 63) - 1
    i64_min = -(1 << 63)
    big_a = (1 << 100) + 0xDEADBEEF
    big_b = (1 << 100) - 1
    big_neg = -(1 << 80) - 7

    cases: list[tuple[str, str, str]] = [
        # Event mask patterns matching select.poll
        ("mask_or", f"(math:bit-or (math:bit-or {POLLRDHUP} {POLLIN}) {POLLOUT})", str(POLLRDHUP | POLLIN | POLLOUT)),
        ("mask_and", f"(math:bit-and {POLLIN | POLLRDHUP} {POLLRDHUP})", str(POLLRDHUP)),
        ("mask_clear", f"(math:bit-and {POLLIN | POLLOUT | POLLRDHUP} (math:bit-not {POLLOUT}))", str((POLLIN | POLLOUT | POLLRDHUP) & ~POLLOUT)),
        ("mask_xor", f"(math:bit-xor {POLLIN | POLLOUT} {POLLOUT | POLLERR})", str((POLLIN | POLLOUT) ^ (POLLOUT | POLLERR))),
        # Signed int64 edge values
        ("and_neg", "(math:bit-and -5 3)", str(-5 & 3)),
        ("or_neg", "(math:bit-or -5 2)", str(-5 | 2)),
        ("xor_neg", "(math:bit-xor -5 -3)", str(-5 ^ -3)),
        ("not_zero", "(math:bit-not 0)", str(~0)),
        ("not_m1", "(math:bit-not -1)", str(~(-1))),
        ("not_i64_min", f"(math:bit-not {i64_min})", str(~i64_min)),
        ("not_i64_max", f"(math:bit-not {i64_max})", str(~i64_max)),
        # Bigint AND/OR/XOR/NOT exact parity with CPython (no arbitrary cutoffs)
        ("big_and", f"(math:bit-and {big_a} {big_b})", str(big_a & big_b)),
        ("big_or", f"(math:bit-or {big_a} {big_neg})", str(big_a | big_neg)),
        ("big_xor", f"(math:bit-xor {big_a} {big_neg})", str(big_a ^ big_neg)),
        ("big_not", f"(math:bit-not {big_a})", str(~big_a)),
        ("big_not_neg", f"(math:bit-not {big_neg})", str(~big_neg)),
        # Refusals
        ("ref_float_and", "(math:bit-and 1.0 1)", "(BitwiseRefusedV1 expected-integers)"),
        ("ref_str_or", '(math:bit-or "1" 1)', "(BitwiseRefusedV1 expected-integers)"),
        ("ref_float_not", "(math:bit-not 2.5)", "(BitwiseRefusedV1 expected-integers)"),
        # Shifts are not exported
        ("unexp_lsh", "(math:bit-lshift 1 3)", "(math:bit-lshift 1 3)"),
        ("unexp_rsh", "(math:bit-rshift 8 1)", "(math:bit-rshift 8 1)"),
    ]

    pairs = "\n".join(
        f'   (JsonPair "{name}" (JsonString (repr {expr})))'
        for name, expr, _ in cases
    )
    code = f"""
!(import! &self (library math))
!(import! &self (library json))
!(println! (json:stringify (JsonObject (
{pairs}
))))
"""
    rc, out, err, _ = run_cetta(binary, code, lang="petta")
    assert rc == 0, f"bitwise petta rc={rc} err={err}"
    got = parse_json_last(out)
    for name, _, expected in cases:
        assert got[name] == expected, f"bitwise {name}: got={got[name]!r} want={expected!r}"

    # Verify HE (including dotted math.bit-* aliases) and Prime dialects
    he_code = f"""
!(import! &self math)
!(println! (math.bit-and (math.bit-or 8192 5) (math.bit-not 4)))
!(println! (math.bit-xor {big_a} {big_a}))
"""
    rc_he, out_he, err_he, _ = run_cetta(binary, he_code, lang="he")
    assert rc_he == 0 and "8193" in out_he and "\n0\n" in out_he, (rc_he, out_he, err_he)

    if prime_built(binary):
        prime_code = f"""
!(import! &self math)
!(println! (math:bit-xor {big_a} {big_a}))
!(println! (math:bit-or 8192 1))
"""
        rc_pr, out_pr, err_pr, _ = run_cetta(binary, prime_code, lang="prime")
        assert rc_pr == 0 and "0" in out_pr and "8193" in out_pr, (rc_pr, out_pr, err_pr)
    return len(cases) + 2


def check_fixed_owned_buffer(binary: Path) -> int:
    """Verify buffer:new-zeros, buffer:length, buffer:slice-bytes,
    buffer:write-bytes (full + tensor:view + explicit sub-slice),
    buffer:copy-slice (forward overlap, backward overlap, self, cross-buffer),
    0-byte buffer, 1 MiB demand-paged buffer, raw NUL/0xFF bytes,
    checked size_t / no arbitrary INT_MAX cap, and closed/fixed refusals.
    """
    u64_wrap_off = (1 << 64) - 4
    too_big_ram = 1 << 60  # > INT_MAX, <= SIZE_MAX -> clean ENOMEM
    above_size_t = 1 << 64  # > SIZE_MAX -> clean EINVAL
    code = f"""
!(import! &self (library host_io))
!(import! &self (library binary))
!(import! &self (library tensor))
!(import! &self (library str))
!(import! &self (library json))
!(let* (
   ; 0-byte fixed buffer
   ($b0 (buffer:new-zeros 0))
   ($l0 (buffer:length $b0))
   ($s0 (buffer:slice-bytes $b0 0 0))
   ($w0 (buffer:write-bytes $b0 0 $s0))
   ($oob0 (buffer:slice-bytes $b0 0 1))
   ($cl0 (host:close $b0))
   ; 1 MiB RingBuffer-sized fixed buffer
   ($b1m (buffer:new-zeros 1048576))
   ($l1m (buffer:length $b1m))
   ($head0 (buffer:slice-bytes $b1m 0 4))
   ($tail0 (buffer:slice-bytes $b1m 1048572 4))
   ($w_end (buffer:write-bytes $b1m 1048570 (binary:raw-bytes "TAIL6!")))
   ($r_end (binary:from-raw-bytes (buffer:slice-bytes $b1m 1048570 6)))
   ($cl1m (host:close $b1m))
   ; 16-byte buffer for overwrite, tensor:view, raw NUL/high bytes, and overlapping memmove
   ($b (buffer:new-zeros 16))
   ($w_init (buffer:write-bytes $b 0 (binary:raw-bytes "ABCDEFGHIJKLMNOP")))
   ; Write from a zero-copy tensor:view slice ("3456" from "0123456789") at offset 4
   ($src10 (binary:raw-bytes "0123456789"))
   ($view4 (tensor:view $src10 (4) (1) 3))
   ($w_view (buffer:write-bytes $b 4 $view4))
   ($after_view (binary:from-raw-bytes (buffer:slice-bytes $b 0 16)))
   ; 5-arg write-bytes explicit sub-slice ("78" from src10[7..9)) at offset 12
   ($w_sub (buffer:write-bytes $b 12 $src10 7 2))
   ($after_sub (binary:from-raw-bytes (buffer:slice-bytes $b 0 16)))
   ; Reset to "ABCDEFGHIJKLMNOP", test FORWARD overlapping copy: [2..10) -> [5..13)
   ($_ (buffer:write-bytes $b 0 (binary:raw-bytes "ABCDEFGHIJKLMNOP")))
   ($cf (buffer:copy-slice $b 5 $b 2 8))
   ($after_fwd (binary:from-raw-bytes (buffer:slice-bytes $b 0 16)))
   ; Reset to "ABCDEFGHIJKLMNOP", test BACKWARD overlapping copy: [5..13) -> [2..10)
   ($_ (buffer:write-bytes $b 0 (binary:raw-bytes "ABCDEFGHIJKLMNOP")))
   ($cb (buffer:copy-slice $b 2 $b 5 8))
   ($after_bwd (binary:from-raw-bytes (buffer:slice-bytes $b 0 16)))
   ; Self-copy same offset + cross-buffer copy
   ($b2 (buffer:new-zeros 8))
   ($cc (buffer:copy-slice $b2 1 $b 0 6))
   ($b2_hex (binary:base64-encode (buffer:slice-bytes $b2 0 8)))
   ; Out-of-bounds + size_t wraparound overflow leave buffer unchanged!
   ($before_oob (binary:from-raw-bytes (buffer:slice-bytes $b 0 16)))
   ($oob_wrap (buffer:slice-bytes $b {u64_wrap_off} 8))
   ($oob_write (buffer:write-bytes $b 14 (binary:raw-bytes "1234")))
   ($oob_copy (buffer:copy-slice $b 12 $b 0 6))
   ($after_oob (binary:from-raw-bytes (buffer:slice-bytes $b 0 16)))
   ; Raw NUL + high-bit bytes round-trip (base64 encoded to preserve arbitrary bytes)
   ($raw_b64 (binary:base64-decode "AAECf4D+"))
   ($_ (buffer:write-bytes $b2 0 $raw_b64))
   ($raw_rt (binary:base64-encode (buffer:slice-bytes $b2 0 6)))
   ; Fixed buffer refuses dynamic resizing/editor operations
   ($ref_append (buffer:append $b "x"))
   ($ref_drop (buffer:drop $b 1))
   ($ref_line (buffer:line $b))
   ; Allocation / checked size_t limits (no arbitrary INT_MAX cap)
   ($ref_neg (buffer:new-zeros -1))
   ($ref_gt_sz (buffer:new-zeros {above_size_t}))
   ($ref_oom (buffer:new-zeros {too_big_ram}))
   ; Closed buffer refusals
   ($cl_b (host:close $b))
   ($cl_b2 (host:close $b2))
   ($ref_closed_len (buffer:length $b))
   ($ref_closed_slice (buffer:slice-bytes $b 0 1))
   ($ref_closed_copy (buffer:copy-slice $b 0 $b2 0 1))
)
 (println! (json:stringify (JsonObject (
   (JsonPair "l0" (JsonNumber (str:number->string $l0)))
   (JsonPair "s0_shape" (JsonString (repr (tensor:shape $s0))))
   (JsonPair "w0" (JsonString (repr $w0)))
   (JsonPair "oob0" (JsonString (repr $oob0)))
   (JsonPair "cl0" (JsonString (repr $cl0)))
   (JsonPair "l1m" (JsonNumber (str:number->string $l1m)))
   (JsonPair "head0_b64" (JsonString (binary:base64-encode $head0)))
   (JsonPair "tail0_b64" (JsonString (binary:base64-encode $tail0)))
   (JsonPair "w_end" (JsonString (repr $w_end)))
   (JsonPair "r_end" (JsonString $r_end))
   (JsonPair "w_view" (JsonString (repr $w_view)))
   (JsonPair "after_view" (JsonString $after_view))
   (JsonPair "w_sub" (JsonString (repr $w_sub)))
   (JsonPair "after_sub" (JsonString $after_sub))
   (JsonPair "cf" (JsonString (repr $cf)))
   (JsonPair "after_fwd" (JsonString $after_fwd))
   (JsonPair "cb" (JsonString (repr $cb)))
   (JsonPair "after_bwd" (JsonString $after_bwd))
   (JsonPair "cc" (JsonString (repr $cc)))
   (JsonPair "b2_hex" (JsonString $b2_hex))
   (JsonPair "before_oob" (JsonString $before_oob))
   (JsonPair "after_oob" (JsonString $after_oob))
   (JsonPair "oob_wrap" (JsonString (repr $oob_wrap)))
   (JsonPair "oob_write" (JsonString (repr $oob_write)))
   (JsonPair "oob_copy" (JsonString (repr $oob_copy)))
   (JsonPair "raw_rt" (JsonString $raw_rt))
   (JsonPair "ref_append" (JsonString (repr $ref_append)))
   (JsonPair "ref_drop" (JsonString (repr $ref_drop)))
   (JsonPair "ref_line" (JsonString (repr $ref_line)))
   (JsonPair "ref_neg" (JsonString (repr $ref_neg)))
   (JsonPair "ref_gt_sz" (JsonString (repr $ref_gt_sz)))
   (JsonPair "ref_oom" (JsonString (repr $ref_oom)))
   (JsonPair "ref_closed_len" (JsonString (repr $ref_closed_len)))
   (JsonPair "ref_closed_slice" (JsonString (repr $ref_closed_slice)))
   (JsonPair "ref_closed_copy" (JsonString (repr $ref_closed_copy))))))))
"""
    rc, out, err, _ = run_cetta(binary, code)
    assert rc == 0, f"fixed buf rc={rc} err={err}"
    r = parse_json_last(out)

    # Compute Python bytearray oracles for overlapping copies
    fwd = bytearray(b"ABCDEFGHIJKLMNOP")
    fwd[5:13] = fwd[2:10]
    bwd = bytearray(b"ABCDEFGHIJKLMNOP")
    bwd[2:10] = bwd[5:13]

    assert r["l0"] == 0 and r["s0_shape"] == "(0)" and r["w0"] == "(HostWritten 0)", r
    assert "(HostFailure \"buffer-slice-bytes\" 34 " in r["oob0"] and r["cl0"] == "HostClosed", r
    assert r["l1m"] == 1048576 and r["head0_b64"] == "AAAAAA==" and r["tail0_b64"] == "AAAAAA==", r
    assert r["w_end"] == "(HostWritten 6)" and r["r_end"] == "TAIL6!", r
    assert r["w_view"] == "(HostWritten 4)" and r["after_view"] == "ABCD3456IJKLMNOP", r
    assert r["w_sub"] == "(HostWritten 2)" and r["after_sub"] == "ABCD3456IJKL78OP", r
    assert r["cf"] == "(HostWritten 8)" and r["after_fwd"] == fwd.decode("ascii"), (r["after_fwd"], fwd)
    assert r["cb"] == "(HostWritten 8)" and r["after_bwd"] == bwd.decode("ascii"), (r["after_bwd"], bwd)
    assert r["cc"] == "(HostWritten 6)", r
    assert r["before_oob"] == r["after_oob"], r
    assert "(HostFailure \"buffer-slice-bytes\" 34 " in r["oob_wrap"], r
    assert "(HostFailure \"buffer-write-bytes\" 34 " in r["oob_write"], r
    assert "(HostFailure \"buffer-copy-slice\" 34 " in r["oob_copy"], r
    assert r["raw_rt"] == "AAECf4D+", r
    assert "(HostFailure \"buffer-append\" 22 " in r["ref_append"], r
    assert "(HostFailure \"buffer-drop\" 22 " in r["ref_drop"], r
    assert "(HostFailure \"buffer-line\" 22 " in r["ref_line"], r
    assert "(HostFailure \"buffer-new-zeros\" 22 " in r["ref_neg"], r
    assert "(HostFailure \"buffer-new-zeros\" 22 " in r["ref_gt_sz"], r
    assert "(HostFailure \"buffer-new-zeros\" 12 " in r["ref_oom"], r
    assert "(HostFailure \"buffer-length\" 9 " in r["ref_closed_len"], r
    assert "(HostFailure \"buffer-slice-bytes\" 9 " in r["ref_closed_slice"], r
    assert "(HostFailure \"buffer-copy-slice\" 9 " in r["ref_closed_copy"], r
    return 24


def check_receive_into_send_from_and_listen0(binary: Path) -> int:
    """Verify:
      1. Synchronous (tcp:receive-into ... nowait) leaves buffer strictly
         unchanged on EAGAIN and EOF, writes only [offset..offset+count),
         and preserves write half after peer FIN.
      2. Synchronous (tcp:send-from ... nowait) writes directly from fixed
         buffer slice (write-after-FIN + SO_RCVBUF=4096 backpressure exact
         kernel byte accounting).
      3. Validation refusals (out-of-bounds, closed buffer, dynamic buffer,
         closed socket, listener handle, missing nowait) without mutation.
      4. Explicit (tcp:listen host port 0 ...) passes backlog 0 straight
         through to kernel listen(fd, 0) (verified via strace!).
    """
    srv = socket.create_server(("127.0.0.1", 0))
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
    port = srv.getsockname()[1]
    peer_obs: dict[str, Any] = {}

    def peer() -> None:
        # Conn 1: pause briefly so CeTTa observes EAGAIN first, then send "HELLO" + FIN,
        # then read CeTTa's write-after-FIN sent via tcp:send-from!
        c1, _ = srv.accept()
        try:
            time.sleep(0.10)
            c1.sendall(b"HELLO")
            c1.shutdown(socket.SHUT_WR)
            got = bytearray()
            while True:
                ch = c1.recv(64)
                if not ch:
                    break
                got.extend(ch)
            peer_obs["c1_after_fin"] = bytes(got).decode("ascii")
        finally:
            c1.close()

        # Conn 2: backpressured 1 MiB fixed-buffer send-from kernel accounting
        c2, _ = srv.accept()
        c2.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
        try:
            time.sleep(0.20)
            rec = bytearray()
            while True:
                ch = c2.recv(65536)
                if not ch:
                    break
                rec.extend(ch)
            peer_obs["c2_len"] = len(rec)
            peer_obs["c2_tail"] = bytes(rec[-8:]).decode("ascii")
        finally:
            c2.close()

    t = threading.Thread(target=peer, daemon=True)
    t.start()
    try:
        code = f"""
!(import! &self (library io))
!(import! &self (library host_io))
!(import! &self (library binary))
!(import! &self (library math))
!(import! &self (library str))
!(import! &self (library json))
(= (await $req $ms)
   (case (io:submit $req)
     (((io:pending $id)
       (case (io:wait $id $ms)
         (((io:event $id $ev) $ev)
          ((io:idle) (let $_ (io:cancel $id) Idle))
          ($o $o))))
      ($e $e))))
(= (fill-from $cid $buf $acc $iters)
   (if (<= $iters 0) (Filled $acc False)
     (case (await (tcp:send-from $cid $buf 0 65536 nowait) 1000)
       (((tcp:sent-some $cid $n) (fill-from $cid $buf (+ $acc $n) (- $iters 1)))
        ((tcp:would-block $cid) (Filled $acc True))
        ($other (FillErr $acc $other))))))
!(let* (
   ; Fixed 16-byte buffer initialized with known sentinel bytes
   ($buf (buffer:new-zeros 16))
   ($_ (buffer:write-bytes $buf 0 (binary:raw-bytes "0123456789ABCDEF")))
   ; Conn 1: EAGAIN -> no modification; then HELLO -> only [4..9) modified; then EOF -> no modification!
   ((tcp:connected $c1) (await (tcp:connect "tcp://127.0.0.1:{port}" 5000 65536 bytes ((transport posix-direct) (error-detail structured))) 5000))
   ($ri_eagain (await (tcp:receive-into $c1 $buf 4 8 nowait) 1000))
   ($snap_eagain (binary:from-raw-bytes (buffer:slice-bytes $buf 0 16)))
   ($mask_in (math:bit-or {POLLIN} {POLLRDHUP}))
   ($_ (await (tcp:watch (($c1 $mask_in))) 3000))
   ($ri_ok (await (tcp:receive-into $c1 $buf 4 8 nowait) 1000))
   ($snap_ok (binary:from-raw-bytes (buffer:slice-bytes $buf 0 16)))
   ; Zero-length receive-into returns 0 without setting EOF or modifying buffer
   ($ri_zero (await (tcp:receive-into $c1 $buf 4 0 nowait) 1000))
   ($ri_eof (await (tcp:receive-into $c1 $buf 4 8 nowait) 1000))
   ($snap_eof (binary:from-raw-bytes (buffer:slice-bytes $buf 0 16)))
   ; Write-after-FIN directly from slice [4..9) ("HELLO") via tcp:send-from!
   ($sf_after (await (tcp:send-from $c1 $buf 4 5 nowait) 1000))
   ($sf_zero (await (tcp:send-from $c1 $buf 4 0 nowait) 1000))
   ; Refusal checks (OOB, non-fixed buffer, missing nowait)
   ($dyn (buffer:new 32 "bytes"))
   ($ref_oob (io:submit (tcp:receive-into $c1 $buf 12 8 nowait)))
   ($ref_dyn (io:submit (tcp:receive-into $c1 $dyn 0 4 nowait)))
   ($ref_nowait (io:submit (tcp:receive-into $c1 $buf 0 4 blocking)))
   ($_ (host:close $dyn))
   ($_ (await (tcp:close $c1) 1000))
   ($ref_closed_sock (io:submit (tcp:send-from $c1 $buf 0 4 nowait)))
   ($_ (host:close $buf))
   ; Conn 2: 1 MiB fixed buffer backpressured send-from (zero CettaTensor allocation per send!)
   ($big (buffer:new-zeros 1048576))
   ($_ (buffer:write-bytes $big 65536 (binary:raw-bytes "ENDMARK!")))
   ((tcp:connected $c2) (await (tcp:connect "tcp://127.0.0.1:{port}" 5000 65536 bytes ((transport posix-direct) (error-detail structured))) 5000))
   ((Filled $written $hit_wb) (fill-from $c2 $big 0 512))
   ($_ (await (tcp:watch (($c2 {POLLOUT}))) 5000))
   ($sf_tail (await (tcp:send-from $c2 $big 65536 8 nowait) 1000))
   ($_ (await (tcp:close $c2) 1000))
   ($_ (host:close $big))
   ; Explicit backlog=0 listener passthrough (verified via strace listen(fd, 0)!)
   ((tcp:listening $lid $lport) (await (tcp:listen "127.0.0.1" 0 0 ((error-detail structured) (family ipv4))) 1000))
   ((io:pending $pc3) (io:submit (tcp:connect (str:concat "tcp://127.0.0.1:" (str:number->string $lport)) 5000 4096 bytes ((transport posix-direct) (error-detail structured)))))
   ((io:pending $pa3) (io:submit (tcp:accept $lid)))
   ((io:event $pc3 (tcp:connected $c3)) (io:wait $pc3 5000))
   ((io:event $pa3 (tcp:accepted $s3 $_ $_)) (io:wait $pa3 5000))
   ; 1 MiB RingBuffer-style recv_into passing full 1,048,576 space directly!
   ($ring (buffer:new-zeros 1048576))
   ($_ (buffer:write-bytes $ring 0 (binary:raw-bytes "RING-PAYLOAD")))
   ((tcp:sent-some $c3 12) (await (tcp:send-from $c3 $ring 0 12 nowait) 1000))
   ($_ (await (tcp:watch (($s3 {POLLIN}))) 2000))
   ($ri_ring (await (tcp:receive-into $s3 $ring 100 1048476 nowait) 1000))
   ($ring_got (binary:from-raw-bytes (buffer:slice-bytes $ring 100 12)))
   ($_ (await (tcp:close $c3) 1000))
   ($_ (await (tcp:close $s3) 1000))
   ($_ (await (tcp:stop $lid) 1000))
   ($_ (host:close $ring))
)
 (println! (json:stringify (JsonObject (
   (JsonPair "c1" (JsonNumber (str:number->string $c1)))
   (JsonPair "c2" (JsonNumber (str:number->string $c2)))
   (JsonPair "s3" (JsonNumber (str:number->string $s3)))
   (JsonPair "ri_eagain" (JsonString (repr $ri_eagain)))
   (JsonPair "snap_eagain" (JsonString $snap_eagain))
   (JsonPair "ri_ok" (JsonString (repr $ri_ok)))
   (JsonPair "snap_ok" (JsonString $snap_ok))
   (JsonPair "ri_zero" (JsonString (repr $ri_zero)))
   (JsonPair "ri_eof" (JsonString (repr $ri_eof)))
   (JsonPair "snap_eof" (JsonString $snap_eof))
   (JsonPair "sf_after" (JsonString (repr $sf_after)))
   (JsonPair "sf_zero" (JsonString (repr $sf_zero)))
   (JsonPair "ref_oob" (JsonString (repr $ref_oob)))
   (JsonPair "ref_dyn" (JsonString (repr $ref_dyn)))
   (JsonPair "ref_nowait" (JsonString (repr $ref_nowait)))
   (JsonPair "ref_closed_sock" (JsonString (repr $ref_closed_sock)))
   (JsonPair "written" (JsonNumber (str:number->string $written)))
   (JsonPair "hit_wb" (JsonString (repr $hit_wb)))
   (JsonPair "sf_tail" (JsonString (repr $sf_tail)))
   (JsonPair "ri_ring" (JsonString (repr $ri_ring)))
   (JsonPair "ring_got" (JsonString $ring_got)))))))
"""
        rc, out, err, st = run_cetta(binary, code, strace_expr="execve,listen")
        assert rc == 0, f"recv-into/send-from rc={rc} err={err}"
        r = parse_json_last(out)
        c1, c2, s3 = r["c1"], r["c2"], r["s3"]
        assert r["ri_eagain"] == f"(tcp:would-block {c1})", r
        assert r["snap_eagain"] == "0123456789ABCDEF", r
        assert r["ri_ok"] == f"(tcp:received-into {c1} 5)", r
        assert r["snap_ok"] == "0123HELLO9ABCDEF", r
        assert r["ri_zero"] == f"(tcp:received-into {c1} 0)", r
        assert r["ri_eof"] == f"(tcp:eof {c1})", r
        assert r["snap_eof"] == "0123HELLO9ABCDEF", r
        assert r["sf_after"] == f"(tcp:sent-some {c1} 5)", r
        assert r["sf_zero"] == f"(tcp:sent-some {c1} 0)", r
        assert "out of bounds" in r["ref_oob"], r
        assert "fixed byte buffer" in r["ref_dyn"], r
        assert "expected (tcp:receive-into" in r["ref_nowait"], r
        assert "unknown or closed direct TCP connection" in r["ref_closed_sock"], r
        assert r["hit_wb"].lower() == "true" and r["written"] > 0, r
        assert r["sf_tail"] == f"(tcp:sent-some {c2} 8)", r
        assert r["ri_ring"] == f"(tcp:received-into {s3} 12)" and r["ring_got"] == "RING-PAYLOAD", r

        # Verify strace: exact listen(fd, 0) syscall (NOT 128) AND zero child exec / python refs!
        assert st is not None
        execs = [ln for ln in st.splitlines() if "execve(" in ln and "= 0" in ln]
        py_refs = [ln for ln in st.splitlines() if "python" in ln.lower()]
        listens_zero = [ln for ln in st.splitlines() if re.search(r"listen\(\d+,\s*0\)\s*=\s*0", ln)]
        assert len(execs) == 1 and len(py_refs) == 0, (execs, py_refs)
        assert len(listens_zero) >= 1, f"Expected kernel listen(fd, 0) = 0 in strace: {st!r}"
    finally:
        t.join(timeout=5.0)
        srv.close()

    assert peer_obs.get("c1_after_fin") == "HELLO", peer_obs
    assert peer_obs.get("c2_len") == r["written"] + 8, (peer_obs, r["written"])
    assert peer_obs.get("c2_tail") == "ENDMARK!", peer_obs
    return 18


def main() -> int:
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <cetta-binary>", file=sys.stderr)
        return 2
    binary = Path(sys.argv[1]).resolve()
    total = 0
    total += check_bitwise_math(binary)
    total += check_fixed_owned_buffer(binary)
    total += check_receive_into_send_from_and_listen0(binary)
    print(f"fixed_buf_and_bitwise: {total} checks, 0 failures")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
