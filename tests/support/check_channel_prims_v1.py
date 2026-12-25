#!/usr/bin/env python3
"""Verify native channel primitives across HE, PeTTa, and Prime dialects:
  1. lib/crypto: crypto:compare-digest, crypto:env-trimmed-nonempty?,
     crypto:env-trimmed-compare-digest (constant-time C, zero secret atoms)
  2. lib/io: opt-in (http:binary) -> (http:bytes-response STATUS BYTES) with
     embedded NUL preservation, default http:request unchanged, credential
     reflection still blocked even after NUL
  3. lib/io: client & accepted-server (ws:ping CONN [PAYLOAD]) -> (ws:ping-sent CONN)
     delivering real RFC 6455 Ping frames (opcode 0x9) and refusing >125 bytes
  4. lib/io: io:sleep takes the time asked and answers ()
  5. lib/io: an HTTP header with an empty value is sent
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import hmac
import http.server
import os
import resource
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

from engine_features import io_providers, languages

WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
VMEM_LIMIT = 4 * 1024 * 1024 * 1024


def _limit_vmem() -> None:
    resource.setrlimit(resource.RLIMIT_AS, (VMEM_LIMIT, VMEM_LIMIT))


def run_cetta(binary: Path, dialect: str, code: str, env_extra: dict[str, str] | None = None,
              timeout: float = 20.0) -> subprocess.CompletedProcess[str]:
    cmd = [str(binary), "--lang", dialect]
    if dialect == "petta":
        cmd += ["--profile", "extended"]
    cmd.append("/dev/stdin")
    env = os.environ.copy()
    for k in ("http_proxy", "https_proxy", "HTTP_PROXY", "HTTPS_PROXY", "all_proxy", "ALL_PROXY"):
        env.pop(k, None)
    if env_extra:
        env.update(env_extra)
    return subprocess.run(
        cmd, input=code, text=True, capture_output=True, env=env,
        timeout=timeout, preexec_fn=_limit_vmem,
    )


def parse_lines(dialect: str, stdout: str) -> list[str]:
    out = []
    for ln in stdout.splitlines():
        s = ln.strip()
        if not s:
            continue
        if dialect in ("he", "prime") and s.startswith("[") and s.endswith("]"):
            s = s[1:-1]
        out.append(s)
    return out


def bool_str(dialect: str, val: bool) -> str:
    if dialect == "petta":
        return "true" if val else "false"
    return "True" if val else "False"


def test_crypto_primitives(binary: Path) -> tuple[int, int]:
    checks = 0
    failures = 0

    def check(label: str, cond: bool, detail: object = "") -> None:
        nonlocal checks, failures
        checks += 1
        if not cond:
            failures += 1
            print(f"FAIL {label}: {detail}", file=sys.stderr)

    sentinel_secret = "CANARY_SECRET_NEVER_LEAK_918273645"

    for dialect in languages(binary):
        t_lit = bool_str(dialect, True)
        f_lit = bool_str(dialect, False)
        imp = "!(import! &self (library crypto))\n!(import! &self (library str))\n"
        if dialect == "prime":
            imp = "(scope:profile lexical-fresh per-call reference)\n" + imp
        nul_expr = "(str:from-python-codepoints (0))"
        b_eq = "(str:from-python-codepoints (0 1 2 0 127))"
        b_neq = "(str:from-python-codepoints (0 1 2 0 126))"
        b_short = "(str:from-python-codepoints (0 1 2))"
        b_long = "(str:from-python-codepoints (0 1 2 0))"

        code = imp + f"""
!(crypto:compare-digest "" "")
!(crypto:compare-digest "abc" "abc")
!(crypto:compare-digest "abc" "abd")
!(crypto:compare-digest "abc" "ab")
!(crypto:compare-digest "ab" "abc")
!(crypto:compare-digest "café" "café")
!(crypto:compare-digest "café" "cafe")
!(crypto:compare-digest {b_eq} {b_eq})
!(crypto:compare-digest {b_eq} {b_neq})
!(crypto:compare-digest {b_short} {b_long})
!(crypto:compare-digest 123 "123")
!(crypto:compare-digest foo "foo")
!(crypto:env-trimmed-nonempty? "CETTA_TEST_UNSET_SECRET_XYZ")
!(crypto:env-trimmed-nonempty? "CETTA_TEST_EMPTY_SECRET")
!(crypto:env-trimmed-nonempty? "CETTA_TEST_WS_ONLY_SECRET")
!(crypto:env-trimmed-nonempty? "CETTA_TEST_PADDED_SECRET")
!(crypto:env-trimmed-nonempty? "CETTA_TEST_INTERNAL_WS_SECRET")
!(crypto:env-trimmed-nonempty? "")
!(crypto:env-trimmed-nonempty? "BAD=NAME")
!(crypto:env-trimmed-nonempty? (str:concat "FOO" {nul_expr}))
!(crypto:env-trimmed-nonempty? 42)
!(crypto:env-trimmed-compare-digest "CETTA_TEST_UNSET_SECRET_XYZ" "")
!(crypto:env-trimmed-compare-digest "CETTA_TEST_EMPTY_SECRET" "")
!(crypto:env-trimmed-compare-digest "CETTA_TEST_WS_ONLY_SECRET" "")
!(crypto:env-trimmed-compare-digest "CETTA_TEST_PADDED_SECRET" "{sentinel_secret}")
!(crypto:env-trimmed-compare-digest "CETTA_TEST_PADDED_SECRET" " {sentinel_secret}")
!(crypto:env-trimmed-compare-digest "CETTA_TEST_PADDED_SECRET" "CANARY_SECRET_NEVER_LEAK_918273646")
!(crypto:env-trimmed-compare-digest "CETTA_TEST_PADDED_SECRET" (str:concat "{sentinel_secret}" {nul_expr}))
!(crypto:env-trimmed-compare-digest "CETTA_TEST_INTERNAL_WS_SECRET" "part one\\tpart two")
!(crypto:env-trimmed-compare-digest "CETTA_TEST_INTERNAL_WS_SECRET" "part one part two")
!(crypto:env-trimmed-compare-digest (str:concat "CETTA_TEST_PADDED_SECRET" {nul_expr}) "{sentinel_secret}")
!(crypto:env-trimmed-compare-digest "CETTA_TEST_PADDED_SECRET" 99)
"""
        env_extra = {
            "CETTA_TEST_EMPTY_SECRET": "",
            "CETTA_TEST_WS_ONLY_SECRET": " \t\r\n\u00a0\u2003\u3000 ",
            "CETTA_TEST_PADDED_SECRET": f"\u00a0\t {sentinel_secret} \u3000\r\n",
            "CETTA_TEST_INTERNAL_WS_SECRET": "  part one\tpart two  ",
        }
        proc = run_cetta(binary, dialect, code, env_extra=env_extra)
        check(f"{dialect} crypto rc==0", proc.returncode == 0, proc.stderr)
        check(f"{dialect} crypto zero secret leak stdout", sentinel_secret not in proc.stdout, proc.stdout)
        check(f"{dialect} crypto zero secret leak stderr", sentinel_secret not in proc.stderr, proc.stderr)
        results = parse_lines(dialect, proc.stdout)[-32:]
        expected = [
            t_lit, t_lit, f_lit, f_lit, f_lit, t_lit, f_lit,
            t_lit, f_lit, f_lit,
            "FAILED", "FAILED",
            f_lit, f_lit, f_lit, t_lit, t_lit, f_lit, f_lit,
            "FAILED", "FAILED",
            f_lit, f_lit, f_lit, t_lit, f_lit, f_lit, f_lit,
            t_lit, f_lit,
            "FAILED", "FAILED",
        ]
        check(f"{dialect} crypto result count", len(results) == len(expected), (len(results), results))
        for idx, (got, exp) in enumerate(zip(results, expected)):
            if exp == "FAILED":
                check(f"{dialect} crypto[{idx}] invalid-argument",
                      "crypto:failed" in got and "crypto:invalid-argument" in got, got)
            else:
                check(f"{dialect} crypto[{idx}] == {exp}", got == exp, f"got={got!r} exp={exp!r}")

    # Differential check vs CPython 3.12 hmac.compare_digest over all 256 raw byte values
    all_bytes = bytes(range(256))
    flipped = bytearray(all_bytes)
    flipped[128] ^= 1
    assert hmac.compare_digest(all_bytes, all_bytes) is True
    assert hmac.compare_digest(all_bytes, bytes(flipped)) is False
    b_nums = " ".join(str(b) for b in all_bytes)
    f_nums = " ".join(str(b) for b in flipped)
    diff_code = f"""
!(import! &self (library crypto))
!(import! &self (library str))
!(crypto:compare-digest (str:from-bytes ({b_nums})) (str:from-bytes ({b_nums})))
!(crypto:compare-digest (str:from-bytes ({b_nums})) (str:from-bytes ({f_nums})))
"""
    proc = run_cetta(binary, "petta", diff_code)
    res = parse_lines("petta", proc.stdout)[-2:]
    check("petta 256-byte compare-digest differential", res == ["true", "false"], res)
    return checks, failures


def test_http_binary(binary: Path) -> tuple[int, int]:
    checks = 0
    failures = 0

    def check(label: str, cond: bool, detail: object = "") -> None:
        nonlocal checks, failures
        checks += 1
        if not cond:
            failures += 1
            print(f"FAIL {label}: {detail}", file=sys.stderr)

    png_payload = (
        b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR\x00\x00\x00\x01"
        b"\x00\xff\xfe\x80\x7f\x01\x00END"
    )
    cred_secret = "TOP_SECRET_CRED_HEADER_VALUE_777"
    reflected_after_nul = b"\x00\x01\x02" + cred_secret.encode("ascii") + b"\x00tail"

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt: str, *args: object) -> None:
            pass

        def do_GET(self) -> None:
            if self.path == "/bin/png":
                self.send_response(200)
                self.send_header("Content-Type", "image/png")
                self.send_header("X-Probe", "nul-ok")
                self.send_header("Content-Length", str(len(png_payload)))
                self.end_headers()
                self.wfile.write(png_payload)
            elif self.path == "/bin/reflect":
                self.send_response(200)
                self.send_header("Content-Type", "application/octet-stream")
                self.send_header("Content-Length", str(len(reflected_after_nul)))
                self.end_headers()
                self.wfile.write(reflected_after_nul)
            else:
                self.send_response(404)
                self.end_headers()

    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    port = srv.server_address[1]
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    try:
        base = f"http://127.0.0.1:{port}"
        with tempfile.TemporaryDirectory() as td:
            out_bin = Path(td) / "out.png"
            save_path = Path(td) / "dummy.bin"
            env_extra = {
                "CETTA_IO_AUTH_TESTBIN_URL_PREFIX": f"{base}/bin/",
                "CETTA_IO_AUTH_TESTBIN_HEADER": "Authorization",
                "CETTA_IO_AUTH_TESTBIN_ENV": "TEST_BIN_CRED_VAL",
                "CETTA_IO_AUTH_TESTBIN_PREFIX": "Bearer ",
                "TEST_BIN_CRED_VAL": cred_secret,
            }
            for dialect in languages(binary):
                if out_bin.exists():
                    out_bin.unlink()
                hdr = "(scope:profile lexical-fresh per-call reference)\n" if dialect == "prime" else ""
                preamble = hdr + """
!(import! &self (library io))
!(import! &self (library str))
!(import! &self (library fs))

(= (run-req $req)
   (case (io:try-submit $req)
     (((io:pending $id)
       (case (io:wait-ready $id 5000)
         (((io:ready $ids)
           (case (io:http-head $id)
             (($h (case (io:poll $id) (($e ($h $e))))))))
          ($o $o))))
      ($other $other))))
"""
                # 1) Default http:request (no http:binary) still refuses NUL
                p0 = run_cetta(binary, dialect, preamble +
                               f'!(run-req (http:request "GET" "{base}/bin/png" () "" 5000 65536 False))\n',
                               env_extra=env_extra)
                r0 = parse_lines(dialect, p0.stdout)[-1]
                check(f"{dialect} default http:request still refuses NUL",
                      "non-text-response" in r0, (p0.returncode, r0, p0.stderr))

                # 2) Opt-in http:binary succeeds with NUL bytes & exact length + headers
                p1 = run_cetta(binary, dialect, preamble + f"""
!(case (run-req (http:request "GET" "{base}/bin/png" () "" 5000 65536 False (http:timeouts 5000 5000 5000) (http:binary)))
   ((($head (io:event $eid (http:bytes-response $st $b)))
     (case (fs:open-write "{out_bin}" ("create" "truncate") 420)
       (((NativeHandle $k $i)
         (case (fs:write-all (NativeHandle $k $i) $b)
           (($w (case (fs:close (NativeHandle $k $i))
                  (($c (BinOk $st (str:byte-length $b) $head))))))))
        ($fe $fe))))
    ($other $other)))
""", env_extra=env_extra)
                r1 = parse_lines(dialect, p1.stdout)[-1]
                check(f"{dialect} opt-in http:binary rc==0", p1.returncode == 0, p1.stderr)
                check(f"{dialect} opt-in http:binary returns exact len + head",
                      f"(BinOk 200 {len(png_payload)} " in r1 and '"image/png"' in r1 and '"nul-ok"' in r1,
                      r1)
                check(f"{dialect} opt-in http:binary exact bytes written",
                      out_bin.exists() and out_bin.read_bytes() == png_payload,
                      out_bin.read_bytes() if out_bin.exists() else "missing")

                # 3) Opt-in http:binary STILL blocks credential-in-response even after embedded NUL
                p2 = run_cetta(binary, dialect, preamble +
                               f'!(run-req (http:request "GET" "{base}/bin/reflect" ((http:credential "TESTBIN")) "" 5000 65536 False (http:binary)))\n',
                               env_extra=env_extra)
                r2 = parse_lines(dialect, p2.stdout)[-1]
                check(f"{dialect} http:binary no cred leak", cred_secret not in p2.stdout, p2.stdout)
                check(f"{dialect} opt-in http:binary still blocks credential-in-response after NUL",
                      "credential-in-response" in r2, r2)

                # 4) http:save + http:binary mutually exclusive & duplicate http:binary refused
                p3 = run_cetta(binary, dialect, preamble +
                               f'!(io:try-submit (http:request "GET" "{base}/bin/png" () "" 5000 65536 False (http:save "{save_path}") (http:binary)))\n'
                               f'!(io:try-submit (http:request "GET" "{base}/bin/png" () "" 5000 65536 False (http:binary) (http:binary)))\n',
                               env_extra=env_extra)
                r34 = parse_lines(dialect, p3.stdout)[-2:]
                check(f"{dialect} http:save + http:binary mutually exclusive",
                      r34[0] == "(io:failed)" or "each at most once" in r34[0], r34)
                check(f"{dialect} duplicate http:binary refused",
                      r34[1] == "(io:failed)" or "each at most once" in r34[1], r34)
    finally:
        srv.shutdown()
        srv.server_close()

    return checks, failures


def _ws_recv_exact(conn: socket.socket, n: int) -> bytes | None:
    buf = bytearray()
    while len(buf) < n:
        try:
            chunk = conn.recv(n - len(buf))
        except OSError:
            return None
        if not chunk:
            return None
        buf.extend(chunk)
    return bytes(buf)


def _ws_read_frame(conn: socket.socket) -> tuple[int, bytes] | None:
    hdr = _ws_recv_exact(conn, 2)
    if not hdr:
        return None
    opcode = hdr[0] & 0x0F
    masked = bool(hdr[1] & 0x80)
    length = hdr[1] & 0x7F
    if length == 126:
        ext = _ws_recv_exact(conn, 2)
        if not ext:
            return None
        length = struct.unpack("!H", ext)[0]
    elif length == 127:
        ext = _ws_recv_exact(conn, 8)
        if not ext:
            return None
        length = struct.unpack("!Q", ext)[0]
    mask = _ws_recv_exact(conn, 4) if masked else b""
    if masked and len(mask) != 4:
        return None
    payload = _ws_recv_exact(conn, length) if length else b""
    if payload is None:
        return None
    if masked:
        payload = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
    return opcode, payload


def _ws_encode_frame(opcode: int, payload: bytes, masked: bool = False) -> bytes:
    header = bytearray([0x80 | (opcode & 0x0F)])
    n = len(payload)
    mask_bit = 0x80 if masked else 0x00
    if n < 126:
        header.append(mask_bit | n)
    elif n < 65536:
        header.append(mask_bit | 126)
        header.extend(struct.pack("!H", n))
    else:
        header.append(mask_bit | 127)
        header.extend(struct.pack("!Q", n))
    if masked:
        mask = b"\x12\x34\x56\x78"
        header.extend(mask)
        payload = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
    return bytes(header) + payload


def test_ws_ping(binary: Path) -> tuple[int, int]:
    checks = 0
    failures = 0

    def check(label: str, cond: bool, detail: object = "") -> None:
        nonlocal checks, failures
        checks += 1
        if not cond:
            failures += 1
            print(f"FAIL {label}: {detail}", file=sys.stderr)

    # 1) Client-side ws:ping against controlled pure-stdlib RFC 6455 server
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", 0))
    srv.listen(8)
    srv.settimeout(0.2)
    port = srv.getsockname()[1]
    pings_seen: list[bytes] = []
    texts_seen: list[str] = []
    lock = threading.Lock()
    stop_flag = threading.Event()

    def serve() -> None:
        while not stop_flag.is_set():
            try:
                conn, _ = srv.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            conn.settimeout(5.0)
            try:
                buf = bytearray()
                while b"\r\n\r\n" not in buf:
                    c = conn.recv(4096)
                    if not c:
                        return
                    buf.extend(c)
                head = bytes(buf).split(b"\r\n\r\n", 1)[0].decode("latin1")
                key = ""
                for ln in head.split("\r\n")[1:]:
                    if ln.lower().startswith("sec-websocket-key:"):
                        key = ln.split(":", 1)[1].strip()
                accept = base64.b64encode(hashlib.sha1((key + WS_GUID).encode()).digest()).decode()
                conn.sendall((
                    "HTTP/1.1 101 Switching Protocols\r\n"
                    "Upgrade: websocket\r\n"
                    "Connection: Upgrade\r\n"
                    f"Sec-WebSocket-Accept: {accept}\r\n\r\n"
                ).encode())
                while not stop_flag.is_set():
                    fr = _ws_read_frame(conn)
                    if fr is None:
                        break
                    op, pl = fr
                    if op == 0x9:
                        with lock:
                            pings_seen.append(pl)
                        conn.sendall(_ws_encode_frame(0xA, pl))
                    elif op == 0x1:
                        txt = pl.decode("utf-8")
                        with lock:
                            texts_seen.append(txt)
                        conn.sendall(_ws_encode_frame(0x1, f"echo:{txt}".encode()))
                    elif op == 0x8:
                        conn.sendall(_ws_encode_frame(0x8, pl[:2]))
                        break
            finally:
                conn.close()

    t = threading.Thread(target=serve, daemon=True)
    t.start()
    try:
        url = f"ws://127.0.0.1:{port}/ws"
        too_long = "x" * 126
        for dialect in languages(binary):
            with lock:
                pings_seen.clear()
                texts_seen.clear()
            hdr = "(scope:profile lexical-fresh per-call reference)\n" if dialect == "prime" else ""
            code = hdr + f"""
!(import! &self (library io))
(= (await $req)
   (case (io:submit $req)
     (((io:pending $id) (io:wait $id 5000))
      ($o $o))))
!(case (await (ws:connect "{url}" 5000 65536))
   (((io:event $eid (ws:connected $c))
     (case (await (ws:ping $c))
       (($p1 (case (await (ws:ping $c "hb-42"))
               (($p2 (case (await (ws:send $c "after-ping"))
                       (($s1 (case (await (ws:receive $c))
                               (($r1 (case (await (ws:close $c 1000 "bye"))
                                       (($cl ($p1 $p2 $s1 $r1 $cl)))))))))))))))))
    ($other $other)))
"""
            proc = run_cetta(binary, dialect, code)
            check(f"{dialect} ws:ping rc==0", proc.returncode == 0, proc.stderr)
            out = parse_lines(dialect, proc.stdout)[-1]
            check(f"{dialect} ws:ping empty + payload + send/recv/close",
                  out.count("(ws:ping-sent ") == 2 and
                  "(ws:message " in out and '"echo:after-ping"' in out and "(ws:closed " in out,
                  out)
            with lock:
                check(f"{dialect} server observed RFC6455 Ping frames",
                      pings_seen == [b"", b"hb-42"] and texts_seen == ["after-ping"],
                      (pings_seen, texts_seen))
            refuse_code = hdr + f"""
!(import! &self (library io))
(= (await $req)
   (case (io:submit $req)
     (((io:pending $id) (io:wait $id 5000))
      ($o $o))))
!(case (await (ws:connect "{url}" 5000 65536))
   (((io:event $eid (ws:connected $c))
     (case (io:try-submit (ws:ping $c "{too_long}"))
       (($p3 (case (await (ws:close $c 1000 "bye")) (($cl $p3)))))))
    ($other $other)))
"""
            p_ref = run_cetta(binary, dialect, refuse_code)
            out_ref = parse_lines(dialect, p_ref.stdout)[-1]
            check(f"{dialect} ws:ping >125 bytes refused",
                  out_ref == "(io:failed)" or "payload at most 125 bytes" in out_ref,
                  out_ref)
    finally:
        stop_flag.set()
        srv.close()
        t.join(timeout=2.0)

    # 2) Accepted server-side ws:ping (CeTTa ws:listen + ws:accept -> ws:ping)
    srv_code = """
!(import! &self (library io))
!(import! &self (library str))
!(import! &self (library system))
(= (await $req)
   (case (io:try-submit $req)
     (((io:pending $id) (io:try-wait $id 5000))
      ($o $o))))
!(case (await (ws:listen "127.0.0.1" 0 65536 4 0))
   (((io:event $lid (ws:listening $l $port))
     (case (system:write stdout (str:concat (str:number->string $port) "\\n"))
       (($w (case (await (ws:accept $l))
              (((io:event $aid (ws:accepted $c $tgt $peer $hdrs))
                (case (await (ws:ping $c "srv-ping"))
                  (($p (case (await (ws:receive $c))
                         (($r (case (await (ws:close $c 1000 "done"))
                                (($cl (case (await (ws:stop $l))
                                        (($st ($p $r $cl $st))))))))))))))
               ($o $o)))))))
    ($o $o)))
"""
    proc = subprocess.Popen(
        [str(binary), "--lang", "petta", "--profile", "extended", "/dev/stdin"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, preexec_fn=_limit_vmem,
    )
    assert proc.stdin and proc.stdout
    proc.stdin.write(srv_code)
    proc.stdin.close()
    port_line = ""
    for _ in range(10):
        ln = proc.stdout.readline().strip()
        if ln.isdigit():
            port_line = ln
            break
    check("server ws:listen printed port", port_line.isdigit(), port_line)
    if port_line.isdigit():
        sock = socket.create_connection(("127.0.0.1", int(port_line)), timeout=5.0)
        sock.settimeout(5.0)
        try:
            key = base64.b64encode(b"0123456789abcdef").decode()
            sock.sendall((
                f"GET /test HTTP/1.1\r\nHost: 127.0.0.1:{port_line}\r\n"
                f"Upgrade: websocket\r\nConnection: Upgrade\r\n"
                f"Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: 13\r\n\r\n"
            ).encode())
            rbuf = bytearray()
            while b"\r\n\r\n" not in rbuf:
                rbuf.extend(sock.recv(4096))
            fr = _ws_read_frame(sock)
            check("client received server ws:ping opcode 0x9", fr == (0x9, b"srv-ping"), fr)
            sock.sendall(_ws_encode_frame(0xA, b"srv-ping", masked=True))
            sock.sendall(_ws_encode_frame(0x1, b"pong-ok", masked=True))
            cl_fr = _ws_read_frame(sock)
            check("client received server close", cl_fr is not None and cl_fr[0] == 0x8, cl_fr)
            sock.sendall(_ws_encode_frame(0x8, struct.pack("!H", 1000), masked=True))
        finally:
            sock.close()
    assert proc.stderr is not None
    rest_out = proc.stdout.read()
    err = proc.stderr.read()
    proc.wait(timeout=10.0)
    check("server ws:ping rc==0", proc.returncode == 0, err)
    check("server ws:ping completed ws:ping-sent + message",
          "(ws:ping-sent " in rest_out and '"pong-ok"' in rest_out, rest_out)
    return checks, failures


def test_sleep(binary: Path) -> tuple[int, int]:
    failures = 0
    for dialect in languages(binary):
        imp = "!(import! &self (library io))\n"
        if dialect == "prime":
            imp = "(scope:profile lexical-fresh per-call reference)\n" + imp
        spent = []
        for wait in (0, 400):
            start = time.monotonic()
            out = run_cetta(binary, dialect, imp + "!(io:sleep %d)\n" % wait)
            spent.append(time.monotonic() - start)
            answers = parse_lines(dialect, out.stdout)
            if answers[-1:] != ["()"]:
                failures += 1
                print(f"FAIL io:sleep {wait} in {dialect}: {answers} {out.stderr[-300:]}", file=sys.stderr)
        if spent[1] < 0.4:
            failures += 1
            print(f"FAIL io:sleep 400 in {dialect} took {spent[1]:.3f} s", file=sys.stderr)
    return 3 * len(languages(binary)), failures


def test_empty_header(binary: Path) -> tuple[int, int]:
    seen: list[object] = []

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt: str, *args: object) -> None:
            pass

        def do_GET(self) -> None:
            seen.append((self.headers.get("X-Empty"), self.headers.get("X-Full")))
            self.send_response(204)
            self.end_headers()

    srv = http.server.HTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    failures = 0
    try:
        for dialect in languages(binary):
            imp = "!(import! &self (library io))\n"
            if dialect == "prime":
                imp = "(scope:profile lexical-fresh per-call reference)\n" + imp
            seen.clear()
            request = ('(http:request "GET" "http://127.0.0.1:%d/" ((http:header "X-Empty" "") (http:header "X-Full" "v")) "" 5000 65536)'
                       % srv.server_address[1])
            run_cetta(binary, dialect, imp + "!(let (io:pending $id) (io:submit %s) (io:wait $id 5000))\n" % request)
            if seen != [("", "v")]:
                failures += 1
                print(f"FAIL empty header in {dialect}: {seen}", file=sys.stderr)
    finally:
        srv.shutdown()
    return 3, failures


def test_wait_on_ids(binary: Path) -> tuple[int, int]:
    """A set's answer is seen while another request's, outside it, waits unread."""
    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt: str, *args: object) -> None:
            pass

        def do_GET(self) -> None:
            time.sleep(0.3 if self.path == "/later" else 0)
            self.send_response(204)
            self.end_headers()

    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    failures = 0
    get = '(io:submit (http:request "GET" "http://127.0.0.1:%d/%%s" () "" 5000 65536))' % srv.server_address[1]
    program = ("!(let (io:pending $one) %s (let (io:pending $two) %s (let $first (io:wait-ready $one 5000)\n"
               "   (case (io:wait-ready (io:ids $two) 5000) (((io:ready ($id)) (== $id $two)) ($other $other))))))\n" % (get % "first", get % "later"))
    try:
        for dialect in languages(binary):
            imp = "!(import! &self (library io))\n"
            if dialect == "prime":
                imp = "(scope:profile lexical-fresh per-call reference)\n" + imp
            out = run_cetta(binary, dialect, imp + program)
            answers = parse_lines(dialect, out.stdout)
            if [a.lower().strip("[]") for a in answers[-1:]] != ["true"]:
                failures += 1
                print(f"FAIL waiting on a set of ids in {dialect}: {answers} {out.stderr[-300:]}", file=sys.stderr)
    finally:
        srv.shutdown()
    return 3, failures


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("binary", type=Path)
    args = ap.parse_args()
    binary = args.binary.resolve()
    total_c = 0
    total_f = 0
    for fn, provider in ((test_crypto_primitives, None), (test_http_binary, "http"),
                         (test_ws_ping, "ws"), (test_sleep, None),
                         (test_empty_header, "http"), (test_wait_on_ids, "http")):
        if provider and provider not in io_providers(binary):
            print(f"SKIP: {fn.__name__} needs the provider {provider}")
            continue
        c, f = fn(binary)
        total_c += c
        total_f += f
    print(f"channel prims: {total_c} checks, {total_f} failures")
    return 0 if total_f == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
