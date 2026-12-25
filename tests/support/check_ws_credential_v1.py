#!/usr/bin/env python3
"""Verification of host-authorized scoped credential headers on ws:connect:
reusing (http:credential ALIAS) and verified (http:credential ALIAS HEADER PUBLIC-PREFIX),
host-owned _TRIM=python and multi-scope _URL_PREFIX/_URL_PREFIXES with
http/https <-> ws/wss same-origin correspondence, redirect refusal, TLS wss://,
and reflection protection across handshake headers/errors, close reasons, and
returned text/binary frames across PeTTa, HE, and Prime."""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import shutil
import socket
import ssl
import struct
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

from engine_features import io_providers, languages

WS_GUID = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

FIXTURE_TOKEN = "mm-fixture-999001-AaBbCcDdEeFf001122334455"
FIXTURE_DOTENV_TOKEN = "mm-dotenv-999002-ZzYyXxWwVv998877665544"
FIXTURE_ACCESS_KEY = "ws-fixture-secret-777888999000"

IMPORTS = {
    "petta": (
        "!(import! &self (library io))\n"
        "!(import! &self (library system))\n"
        "!(import! &self (library crypto))\n"
    ),
    "he": (
        "!(import! &self io)\n"
        "!(import! &self system)\n"
        "!(import! &self crypto)\n"
    ),
    "prime": (
        "!(import! &self io)\n"
        "!(import! &self system)\n"
        "!(import! &self crypto)\n"
    ),
}

HELPERS_STD = """
(= (wait-ev $id)
   (case (io:wait $id 5000)
     (((io:event $rid $ev) $ev)
      ($o2 $o2))))
(= (run-req $req)
   (case (io:submit $req)
     (((io:pending $id) (wait-ev $id))
      ($o1 $o1))))
(= (ws-roundtrip $req $msg)
   (case (io:submit $req)
     (((io:pending $c)
       (let $ev0 (wait-ev $c)
         (case $ev0
           (((ws:connected $cc)
             (let $es (run-req (ws:send $c $msg))
               (let $er (run-req (ws:receive $c))
                 (let $ex (run-req (ws:close $c 1000 "done"))
                   (OK $ev0 $es $er $ex)))))
            ($other (CONN-END $other))))))
      ($fail (SUBMIT-FAIL $fail)))))
(= (ws-recv-only $req)
   (case (io:submit $req)
     (((io:pending $c)
       (let $ev0 (wait-ev $c)
         (case $ev0
           (((ws:connected $cc)
             (let $er (run-req (ws:receive $c))
               (let $ex (run-req (ws:close $c 1000 "done"))
                 (RECV $ev0 $er $ex))))
            ($other (CONN-END $other))))))
      ($fail (SUBMIT-FAIL $fail)))))
"""

HELPERS_PRIME = """
(= (wait-ev $id)
   (case (io:wait $id 5000)
     (((io:event $rid $ev) $ev)
      ($o2 $o2))){$rid,$ev,$o2})
(= (run-req $req)
   (case (io:submit $req)
     (((io:pending $id) (wait-ev $id))
      ($o1 $o1))){$id,$o1})
(= (ws-after-conn-rt $c $ev0 $msg)
   (case $ev0
     (((ws:connected $cc)
       (let $es (run-req (ws:send $c $msg))
         (let $er (run-req (ws:receive $c))
           (let $ex (run-req (ws:close $c 1000 "done"))
             (OK $ev0 $es $er $ex)))))
      ($other (CONN-END $other)))){$cc,$other})
(= (ws-roundtrip $req $msg)
   (case (io:submit $req)
     (((io:pending $c)
       (let $ev0 (wait-ev $c)
         (ws-after-conn-rt $c $ev0 $msg)))
      ($fail (SUBMIT-FAIL $fail)))){$c,$fail})
(= (ws-after-conn-recv $c $ev0)
   (case $ev0
     (((ws:connected $cc)
       (let $er (run-req (ws:receive $c))
         (let $ex (run-req (ws:close $c 1000 "done"))
           (RECV $ev0 $er $ex))))
      ($other (CONN-END $other)))){$cc,$other})
(= (ws-recv-only $req)
   (case (io:submit $req)
     (((io:pending $c)
       (let $ev0 (wait-ev $c)
         (ws-after-conn-recv $c $ev0)))
      ($fail (SUBMIT-FAIL $fail)))){$c,$fail})
"""

HELPERS = {
    "petta": HELPERS_STD,
    "he": HELPERS_STD,
    "prime": HELPERS_PRIME,
}


def mstr(text: str) -> str:
    return json.dumps(text)


def recv_exact(sock: socket.socket, count: int) -> bytes | None:
    buf = bytearray()
    while len(buf) < count:
        chunk = sock.recv(count - len(buf))
        if not chunk:
            return None
        buf.extend(chunk)
    return bytes(buf)


def recv_http_request(sock: socket.socket) -> bytes:
    buf = bytearray()
    while b"\r\n\r\n" not in buf:
        chunk = sock.recv(4096)
        if not chunk:
            return bytes(buf)
        buf.extend(chunk)
        if len(buf) > 65536:
            break
    end = buf.index(b"\r\n\r\n") + 4
    return bytes(buf[:end])


def recv_ws_frame(sock: socket.socket) -> tuple[int, bytes] | None:
    hdr = recv_exact(sock, 2)
    if hdr is None:
        return None
    b0, b1 = hdr[0], hdr[1]
    opcode = b0 & 0x0F
    masked = (b1 & 0x80) != 0
    length = b1 & 0x7F
    if length == 126:
        ext = recv_exact(sock, 2)
        if ext is None:
            return None
        (length,) = struct.unpack("!H", ext)
    elif length == 127:
        ext = recv_exact(sock, 8)
        if ext is None:
            return None
        (length,) = struct.unpack("!Q", ext)
    mask = recv_exact(sock, 4) if masked else b""
    if masked and mask is None:
        return None
    payload = recv_exact(sock, length)
    if payload is None:
        return None
    if masked:
        payload = bytes(payload[i] ^ mask[i % 4] for i in range(length))
    return opcode, payload


def send_ws_frame(sock: socket.socket, opcode: int, payload: bytes, fin: bool = True) -> None:
    first = (0x80 if fin else 0x00) | (opcode & 0x0F)
    n = len(payload)
    if n < 126:
        hdr = bytes([first, n])
    elif n <= 0xFFFF:
        hdr = bytes([first, 126]) + struct.pack("!H", n)
    else:
        hdr = bytes([first, 127]) + struct.pack("!Q", n)
    sock.sendall(hdr + payload)


class ControlledWsPeer:
    """Synthetic RFC 6455 peer for raw-wire header capture and reflection tests."""

    def __init__(self, label: str, ssl_context: ssl.SSLContext | None = None, redirect_target: str | None = None):
        self.label = label
        self.ssl_context = ssl_context
        self.redirect_target = redirect_target
        self.records: list[dict[str, object]] = []
        self.lock = threading.Lock()
        self.sock = socket.socket()
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.sock.bind(("127.0.0.1", 0))
        self.sock.listen(32)
        self.port = self.sock.getsockname()[1]
        threading.Thread(target=self._accept, daemon=True).start()

    def clear(self) -> None:
        with self.lock:
            self.records.clear()

    def snapshot(self) -> list[dict[str, object]]:
        with self.lock:
            return list(self.records)

    def _accept(self) -> None:
        while True:
            try:
                conn, _ = self.sock.accept()
            except OSError:
                return
            threading.Thread(target=self._serve, args=(conn,), daemon=True).start()

    def _serve(self, conn: socket.socket) -> None:
        try:
            conn.settimeout(5.0)
            if self.ssl_context is not None:
                conn = self.ssl_context.wrap_socket(conn, server_side=True)
            raw = recv_http_request(conn)
            if not raw.endswith(b"\r\n\r\n"):
                return
            lines = raw[:-4].split(b"\r\n")
            req_line = lines[0].decode("latin1")
            parts = req_line.split(" ")
            path = parts[1] if len(parts) >= 2 else "/"
            headers_lc: dict[str, list[str]] = {}
            for line in lines[1:]:
                if b":" in line:
                    k, v = line.split(b":", 1)
                    headers_lc.setdefault(k.strip().lower().decode("latin1"), []).append(v.strip().decode("latin1"))
            with self.lock:
                self.records.append(
                    {
                        "label": self.label,
                        "path": path,
                        "raw": raw,
                        "headers": headers_lc,
                    }
                )

            if path.endswith("/redirect") and self.redirect_target:
                resp = (
                    f"HTTP/1.1 302 Found\r\n"
                    f"Location: {self.redirect_target}\r\n"
                    f"Content-Length: 0\r\n"
                    f"Connection: close\r\n\r\n"
                ).encode("ascii")
                conn.sendall(resp)
                return

            if path.endswith("/hs-401-clean"):
                body = b"CLEAN-401-BODY-NO-STDOUT"
                conn.sendall(
                    b"HTTP/1.1 401 Unauthorized\r\n"
                    b"Content-Type: text/plain\r\n"
                    + f"Content-Length: {len(body)}\r\nConnection: close\r\n\r\n".encode("ascii")
                    + body
                )
                return

            if path.endswith("/hs-401-status-reflect"):
                resp = (
                    f"HTTP/1.1 401 Bad token {FIXTURE_TOKEN}\r\n"
                    f"Content-Length: 0\r\nConnection: close\r\n\r\n"
                ).encode("utf-8")
                conn.sendall(resp)
                return

            if path.endswith("/hs-401-header-reflect"):
                resp = (
                    f"HTTP/1.1 401 Unauthorized\r\n"
                    f"X-Echo-Secret: {FIXTURE_TOKEN}\r\n"
                    f"Content-Length: 0\r\nConnection: close\r\n\r\n"
                ).encode("utf-8")
                conn.sendall(resp)
                return

            if path.endswith("/hs-401-body-reflect"):
                body = f"invalid-token:{FIXTURE_TOKEN}:end".encode("utf-8")
                mid = len(body) // 2
                conn.sendall(
                    b"HTTP/1.1 401 Unauthorized\r\n"
                    + f"Content-Length: {len(body)}\r\nConnection: close\r\n\r\n".encode("ascii")
                    + body[:mid]
                )
                time.sleep(0.02)
                conn.sendall(body[mid:])
                return

            key = headers_lc.get("sec-websocket-key", [""])[0].encode("ascii")
            accept = base64.b64encode(hashlib.sha1(key + WS_GUID).digest())
            extra_hdr = b""
            if path.endswith("/hs-101-header-reflect"):
                extra_hdr = f"X-Echo-Secret: {FIXTURE_TOKEN}\r\n".encode("utf-8")
            response = (
                b"HTTP/1.1 101 Switching Protocols\r\n"
                b"Upgrade: websocket\r\n"
                b"Connection: Upgrade\r\n"
                b"Sec-WebSocket-Accept: " + accept + b"\r\n"
                + extra_hdr
                + b"\r\n"
            )
            conn.sendall(response)

            if path.endswith("/frame-reflect-text"):
                send_ws_frame(conn, 0x1, f"leaked:{FIXTURE_TOKEN}:end".encode("utf-8"))
                time.sleep(0.2)
                return
            if path.endswith("/frame-reflect-frag"):
                full = f"frag:{FIXTURE_TOKEN}:end".encode("utf-8")
                mid = len(full) // 2
                send_ws_frame(conn, 0x1, full[:mid], fin=False)
                time.sleep(0.02)
                send_ws_frame(conn, 0x0, full[mid:], fin=True)
                time.sleep(0.2)
                return
            if path.endswith("/frame-reflect-binary"):
                send_ws_frame(conn, 0x2, b"\x00BIN:" + FIXTURE_TOKEN.encode("utf-8") + b"\x00")
                time.sleep(0.2)
                return
            if path.endswith("/frame-clean-binary"):
                send_ws_frame(conn, 0x2, b"\x01\x02CLEAN-BIN\x03")
            if path.endswith("/close-reflect"):
                reason = f"bad:{FIXTURE_TOKEN}".encode("utf-8")[:120]
                send_ws_frame(conn, 0x8, struct.pack("!H", 4001) + reason)
                time.sleep(0.2)
                return

            while True:
                frame = recv_ws_frame(conn)
                if frame is None:
                    break
                opcode, payload = frame
                if opcode == 0x1:
                    send_ws_frame(conn, 0x1, payload)
                elif opcode == 0x2:
                    send_ws_frame(conn, 0x2, payload)
                elif opcode == 0x8:
                    send_ws_frame(conn, 0x8, payload[:2] if len(payload) >= 2 else struct.pack("!H", 1000))
                    break
                elif opcode == 0x9:
                    send_ws_frame(conn, 0xA, payload)
        except (OSError, ssl.SSLError):
            pass
        finally:
            try:
                conn.close()
            except OSError:
                pass

    def stop(self) -> None:
        self.sock.close()


def run_case(binary: Path, dialect: str, body: str, env: dict[str, str], work: Path, tag: str) -> str:
    prog = work / f"ws_cred_{dialect}_{tag}.metta"
    prog.write_text(IMPORTS[dialect] + HELPERS[dialect] + body, encoding="utf-8")
    proc = subprocess.run(
        [str(binary.resolve()), "--lang", dialect, str(prog)],
        env=env,
        capture_output=True,
        timeout=30,
    )
    stdout = proc.stdout.decode("utf-8", "surrogateescape")
    stderr = proc.stderr.decode("utf-8", "surrogateescape")
    assert proc.returncode == 0, f"{dialect}/{tag} exit {proc.returncode}\nOUT:\n{stdout}\nERR:\n{stderr}"
    for secret in (FIXTURE_TOKEN, FIXTURE_DOTENV_TOKEN, FIXTURE_ACCESS_KEY):
        assert secret not in stdout, f"{dialect}/{tag}: SECRET LEAKED IN STDOUT: {stdout!r}"
        assert secret not in stderr, f"{dialect}/{tag}: SECRET LEAKED IN STDERR: {stderr!r}"
    return stdout


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--dialect", action="append", choices=sorted(IMPORTS))
    args = parser.parse_args()
    dialects = args.dialect or languages(args.binary.resolve())
    if "ws" not in io_providers(args.binary.resolve()):
        print("SKIP: ws-credential needs the WebSocket client")
        return 0

    unauth_peer = ControlledWsPeer("unauth")
    peer1 = ControlledWsPeer("primary", redirect_target=f"ws://127.0.0.1:{unauth_peer.port}/steal")
    peer2 = ControlledWsPeer("secondary")

    tls_peer = None
    cert_path = None
    checks = 0

    try:
        with tempfile.TemporaryDirectory(prefix="cetta_ws_cred_") as td:
            work = Path(td)
            if shutil.which("openssl"):
                key_path = work / "key.pem"
                cert_path = work / "cert.pem"
                made = subprocess.run(
                    [
                        "openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes",
                        "-keyout", str(key_path), "-out", str(cert_path), "-days", "1",
                        "-subj", "/CN=127.0.0.1", "-addext", "subjectAltName=IP:127.0.0.1",
                    ],
                    capture_output=True,
                )
                assert made.returncode == 0, made.stderr.decode("utf-8", "replace")
                ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
                ctx.load_cert_chain(cert_path, key_path)
                tls_peer = ControlledWsPeer("tls", ssl_context=ctx)

            dotenv_file = work / "fixture.env"
            dotenv_file.write_text(
                f'WS_DOTENV_SECRET="\u3000 {FIXTURE_DOTENV_TOKEN} \u00a0"\n',
                encoding="utf-8",
            )

            p1_http = f"http://127.0.0.1:{peer1.port}/api/v4/"
            p1_ws = f"ws://127.0.0.1:{peer1.port}/api/v4/"
            p2_ws = f"ws://127.0.0.1:{peer2.port}/ws/"
            unauth_ws = f"ws://127.0.0.1:{unauth_peer.port}/api/v4/"

            padded_token = (
                " \t\r\n\u00a0\u1680\u2000\u2003\u2028\u2029\u202f\u205f\u3000\u0085"
                + FIXTURE_TOKEN
                + "\u3000\u200a\u00a0\t\r\n "
            )

            base_env = {k: v for k, v in os.environ.items() if not k.startswith("CETTA_IO_AUTH_")}
            base_env.update(
                {
                    "WS_PLAIN_SECRET": FIXTURE_TOKEN,
                    "WS_PADDED_SECRET": padded_token,
                    "WS_APIKEY_SECRET": FIXTURE_ACCESS_KEY,
                    "WS_DOTENV_SECRET": "unused-initial",
                    "WS_EMPTY_SECRET": "",
                    "WS_ONLY_UNI": "\u00a0\u3000\u2028",
                    "WS_INT_LF": "mm-bad\nsecret",
                    "WS_INT_NBSP": "mm-bad\u00a0secret",
                    # 1. HTTP scope authorizing same-origin ws:// + _TRIM=python
                    "CETTA_IO_AUTH_MM_URL_PREFIX": p1_http,
                    "CETTA_IO_AUTH_MM_HEADER": "Authorization",
                    "CETTA_IO_AUTH_MM_ENV": "WS_PADDED_SECRET",
                    "CETTA_IO_AUTH_MM_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_MM_TRIM": "python",
                    # 2. Multi-scope mixing http:// + explicit ws:// across two origins
                    "CETTA_IO_AUTH_MULTI_URL_PREFIXES": f"{p1_http} {p2_ws}",
                    "CETTA_IO_AUTH_MULTI_HEADER": "Authorization",
                    "CETTA_IO_AUTH_MULTI_ENV": "WS_PADDED_SECRET",
                    "CETTA_IO_AUTH_MULTI_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_MULTI_TRIM": "python",
                    # 3. Explicit WS-only scope (must NOT authorize http:request!)
                    "CETTA_IO_AUTH_WSONLY_URL_PREFIX": p1_ws,
                    "CETTA_IO_AUTH_WSONLY_HEADER": "X-Api-Key",
                    "CETTA_IO_AUTH_WSONLY_ENV": "WS_APIKEY_SECRET",
                    # 4. HTTPS-only scope on peer1's port (must REFUSE plaintext ws:// — no TLS downgrade!)
                    "CETTA_IO_AUTH_HTTPS_ONLY_URL_PREFIX": f"https://127.0.0.1:{peer1.port}/api/v4/",
                    "CETTA_IO_AUTH_HTTPS_ONLY_HEADER": "Authorization",
                    "CETTA_IO_AUTH_HTTPS_ONLY_ENV": "WS_PLAIN_SECRET",
                    "CETTA_IO_AUTH_HTTPS_ONLY_PREFIX": "Bearer ",
                    # 5. Dotenv-fed trimmed WS alias
                    "CETTA_IO_AUTH_WSDOTENV_URL_PREFIX": p1_http,
                    "CETTA_IO_AUTH_WSDOTENV_HEADER": "Authorization",
                    "CETTA_IO_AUTH_WSDOTENV_ENV": "WS_DOTENV_SECRET",
                    "CETTA_IO_AUTH_WSDOTENV_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_WSDOTENV_TRIM": "python",
                    # 6. Misconfigured managed header (Upgrade) — must fail closed on ws:connect
                    "CETTA_IO_AUTH_BAD_MANAGED_URL_PREFIX": p1_http,
                    "CETTA_IO_AUTH_BAD_MANAGED_HEADER": "Upgrade",
                    "CETTA_IO_AUTH_BAD_MANAGED_ENV": "WS_PLAIN_SECRET",
                    "CETTA_IO_AUTH_BAD_MANAGED_PREFIX": "",
                    # 7. Trim failure aliases
                    "CETTA_IO_AUTH_TRIM_EMPTY_URL_PREFIX": p1_http,
                    "CETTA_IO_AUTH_TRIM_EMPTY_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_EMPTY_ENV": "WS_EMPTY_SECRET",
                    "CETTA_IO_AUTH_TRIM_EMPTY_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_EMPTY_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_UNI_URL_PREFIX": p1_http,
                    "CETTA_IO_AUTH_TRIM_UNI_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_UNI_ENV": "WS_ONLY_UNI",
                    "CETTA_IO_AUTH_TRIM_UNI_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_UNI_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_LF_URL_PREFIX": p1_http,
                    "CETTA_IO_AUTH_TRIM_LF_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_LF_ENV": "WS_INT_LF",
                    "CETTA_IO_AUTH_TRIM_LF_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_LF_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_NBSP_URL_PREFIX": p1_http,
                    "CETTA_IO_AUTH_TRIM_NBSP_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_NBSP_ENV": "WS_INT_NBSP",
                    "CETTA_IO_AUTH_TRIM_NBSP_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_NBSP_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_BOGUS_URL_PREFIX": p1_http,
                    "CETTA_IO_AUTH_TRIM_BOGUS_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_BOGUS_ENV": "WS_PLAIN_SECRET",
                    "CETTA_IO_AUTH_TRIM_BOGUS_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_BOGUS_TRIM": "bogus",
                }
            )
            if tls_peer is not None:
                tls_https = f"https://127.0.0.1:{tls_peer.port}/api/v4/"
                tls_http = f"http://127.0.0.1:{tls_peer.port}/api/v4/"
                base_env.update(
                    {
                        # HTTPS scope authorizing same-origin wss://
                        "CETTA_IO_AUTH_MM_TLS_URL_PREFIX": tls_https,
                        "CETTA_IO_AUTH_MM_TLS_HEADER": "Authorization",
                        "CETTA_IO_AUTH_MM_TLS_ENV": "WS_PADDED_SECRET",
                        "CETTA_IO_AUTH_MM_TLS_PREFIX": "Bearer ",
                        "CETTA_IO_AUTH_MM_TLS_TRIM": "python",
                        # Plain http:// scope on TLS port (must REFUSE wss://!)
                        "CETTA_IO_AUTH_HTTP_ON_TLS_URL_PREFIX": tls_http,
                        "CETTA_IO_AUTH_HTTP_ON_TLS_HEADER": "Authorization",
                        "CETTA_IO_AUTH_HTTP_ON_TLS_ENV": "WS_PLAIN_SECRET",
                        "CETTA_IO_AUTH_HTTP_ON_TLS_PREFIX": "Bearer ",
                    }
                )

            for dialect in dialects:
                # 1. Core positive paths:
                #    - http:// scope -> ws:// same origin with 3-arg verified credential + _TRIM=python + plain header
                #    - 1-arg (http:credential "MM") + case-insensitive header name "authorization"
                #    - Multi-scope _URL_PREFIXES across peer1 (via http://) and peer2 (via ws://)
                #    - Empty public prefix "" with WS-only scope
                #    - Query parameter with %2F cursor
                peer1.clear()
                peer2.clear()
                out = run_case(
                    args.binary,
                    dialect,
                    '!(println! (TRIM-PARITY (crypto:env-trimmed-nonempty? "WS_PADDED_SECRET") (crypto:env-trimmed-nonempty? "WS_ONLY_UNI") (crypto:env-trimmed-nonempty? "WS_EMPTY_SECRET")))\n'
                    f'!(println! (ws-roundtrip (ws:connect "{p1_ws}websocket?cursor=a%2Fb" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ") (http:header "X-Client" "ws-test"))))) "hello-mm"))\n'
                    f'!(println! (ws-roundtrip (ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "MM" "authorization" "Bearer "))))) "hello-case"))\n'
                    f'!(println! (ws-roundtrip (ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "MM"))))) "hello-1arg"))\n'
                    f'!(println! (ws-roundtrip (ws:connect "{p2_ws}stream" 5000 65536 ((headers ((http:credential "MULTI" "Authorization" "Bearer "))))) "hello-p2"))\n'
                    f'!(println! (ws-roundtrip (ws:connect "{p1_ws}keyed" 5000 65536 ((headers ((http:credential "WSONLY" "X-Api-Key" ""))))) "hello-key"))\n',
                    base_env,
                    work,
                    "positive_ws",
                )
                assert "(TRIM-PARITY True False False)" in out or "(TRIM-PARITY true false false)" in out, out
                for msg in ("hello-mm", "hello-case", "hello-1arg", "hello-p2", "hello-key"):
                    assert msg in out, f"{dialect}: missing {msg!r} in {out!r}"
                p1_recs = peer1.snapshot()
                p2_recs = peer2.snapshot()
                assert len(p1_recs) == 4 and len(p2_recs) == 1, (len(p1_recs), len(p2_recs))
                expected_auth_line = f"Authorization: Bearer {FIXTURE_TOKEN}\r\n".encode("ascii")
                assert expected_auth_line in p1_recs[0]["raw"]
                assert b"X-Client: ws-test\r\n" in p1_recs[0]["raw"]
                assert expected_auth_line in p1_recs[1]["raw"]
                assert expected_auth_line in p1_recs[2]["raw"]
                assert expected_auth_line in p2_recs[0]["raw"]
                assert f"X-Api-Key: {FIXTURE_ACCESS_KEY}\r\n".encode("ascii") in p1_recs[3]["raw"]
                checks += 6

                # 2. Clean binary frame round-trip with credential + (binary accept)
                peer1.clear()
                out = run_case(
                    args.binary,
                    dialect,
                    f'!(println! (ws-recv-only (ws:connect "{p1_ws}frame-clean-binary" 5000 65536 ((binary accept) (headers ((http:credential "MM" "Authorization" "Bearer ")))))))\n',
                    base_env,
                    work,
                    "clean_binary",
                )
                assert "(ws:binary " in out and "CLEAN-BIN" in out, out
                checks += 1

                # 3. Dotenv override=True supplies Unicode-padded secret to ws:connect
                peer1.clear()
                if dialect == "prime":
                    dotenv_prog = (
                        f'!(let $_l (system:dotenv-load {mstr(str(dotenv_file))} True True "utf-8" ())\n'
                        f'   (println! (ws-roundtrip (ws:connect "{p1_ws}dotenv" 5000 65536 ((headers ((http:credential "WSDOTENV" "Authorization" "Bearer "))))) "dotenv-ok"))){{$_l}}\n'
                    )
                else:
                    dotenv_prog = (
                        f'!(let $_l (system:dotenv-load {mstr(str(dotenv_file))} True True "utf-8" ())\n'
                        f'   (println! (ws-roundtrip (ws:connect "{p1_ws}dotenv" 5000 65536 ((headers ((http:credential "WSDOTENV" "Authorization" "Bearer "))))) "dotenv-ok")))\n'
                    )
                out = run_case(args.binary, dialect, dotenv_prog, base_env, work, "dotenv_ws")
                assert "dotenv-ok" in out, out
                p1_recs = peer1.snapshot()
                assert len(p1_recs) == 1
                assert f"Authorization: Bearer {FIXTURE_DOTENV_TOKEN}\r\n".encode("ascii") in p1_recs[0]["raw"]
                checks += 2

                # 4. TLS wss:// authorized by https:// scope (both option orders) + http:// scope refuses wss://
                if tls_peer is not None and cert_path is not None:
                    tls_wss = f"wss://127.0.0.1:{tls_peer.port}/api/v4/"
                    tls_peer.clear()
                    out = run_case(
                        args.binary,
                        dialect,
                        f'!(println! (ws-roundtrip (ws:connect "{tls_wss}websocket" 5000 65536 ((ca-file {mstr(str(cert_path))}) (headers ((http:credential "MM_TLS" "Authorization" "Bearer "))))) "tls-ok-1"))\n'
                        f'!(println! (ws-roundtrip (ws:connect "{tls_wss}websocket" 5000 65536 ((headers ((http:credential "MM_TLS" "Authorization" "Bearer "))) (ca-file {mstr(str(cert_path))}))) "tls-ok-2"))\n',
                        base_env,
                        work,
                        "tls_wss_ok",
                    )
                    assert "tls-ok-1" in out and "tls-ok-2" in out, out
                    t_recs = tls_peer.snapshot()
                    assert len(t_recs) == 2
                    for rec in t_recs:
                        assert expected_auth_line in rec["raw"]
                    checks += 2

                    # http:// scope MUST refuse wss:// (zero TLS connections!)
                    tls_peer.clear()
                    out = run_case(
                        args.binary,
                        dialect,
                        f'!(println! (io:try-submit (ws:connect "{tls_wss}websocket" 5000 65536 ((ca-file {mstr(str(cert_path))}) (headers ((http:credential "HTTP_ON_TLS" "Authorization" "Bearer ")))))))\n',
                        base_env,
                        work,
                        "http_scope_refuses_wss",
                    )
                    assert ("failed" in out or "outside its host scope" in out) and "pending" not in out, out
                    assert len(tls_peer.snapshot()) == 0
                    checks += 1

                # 5. Redirect refusal on WS upgrade (302 -> unauth_peer must NEVER be followed)
                peer1.clear()
                unauth_peer.clear()
                out = run_case(
                    args.binary,
                    dialect,
                    f'!(println! (ws-recv-only (ws:connect "{p1_ws}redirect" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))))\n',
                    base_env,
                    work,
                    "redirect_refused",
                )
                assert "(ws:failed " in out and "(ws:connected " not in out, out
                assert len(unauth_peer.snapshot()) == 0, "WebSocket upgrade followed a 302 redirect!"
                checks += 1

                # 6. Handshake error & reflection custody:
                #    - Clean 401: fails cleanly and NEVER dumps 401 body to stdout
                out = run_case(
                    args.binary,
                    dialect,
                    f'!(println! (ws-recv-only (ws:connect "{p1_ws}hs-401-clean" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))))\n',
                    base_env,
                    work,
                    "hs_401_clean",
                )
                assert "(ws:failed " in out and "CLEAN-401-BODY-NO-STDOUT" not in out, out
                checks += 1

                #    - 101 response header reflection, 401 status phrase reflection, 401 header reflection
                for tag, ep in [
                    ("hs_101_hdr_reflect", "hs-101-header-reflect"),
                    ("hs_401_status_reflect", "hs-401-status-reflect"),
                    ("hs_401_hdr_reflect", "hs-401-header-reflect"),
                ]:
                    out = run_case(
                        args.binary,
                        dialect,
                        f'!(println! (ws-recv-only (ws:connect "{p1_ws}{ep}" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))))\n',
                        base_env,
                        work,
                        tag,
                    )
                    assert "(ws:failed " in out and "credential-in-response" in out and "(ws:connected " not in out, f"{dialect}/{tag}: {out!r}"
                    checks += 1

                #    - 401 split-chunk body reflection: fails without leaking secret anywhere
                out = run_case(
                    args.binary,
                    dialect,
                    f'!(println! (ws-recv-only (ws:connect "{p1_ws}hs-401-body-reflect" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))))\n',
                    base_env,
                    work,
                    "hs_401_body_reflect",
                )
                assert "(ws:failed " in out and "(ws:connected " not in out, out
                checks += 1

                # 7. Returned frame & Close reason reflection protection:
                #    text frame, fragmented text frame, binary frame, and peer Close frame reason
                for tag, ep, extra_opt in [
                    ("frame_reflect_text", "frame-reflect-text", ""),
                    ("frame_reflect_frag", "frame-reflect-frag", ""),
                    ("frame_reflect_bin", "frame-reflect-binary", "(binary accept) "),
                    ("close_reflect", "close-reflect", ""),
                ]:
                    out = run_case(
                        args.binary,
                        dialect,
                        f'!(println! (ws-recv-only (ws:connect "{p1_ws}{ep}" 5000 65536 ({extra_opt}(headers ((http:credential "MM" "Authorization" "Bearer ")))))))\n',
                        base_env,
                        work,
                        tag,
                    )
                    assert "(ws:failed " in out and "credential-in-response" in out, f"{dialect}/{tag}: {out!r}"
                    assert "(ws:message " not in out and "(ws:binary " not in out, f"{dialect}/{tag}: leaked frame in {out!r}"
                    checks += 1

                # 8. Strict fail-closed refusals (ALL must perform ZERO network connections!)
                refusals = [
                    # TLS downgrade refusal (https:// scope MUST refuse ws:// on same host:port!)
                    ("tls_downgrade_refused", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "HTTPS_ONLY" "Authorization" "Bearer ")))))'),
                    # WS-only scope MUST refuse http:request!
                    ("wsonly_refuses_http", f'(http:request "GET" "{p1_http}posts" ((http:credential "WSONLY" "X-Api-Key" "")) "" 5000 65536 False)'),
                    # Scope / traversal refusals
                    ("unauth_origin", f'(ws:connect "{unauth_ws}websocket" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))'),
                    ("wrong_path", f'(ws:connect "ws://127.0.0.1:{peer1.port}/other/ws" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))'),
                    ("exact_prefix", f'(ws:connect "{p1_ws}" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))'),
                    ("dotdot_mid", f'(ws:connect "{p1_ws}../other" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))'),
                    ("dotdot_trail", f'(ws:connect "{p1_ws}.." 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))'),
                    ("pct2e_path", f'(ws:connect "{p1_ws}%2e%2e/other" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))'),
                    ("double_slash", f'(ws:connect "{p1_ws}/evil" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))'),
                    ("fragment", f'(ws:connect "{p1_ws}websocket#frag" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ")))))'),
                    # Header / prefix / arity / override / managed header refusals
                    ("bad_hdr_name", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "MM" "X-Other" "Bearer ")))))'),
                    ("bad_prefix", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Token ")))))'),
                    ("bad_prefix_nospace", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer")))))'),
                    ("bad_prefix_case", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "MM" "Authorization" "bearer ")))))'),
                    ("bad_arity_2", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "MM" "Authorization")))))'),
                    ("override_plain", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ") (http:header "authorization" "override")))))'),
                    ("dup_cred", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "MM" "Authorization" "Bearer ") (http:credential "MULTI")))))'),
                    ("managed_upgrade", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "BAD_MANAGED" "Upgrade" "")))))'),
                    # Trim refusals
                    ("trim_empty", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "TRIM_EMPTY" "Authorization" "Bearer ")))))'),
                    ("trim_uni_ws", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "TRIM_UNI" "Authorization" "Bearer ")))))'),
                    ("trim_int_lf", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "TRIM_LF" "Authorization" "Bearer ")))))'),
                    ("trim_int_nbsp", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "TRIM_NBSP" "Authorization" "Bearer ")))))'),
                    ("trim_bogus", f'(ws:connect "{p1_ws}websocket" 5000 65536 ((headers ((http:credential "TRIM_BOGUS" "Authorization" "Bearer ")))))'),
                ]
                for tag, req_expr in refusals:
                    peer1.clear()
                    peer2.clear()
                    unauth_peer.clear()
                    out = run_case(args.binary, dialect, f"!(println! (io:try-submit {req_expr}))\n", base_env, work, tag)
                    assert (
                        "failed" in out
                        or "outside its host scope" in out
                        or "overridden or duplicated" in out
                        or "custom WebSocket headers" in out
                        or "http:header" in out
                    ) and "pending" not in out, f"{dialect}/{tag}: {out!r}"
                    assert len(peer1.snapshot()) == 0 and len(peer2.snapshot()) == 0 and len(unauth_peer.snapshot()) == 0, (
                        f"{dialect}/{tag}: made unexpected connection!"
                    )
                    checks += 1
    finally:
        peer1.stop()
        peer2.stop()
        unauth_peer.stop()
        if tls_peer is not None:
            tls_peer.stop()

    print(f"ws credential: {checks} checks ({','.join(dialects)}), 0 failures")
    return 0


if __name__ == "__main__":
    sys.exit(main())
