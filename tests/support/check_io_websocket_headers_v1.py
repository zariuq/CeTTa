#!/usr/bin/env python3
"""Controlled raw-wire qualification of custom WebSocket upgrade headers and TLS options."""

import argparse
import base64
import hashlib
import json
import re
import shutil
import socket
import ssl
import struct
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

from engine_features import io_providers

WS_GUID = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
PROGRAM_HEAD = "!(import! &self (library io))\n!(import! &self (library str))\n"


def recv_exact(sock, count):
    buf = bytearray()
    while len(buf) < count:
        chunk = sock.recv(count - len(buf))
        if not chunk:
            return None
        buf.extend(chunk)
    return bytes(buf)


def recv_http_request(sock):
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


def recv_ws_frame(sock):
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


def send_ws_frame(sock, opcode, payload):
    n = len(payload)
    if n < 126:
        hdr = bytes([0x80 | opcode, n])
    elif n <= 0xFFFF:
        hdr = bytes([0x80 | opcode, 126]) + struct.pack("!H", n)
    else:
        hdr = bytes([0x80 | opcode, 127]) + struct.pack("!Q", n)
    sock.sendall(hdr + payload)


class RawWsPeer:
    """Controlled RFC 6455 peer capturing exact raw upgrade header bytes."""

    def __init__(self, ssl_context=None, required_auth=None):
        self.ssl_context = ssl_context
        self.required_auth = required_auth
        self.records = []
        self.lock = threading.Lock()
        self.sock = socket.socket()
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.sock.bind(("127.0.0.1", 0))
        self.sock.listen(16)
        self.port = self.sock.getsockname()[1]
        threading.Thread(target=self._accept, daemon=True).start()

    def _accept(self):
        while True:
            try:
                conn, _ = self.sock.accept()
            except OSError:
                return
            threading.Thread(target=self._serve, args=(conn,), daemon=True).start()

    def _serve(self, conn):
        try:
            conn.settimeout(5.0)
            if self.ssl_context is not None:
                conn = self.ssl_context.wrap_socket(conn, server_side=True)
            raw = recv_http_request(conn)
            if not raw.endswith(b"\r\n\r\n"):
                return
            lines = raw[:-4].split(b"\r\n")
            req_line = lines[0].decode("latin1")
            path = req_line.split(" ")[1] if len(req_line.split(" ")) >= 2 else "/"
            header_lines = lines[1:]
            headers_lc = {}
            for line in header_lines:
                if b":" in line:
                    k, v = line.split(b":", 1)
                    headers_lc.setdefault(k.strip().lower().decode("latin1"), []).append(v.strip().decode("latin1"))

            with self.lock:
                self.records.append({
                    "path": path,
                    "raw": raw,
                    "lines": header_lines,
                    "headers": headers_lc,
                })

            if path == "/auth" and self.required_auth is not None:
                auth_vals = headers_lc.get("authorization", [])
                if auth_vals != [self.required_auth]:
                    conn.sendall(b"HTTP/1.1 401 Unauthorized\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
                    return

            key = headers_lc.get("sec-websocket-key", [""])[0].encode("ascii")
            accept = base64.b64encode(hashlib.sha1(key + WS_GUID).digest())
            proto = headers_lc.get("sec-websocket-protocol", [])
            extra = b""
            if proto:
                extra = b"Sec-WebSocket-Protocol: " + proto[0].encode("ascii") + b"\r\n"
            response = (
                b"HTTP/1.1 101 Switching Protocols\r\n"
                b"Upgrade: websocket\r\n"
                b"Connection: Upgrade\r\n"
                b"Sec-WebSocket-Accept: " + accept + b"\r\n"
                + extra + b"\r\n"
            )
            conn.sendall(response)

            while True:
                frame = recv_ws_frame(conn)
                if frame is None:
                    break
                opcode, payload = frame
                if opcode == 0x1:
                    send_ws_frame(conn, 0x1, payload)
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

    def pop_last(self):
        with self.lock:
            return self.records[-1] if self.records else None

    def stop(self):
        self.sock.close()


def run_metta(binary, directory, body):
    program = Path(directory) / "case.metta"
    program.write_text(PROGRAM_HEAD + body + "\n", encoding="utf-8")
    res = subprocess.run([str(binary), "--lang", "petta", "--no-results", str(program)],
                         capture_output=True, encoding="utf-8", errors="replace", timeout=30)
    lines = [line for line in res.stdout.splitlines() if line.startswith("(RESULT")]
    return res, lines


def normalize(line):
    return re.sub(r"\(io:event \d+ \((ws:[a-z]+) \d+", lambda m: "(io:event ? (%s ?" % m.group(1), line)


def echo_program(url, options_expr="", msg="ping-hello"):
    opt = (" " + options_expr) if options_expr else ""
    return (
        f'!(let* (((io:pending $c) (io:submit (ws:connect "{url}" 5000 65536{opt})))'
        f'        ($o (io:wait $c 5000))'
        f'        ((io:pending $s) (io:submit (ws:send $c "{msg}"))) ($ms (io:wait $s 5000))'
        f'        ((io:pending $r) (io:submit (ws:receive $c))) ($mr (io:wait $r 5000))'
        f'        ((io:pending $x) (io:submit (ws:close $c 1000 "ok"))) ($mx (io:wait $x 5000)))'
        f'   (println! (RESULT $o $ms $mr $mx)))'
    )


def qualify(binary, out_path=None):
    binary = binary.resolve()
    failures = []
    checks = 0

    def check(name, cond, detail=""):
        nonlocal checks
        checks += 1
        if not cond:
            failures.append((name, detail))

    peer = RawWsPeer(required_auth="Bearer mm-token-42")
    ws_base = f"ws://127.0.0.1:{peer.port}"
    receipt = {"checks": []}

    with tempfile.TemporaryDirectory() as tmpdir:
        d = Path(tmpdir)

        # 1. Legacy 3-arg ws:connect without options
        res, got = run_metta(binary, d, echo_program(f"{ws_base}/legacy"))
        rec = peer.pop_last()
        check("legacy-3arg", res.returncode == 0 and len(got) == 1
              and '(ws:message ? "ping-hello")' in normalize(got[0])
              and rec is not None and rec["path"] == "/legacy"
              and b"Upgrade: websocket" in rec["raw"]
              and "authorization" not in rec["headers"],
              f"rc={res.returncode} got={got} rec={rec}")

        # 2. Empty options ()
        res, got = run_metta(binary, d, echo_program(f"{ws_base}/empty-opts", "()"))
        rec = peer.pop_last()
        check("empty-options", res.returncode == 0 and len(got) == 1
              and '(ws:message ? "ping-hello")' in normalize(got[0])
              and rec is not None and rec["path"] == "/empty-opts",
              f"rc={res.returncode} got={got}")

        # 3. Missing Authorization rejected with 401 on /auth
        res, got = run_metta(binary, d, (
            f'!(let* (((io:pending $c) (io:submit (ws:connect "{ws_base}/auth" 5000 65536)))'
            f'        ($o (io:wait $c 5000)))'
            f'   (println! (RESULT $o)))'
        ))
        check("auth-401-without-header", res.returncode == 0 and len(got) == 1
              and "(ws:failed ?" in normalize(got[0]),
              f"rc={res.returncode} got={got}")

        # 4. Mattermost / wschat Bearer Authorization succeeds on /auth with exact raw header bytes
        res, got = run_metta(binary, d, echo_program(
            f"{ws_base}/auth",
            '((headers ((http:header "Authorization" "Bearer mm-token-42"))))',
            msg="mattermost-ok",
        ))
        rec = peer.pop_last()
        check("auth-bearer-exact-wire-bytes", res.returncode == 0 and len(got) == 1
              and '(ws:message ? "mattermost-ok")' in normalize(got[0])
              and rec is not None and rec["path"] == "/auth"
              and b"Authorization: Bearer mm-token-42\r\n" in rec["raw"],
              f"rc={res.returncode} got={got} raw={rec['raw'] if rec else None!r}")

        # 5. Multiple custom headers: colons, Origin, Sec-WebSocket-Protocol, repeated headers, empty value, tab
        multi_opts = (
            '((headers ('
            '(http:header "Authorization" "Bearer tok:with:colons") '
            '(http:header "Origin" "https://chat.example.org") '
            '(http:header "Sec-WebSocket-Protocol" "chat.v1") '
            '(http:header "X-Channel" "mattermost") '
            '(http:header "X-Multi" "first") '
            '(http:header "X-Multi" "second") '
            '(http:header "X-Empty" "") '
            '(http:header "X-Tab" "a\tb")'
            ')))'
        )
        res, got = run_metta(binary, d, echo_program(f"{ws_base}/multi", multi_opts, msg="multi-ok"))
        rec = peer.pop_last()
        raw = rec["raw"] if rec else b""
        expected_lines = [
            b"Authorization: Bearer tok:with:colons\r\n",
            b"Origin: https://chat.example.org\r\n",
            b"Sec-WebSocket-Protocol: chat.v1\r\n",
            b"X-Channel: mattermost\r\n",
            b"X-Multi: first\r\n",
            b"X-Multi: second\r\n",
            b"X-Empty:\r\n",
            b"X-Tab: a\tb\r\n",
        ]
        positions = [raw.find(line) for line in expected_lines]
        check("multi-headers-exact-wire-bytes-and-order",
              res.returncode == 0 and len(got) == 1
              and '(ws:message ? "multi-ok")' in normalize(got[0])
              and all(p >= 0 for p in positions)
              and positions == sorted(positions),
              f"rc={res.returncode} got={got} positions={positions} raw={raw!r}")

        # 6. Native CeTTa ws:listen + ws:accept sees client's custom headers
        loopback_prog = '''\
!(let* (((io:pending $l) (io:submit (ws:listen "127.0.0.1" 0 65536 4 0)))
        ((io:event $l (ws:listening $l $port)) (io:wait $l 5000))
        ((io:pending $a) (io:submit (ws:accept $l)))
        ($url (str:concat "ws://127.0.0.1:" (str:concat (repr $port) "/native")))
        ((io:pending $c) (io:submit (ws:connect $url 5000 65536 ((headers ((http:header "Authorization" "Bearer native-loop-1") (http:header "X-Peer-Tag" "alpha")))))))
        ((io:event $c (ws:connected $c)) (io:wait $c 5000))
        ((io:event $a (ws:accepted $s $target $peer $hdrs)) (io:wait $a 5000))
        ((io:pending $xc) (io:submit (ws:close $c 1000 ""))) ($_ (io:wait $xc 5000))
        ((io:pending $xs) (io:submit (ws:close $s 1000 ""))) ($_ (io:wait $xs 5000))
        ((io:pending $xl) (io:submit (ws:stop $l))) ($_ (io:wait $xl 5000)))
   (println! (RESULT $target $hdrs)))
'''
        res, got = run_metta(binary, d, loopback_prog)
        check("native-ws-server-observes-custom-headers",
              res.returncode == 0 and len(got) == 1
              and '"/native"' in got[0]
              and '("authorization" "Bearer native-loop-1")' in got[0]
              and '("x-peer-tag" "alpha")' in got[0],
              f"rc={res.returncode} got={got} err={res.stderr!r}")

        # 7. TLS (wss://) controls + custom headers in both option orders
        tls_verified = False
        if shutil.which("openssl"):
            key, cert = d / "key.pem", d / "cert.pem"
            made = subprocess.run(
                ["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes",
                 "-keyout", str(key), "-out", str(cert), "-days", "1",
                 "-subj", "/CN=127.0.0.1", "-addext", "subjectAltName=IP:127.0.0.1"],
                capture_output=True,
            )
            check("openssl-self-signed-cert", made.returncode == 0, made.stderr.decode("utf-8", "replace"))
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            ctx.load_cert_chain(cert, key)
            tls_peer = RawWsPeer(ssl_context=ctx, required_auth="Bearer tls-token-99")
            wss_base = f"wss://127.0.0.1:{tls_peer.port}"
            try:
                # 7a. Untrusted wss:// with custom headers still fails TLS verification (curl code 60)
                res, got = run_metta(binary, d, (
                    f'!(let* (((io:pending $c) (io:submit (ws:connect "{wss_base}/auth" 5000 65536'
                    f'          ((headers ((http:header "Authorization" "Bearer tls-token-99")))))))'
                    f'        ((io:event $c (ws:failed $c $code $text)) (io:wait $c 5000)))'
                    f'   (println! (RESULT $code)))'
                ))
                check("wss-untrusted-with-headers-fails-60",
                      res.returncode == 0 and got == ["(RESULT 60)"],
                      f"rc={res.returncode} got={got} err={res.stderr!r}")

                # 7b. wss:// with (ca-file ...) then (headers ...)
                res, got = run_metta(binary, d, echo_program(
                    f"{wss_base}/auth",
                    f'((ca-file "{cert}") (headers ((http:header "Authorization" "Bearer tls-token-99") (http:header "X-Tls-Order" "ca-first"))))',
                    msg="tls-ca-first",
                ))
                rec = tls_peer.pop_last()
                check("wss-ca-file-then-headers",
                      res.returncode == 0 and len(got) == 1
                      and '(ws:message ? "tls-ca-first")' in normalize(got[0])
                      and rec is not None
                      and b"Authorization: Bearer tls-token-99\r\n" in rec["raw"]
                      and b"X-Tls-Order: ca-first\r\n" in rec["raw"],
                      f"rc={res.returncode} got={got} raw={rec['raw'] if rec else None!r}")

                # 7c. wss:// with (headers ...) then (ca-file ...) (reversed order)
                res, got = run_metta(binary, d, echo_program(
                    f"{wss_base}/auth",
                    f'((headers ((http:header "Authorization" "Bearer tls-token-99") (http:header "X-Tls-Order" "headers-first"))) (ca-file "{cert}"))',
                    msg="tls-headers-first",
                ))
                rec = tls_peer.pop_last()
                check("wss-headers-then-ca-file",
                      res.returncode == 0 and len(got) == 1
                      and '(ws:message ? "tls-headers-first")' in normalize(got[0])
                      and rec is not None
                      and b"Authorization: Bearer tls-token-99\r\n" in rec["raw"]
                      and b"X-Tls-Order: headers-first\r\n" in rec["raw"],
                      f"rc={res.returncode} got={got} raw={rec['raw'] if rec else None!r}")

                # 7d. wss:// with legacy ((ca-file ...)) alone
                res, got = run_metta(binary, d, echo_program(
                    f"{wss_base}/legacy-tls",
                    f'((ca-file "{cert}"))',
                    msg="tls-legacy",
                ))
                rec = tls_peer.pop_last()
                check("wss-legacy-ca-file-only",
                      res.returncode == 0 and len(got) == 1
                      and '(ws:message ? "tls-legacy")' in normalize(got[0])
                      and rec is not None and rec["path"] == "/legacy-tls",
                      f"rc={res.returncode} got={got}")
                tls_verified = True
            finally:
                tls_peer.stop()

        # 8. Refusal cases: header injection, invalid names/values, managed headers, duplicate/unknown options, tcp:connect
        refusal_specs = [
            ("refuse-crlf-injection",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "Authorization" "Bearer x\\r\\nX-Evil: 1")))))',
             "without control characters"),
            ("refuse-lf-injection",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "X-Test" "a\\nb")))))',
             "without control characters"),
            ("refuse-ctrl-byte",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "X-Test" "a\\u0001b")))))',
             "without control characters"),
            ("refuse-del-byte",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "X-Test" "a\\u007fb")))))',
             "without control characters"),
            ("refuse-empty-name",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "" "v")))))',
             "without control characters"),
            ("refuse-space-in-name",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "Bad Name" "v")))))',
             "without control characters"),
            ("refuse-colon-in-name",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "Bad:Name" "v")))))',
             "without control characters"),
            ("refuse-managed-upgrade",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "Upgrade" "h2c")))))',
             "may not override"),
            ("refuse-managed-connection",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "Connection" "close")))))',
             "may not override"),
            ("refuse-managed-ws-key-mixed-case",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "sEc-WeBsOcKeT-kEy" "AAAA")))))',
             "may not override"),
            ("refuse-managed-ws-version",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "Sec-WebSocket-Version" "8")))))',
             "may not override"),
            ("refuse-managed-content-length",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "Content-Length" "99")))))',
             "may not override"),
            ("refuse-managed-transfer-encoding",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ((http:header "Transfer-Encoding" "chunked")))))',
             "may not override"),
            ("refuse-duplicate-headers-option",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ()) (headers ())))',
             "expected (ws:connect"),
            ("refuse-duplicate-ca-file-option",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((ca-file "/a") (ca-file "/b")))',
             "expected (ws:connect"),
            ("refuse-unknown-option",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((bogus 1)))',
             "expected (ws:connect"),
            ("refuse-malformed-header-entry",
             f'(ws:connect "{ws_base}/x" 5000 65536 ((headers ("Authorization: Bearer x"))))',
             "expected (http:header"),
            ("refuse-headers-on-tcp-connect",
             f'(tcp:connect "tcp://127.0.0.1:{peer.port}" 5000 4096 pieces ((headers ((http:header "X-A" "1")))))',
             "expected (tcp:connect"),
        ]
        refusal_prog = "\n".join(
            f'!(println! (RESULT {name} (io:submit {expr})))'
            for name, expr, _ in refusal_specs
        )
        res, got = run_metta(binary, d, refusal_prog)
        check("refusal-batch-exit", res.returncode == 0 and len(got) == len(refusal_specs),
              f"rc={res.returncode} len={len(got)} err={res.stderr!r}")
        for idx, (name, _, substr) in enumerate(refusal_specs):
            line = got[idx] if idx < len(got) else ""
            check(name, "(Error (io:submit)" in line and substr in line,
                  f"got={line!r} expected_substr={substr!r}")

    peer.stop()
    summary = {
        "binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
        "total_checks": checks,
        "failures": len(failures),
        "tls_verified": tls_verified,
        "refusal_cases": len(refusal_specs),
    }
    if out_path is not None:
        out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    for name, detail in failures:
        print(f"FAIL {name}: {detail}")
    print(f"io websocket headers: {checks} checks, {len(failures)} failures")
    return 1 if failures else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if "ws" not in io_providers(args.binary.resolve()):
        print("SKIP: io-websocket-headers needs the WebSocket client")
        return 0
    return qualify(args.binary, out_path=args.out)


if __name__ == "__main__":
    sys.exit(main())
