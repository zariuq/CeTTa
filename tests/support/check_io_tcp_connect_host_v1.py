#!/usr/bin/env python3
"""Differential verification of raw host/port (tcp:connect-host ...) against CPython socket.create_connection on loopback."""

from __future__ import annotations

import argparse
import base64
import errno
import json
import re
import socket
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

from engine_features import languages

IMPORTS = {
    "petta": (
        "!(import! &self (library io))\n"
        "!(import! &self (library binary))\n"
    ),
    "he": (
        "!(import! &self io)\n"
        "!(import! &self binary)\n"
    ),
    "prime": (
        "!(import! &self io)\n"
        "!(import! &self binary)\n"
    ),
}


class EchoServer:
    """Single-family loopback TCP server that greets with family tag and echoes one line."""

    def __init__(self, family: int, bind_host: str, tag: bytes) -> None:
        self.family = family
        self.bind_host = bind_host
        self.tag = tag
        self.sock = socket.socket(family, socket.SOCK_STREAM)
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        if family == socket.AF_INET6:
            self.sock.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 1)
        self.sock.bind((bind_host, 0))
        self.sock.listen(16)
        self.sock.settimeout(0.2)
        self.port = self.sock.getsockname()[1]
        self._stop = threading.Event()
        self._thread = threading.Thread(target=self._serve, daemon=True)
        self._thread.start()

    def _serve(self) -> None:
        while not self._stop.is_set():
            try:
                conn, _ = self.sock.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._handle, args=(conn,), daemon=True).start()

    def _handle(self, conn: socket.socket) -> None:
        try:
            conn.settimeout(3.0)
            data = conn.recv(1024)
            if data:
                conn.sendall(self.tag + b":" + data)
        except OSError:
            pass
        finally:
            try:
                conn.close()
            except OSError:
                pass

    def close(self) -> None:
        self._stop.set()
        try:
            self.sock.close()
        except OSError:
            pass
        self._thread.join(timeout=2.0)


def cpython_connect_outcome(host: object, port: int) -> tuple[str, object]:
    """Run CPython socket.create_connection((host, port)) and classify outcome."""
    try:
        s = socket.create_connection((host, port), timeout=2.0)
        try:
            s.settimeout(2.0)
            s.sendall(b"ping\n")
            resp = s.recv(1024)
            return ("connected", resp.decode("ascii"))
        finally:
            s.close()
    except socket.gaierror as exc:
        return ("gai", exc.errno)
    except OSError as exc:
        return ("os", exc.errno)


def parse_result(line: str) -> tuple[str, object]:
    assert line.startswith("(RESULT ") and line.endswith(")"), line
    body = line[len("(RESULT ") : -1]
    if body == "(io:failed)" or body.startswith("(Error "):
        return ("submit-error", body)
    m_b64 = re.match(r'^\(OK-B64 "([^"]*)"\)$', body)
    if m_b64:
        return ("connected", base64.b64decode(m_b64.group(1)).decode("ascii"))
    m_ok = re.match(r'^\(OK "([^"]*)"\)$', body)
    if m_ok:
        return ("connected", m_ok.group(1).replace("\\n", "\n"))
    m_gai = re.search(r"\(tcp[:.]gai-error (-?\d+) ", body)
    if m_gai:
        return ("gai", int(m_gai.group(1)))
    m_os = re.search(r"\(tcp[:.]os-error (-?\d+) ", body)
    if m_os:
        return ("os", int(m_os.group(1)))
    return ("raw", body)


def run_dialect(binary: Path, dialect: str, body: str, work: Path) -> list[tuple[str, object]]:
    prog = work / f"tcp_connect_host_{dialect}.metta"
    prog.write_text(IMPORTS[dialect] + body, encoding="utf-8")
    proc = subprocess.run(
        [str(binary.resolve()), "--lang", dialect, str(prog)],
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=60,
    )
    if proc.returncode != 0:
        raise SystemExit(
            f"{dialect}: exit {proc.returncode}\nSTDOUT:\n{proc.stdout[-2000:]}\nSTDERR:\n{proc.stderr[-2000:]}"
        )
    out = []
    for line in proc.stdout.splitlines():
        if line.startswith("(RESULT ") and line.endswith(")"):
            out.append(parse_result(line))
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--dialect", action="append", choices=sorted(IMPORTS))
    args = parser.parse_args()

    srv4 = EchoServer(socket.AF_INET, "127.0.0.1", b"v4")
    has_ipv6 = False
    srv6 = None
    try:
        srv6 = EchoServer(socket.AF_INET6, "::1", b"v6")
        has_ipv6 = True
    except OSError:
        srv6 = None

    # Find an unbound ephemeral port (closed immediately) for ECONNREFUSED checks
    closed_sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    closed_sock.bind(("127.0.0.1", 0))
    closed_port = closed_sock.getsockname()[1]
    closed_sock.close()

    try:
        # Build CPython ground-truth cases
        cases: list[tuple[str, str, int, str, str, tuple[str, object]]] = []
        # (name, metta_host_expr, port, framing, opts_str, cpython_expected)
        def add_case(name: str, py_host: object, metta_host: str, port: int,
                     framing: str = "lines", opts: str = "((error-detail structured))",
                     override_want: tuple[str, object] | None = None) -> None:
            want = override_want if override_want is not None else cpython_connect_outcome(py_host, port)
            cases.append((name, metta_host, port, framing, opts, want))

        # 1. None -> getaddrinfo(NULL, port) without AI_PASSIVE against IPv4-only listener
        add_case("none -> ipv4 server (posix lines, default opts)", None, "none", srv4.port, opts="")
        add_case("none -> ipv4 server (posix lines, structured)", None, "none", srv4.port)
        add_case("none -> ipv4 server (posix-direct bytes)", None, "none", srv4.port,
                 framing="bytes", opts="((error-detail structured) (transport posix-direct))")
        add_case("none + family ipv4 -> ipv4 server", None, "none", srv4.port,
                 opts="((error-detail structured) (family ipv4))")

        # 2. Explicit IPv4 string, localhost, and raw U8 byte vector
        add_case("127.0.0.1 string -> ipv4 server", "127.0.0.1", '"127.0.0.1"', srv4.port)
        add_case("127.0.0.1 U8 bytes -> ipv4 server", b"127.0.0.1", '(binary:raw-bytes "127.0.0.1")', srv4.port)
        add_case("localhost string -> ipv4 server", "localhost", '"localhost"', srv4.port)
        add_case("localhost U8 bytes -> ipv4 server", b"localhost", '(binary:raw-bytes "localhost")', srv4.port)

        # 3. IPv6 loopback (when available on host)
        if has_ipv6 and srv6 is not None:
            add_case("none -> ipv6 server (posix lines)", None, "none", srv6.port)
            add_case("none -> ipv6 server (posix-direct bytes)", None, "none", srv6.port,
                     framing="bytes", opts="((error-detail structured) (transport posix-direct))")
            add_case("::1 string -> ipv6 server", "::1", '"::1"', srv6.port)
            add_case("::1 U8 bytes -> ipv6 server", b"::1", '(binary:raw-bytes "::1")', srv6.port)
            add_case("none + family ipv6 -> ipv6 server", None, "none", srv6.port,
                     opts="((error-detail structured) (family ipv6))")
            # Cross-family constraints must refuse with ECONNREFUSED
            add_case("none + family ipv6 -> ipv4-only port refused", None, "none", srv4.port,
                     opts="((error-detail structured) (family ipv6))",
                     override_want=("os", errno.ECONNREFUSED))
            add_case("none + family ipv4 -> ipv6-only port refused", None, "none", srv6.port,
                     opts="((error-detail structured) (family ipv4))",
                     override_want=("os", errno.ECONNREFUSED))

        # 4. Literal host bytes & non-URL exact CPython error parity
        add_case('empty "" string -> EAI_NONAME', "", '""', srv4.port)
        add_case("empty U8 bytes -> EAI_NONAME", b"", '(binary:raw-bytes "")', srv4.port)
        add_case("bracketed [::1] -> EAI_NONAME (no URL stripping)", "[::1]", '"[::1]"', srv4.port)
        add_case("colon host:port literal -> EAI_NONAME", f"127.0.0.1:{srv4.port}", f'"127.0.0.1:{srv4.port}"', srv4.port)
        # Non-UTF-8 raw bytes b"\xff\xfe" (base64 "//4=") both as U8 tensor and raw GV_STRING
        add_case("non-UTF-8 U8 bytes -> EAI_NONAME", b"\xff\xfe", '(binary:base64-decode "//4=")', srv4.port)
        add_case("non-UTF-8 raw byte-string -> EAI_NONAME", b"\xff\xfe", '(binary:from-raw-bytes (binary:base64-decode "//4="))', srv4.port)

        # 5. Closed port and port 0 -> ECONNREFUSED
        add_case("closed port with none -> ECONNREFUSED", None, "none", closed_port)
        add_case("closed port with 127.0.0.1 -> ECONNREFUSED", "127.0.0.1", '"127.0.0.1"', closed_port)
        add_case("port 0 with none -> ECONNREFUSED", None, "none", 0)
        add_case("port 0 with 127.0.0.1 -> ECONNREFUSED", "127.0.0.1", '"127.0.0.1"', 0)

        helpers_std = """
(= (await $req $ms)
   (let (io:pending $id) (io:submit $req)
     (let (io:event $wid $ev) (io:wait $id $ms) $ev)))

(= (lines-roundtrip $conn)
   (let $_sw (await (tcp:send $conn "ping\\n") 3000)
     (let $rv (await (tcp:receive $conn) 3000)
       (let $_cw (await (tcp:close $conn) 3000)
         (case $rv
           (((tcp:received $_rc $line) (OK $line))
            ($other $other)))))))

(= (run-connect-lines $host $port $opts)
   (case (await (tcp:connect-host $host $port 2000 65536 lines $opts) 5000)
     (((tcp:connected $conn) (lines-roundtrip $conn))
      ($other $other))))

(= (run-connect-lines-default $host $port)
   (case (await (tcp:connect-host $host $port 2000 65536 lines) 5000)
     (((tcp:connected $conn) (lines-roundtrip $conn))
      ($other $other))))

(= (direct-roundtrip $conn)
   (let $_sw (await (tcp:send $conn (binary:raw-bytes "ping\\n")) 3000)
     (let $rv (await (tcp:receive $conn 64) 3000)
       (let $_cw (await (tcp:close $conn) 3000)
         (case $rv
           (((tcp:received $_rc $bytes) (OK-B64 (binary:base64-encode $bytes)))
            ($other $other)))))))

(= (run-connect-direct $host $port $opts)
   (case (await (tcp:connect-host $host $port 2000 65536 bytes $opts) 5000)
     (((tcp:connected $conn) (direct-roundtrip $conn))
      ($other $other))))

(= (run-connect-url $url $opts)
   (case (await (tcp:connect $url 2000 65536 lines $opts) 5000)
     (((tcp:connected $conn) (lines-roundtrip $conn))
      ($other $other))))
"""

        helpers_prime = """
(= (await $req $ms)
   (let (io:pending $id) (io:submit $req)
     (let (io:event $wid $ev) (io:wait $id $ms) $ev){$wid $ev}){$id})

(= (lines-roundtrip $conn)
   (let $_sw (await (tcp:send $conn "ping\\n") 3000)
     (let $rv (await (tcp:receive $conn) 3000)
       (let $_cw (await (tcp:close $conn) 3000)
         (case $rv
           (((tcp:received $_rc $line) (OK $line))
            ($other $other))){$_rc $line $other}){$_cw}){$rv}){$_sw})

(= (run-connect-lines $host $port $opts)
   (case (await (tcp:connect-host $host $port 2000 65536 lines $opts) 5000)
     (((tcp:connected $conn) (lines-roundtrip $conn))
      ($other $other))){$conn $other})

(= (run-connect-lines-default $host $port)
   (case (await (tcp:connect-host $host $port 2000 65536 lines) 5000)
     (((tcp:connected $conn) (lines-roundtrip $conn))
      ($other $other))){$conn $other})

(= (direct-roundtrip $conn)
   (let $_sw (await (tcp:send $conn (binary:raw-bytes "ping\\n")) 3000)
     (let $rv (await (tcp:receive $conn 64) 3000)
       (let $_cw (await (tcp:close $conn) 3000)
         (case $rv
           (((tcp:received $_rc $bytes) (OK-B64 (binary:base64-encode $bytes)))
            ($other $other))){$_rc $bytes $other}){$_cw}){$rv}){$_sw})

(= (run-connect-direct $host $port $opts)
   (case (await (tcp:connect-host $host $port 2000 65536 bytes $opts) 5000)
     (((tcp:connected $conn) (direct-roundtrip $conn))
      ($other $other))){$conn $other})

(= (run-connect-url $url $opts)
   (case (await (tcp:connect $url 2000 65536 lines $opts) 5000)
     (((tcp:connected $conn) (lines-roundtrip $conn))
      ($other $other))){$conn $other})
"""

        helpers_by_dialect = {
            "petta": helpers_std,
            "he": helpers_std,
            "prime": helpers_prime,
        }

        stmts: list[str] = []
        expected: list[tuple[str, tuple[str, object]]] = []
        for name, metta_host, port, framing, opts, want in cases:
            if framing == "lines":
                # tcp:receive in lines framing strips trailing \n; normalize CPython want accordingly
                if want[0] == "connected" and isinstance(want[1], str) and want[1].endswith("\n"):
                    want = ("connected", want[1][:-1])
                if opts == "":
                    stmts.append(f"!(println! (RESULT (run-connect-lines-default {metta_host} {port})))\n")
                else:
                    stmts.append(f"!(println! (RESULT (run-connect-lines {metta_host} {port} {opts})))\n")
            else:
                stmts.append(f"!(println! (RESULT (run-connect-direct {metta_host} {port} {opts})))\n")
            expected.append((name, want))

        # Verify URL API tcp:connect still works on loopback in the same binary
        stmts.append(
            f'!(println! (RESULT (run-connect-url "tcp://127.0.0.1:{srv4.port}" ((transport posix) (error-detail structured)))))\n'
        )
        expected.append(("URL tcp:connect preserved on loopback", ("connected", "v4:ping")))

        # 6. Submit-time validation errors (NUL bytes, bad host types, bad port, ca-file, posix-direct + lines)
        invalid_submits = [
            ("embedded NUL in raw string host refused",
             f'(io:submit (tcp:connect-host (binary:from-raw-bytes (binary:base64-decode "MTI3LjAuMC4xAHg=")) {srv4.port} 1000 4096 bytes))',
             "must not contain NUL bytes"),
            ("embedded NUL in U8 bytes host refused",
             f'(io:submit (tcp:connect-host (binary:base64-decode "MTI3LjAuMC4xAHg=") {srv4.port} 1000 4096 bytes))',
             "must not contain NUL bytes"),
            ("bare symbol other than none refused",
             f"(io:submit (tcp:connect-host localhost {srv4.port} 1000 4096 lines))",
             "(Error "),
            ("int host refused",
             f"(io:submit (tcp:connect-host 123 {srv4.port} 1000 4096 lines))",
             "(Error "),
            ("negative port refused",
             '(io:submit (tcp:connect-host "127.0.0.1" -1 1000 4096 lines))',
             "(Error "),
            ("port > 65535 refused",
             '(io:submit (tcp:connect-host "127.0.0.1" 65536 1000 4096 lines))',
             "(Error "),
            ("ca-file option refused",
             f'(io:submit (tcp:connect-host "127.0.0.1" {srv4.port} 1000 4096 lines ((ca-file "/tmp/x"))))',
             "(Error "),
            ("posix-direct with lines framing refused",
             f'(io:submit (tcp:connect-host "127.0.0.1" {srv4.port} 1000 4096 lines ((transport posix-direct))))',
             "(Error "),
        ]

        body_stmts = "".join(stmts)

        failures = []
        total = 0
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            for dialect in args.dialect or languages(args.binary.resolve()):
                got_list = run_dialect(args.binary, dialect, helpers_by_dialect[dialect] + body_stmts, work)
                if len(got_list) != len(expected):
                    raise SystemExit(
                        f"{dialect}: expected {len(expected)} results, got {len(got_list)}\n{got_list}"
                    )
                for (name, want), got in zip(expected, got_list):
                    total += 1
                    if got != want:
                        failures.append((dialect, name, got, want))

                for idx, (name, expr, needle) in enumerate(invalid_submits):
                    total += 1
                    prog = work / f"tcp_connect_host_{dialect}_err_{idx}.metta"
                    prog.write_text(IMPORTS[dialect] + f"!{expr}\n", encoding="utf-8")
                    proc = subprocess.run(
                        [str(args.binary.resolve()), "--lang", dialect, str(prog)],
                        capture_output=True,
                        encoding="utf-8",
                        errors="replace",
                        timeout=30,
                    )
                    if proc.returncode != 0 or "(Error " not in proc.stdout or needle not in proc.stdout:
                        failures.append((dialect, name, proc.stdout.strip(), f"contains {needle!r}"))

        for dialect, name, got, want in failures[:40]:
            print(f"FAIL [{dialect}] {name}:\n  got  {got!r}\n  want {want!r}")
        print(f"tcp connect-host vs CPython: {total} checks (ipv6={has_ipv6}), {len(failures)} failures")
        return 1 if failures else 0
    finally:
        srv4.close()
        if srv6 is not None:
            srv6.close()


if __name__ == "__main__":
    sys.exit(main())
