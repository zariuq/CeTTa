#!/usr/bin/env python3
"""TCP requests of the io runtime against a local server.

The server's behavior is chosen by the first line each connection sends.
Each case is one MeTTa program run in PeTTa; its printed result and what the
server observed are both checked:

- lines arrive without their CRLF or LF, multilingual text whole, bytes that
  are not UTF-8 as U+FFFD, and an unterminated last line when the peer ends
  the stream, after which a receive completes tcp:closed;
- text sent is written as given, in order, and tcp:close writes what is
  queued before it closes;
- with pieces, a character split across TCP segments arrives whole;
- a line longer than max-bytes closes the connection with a reason;
- no listener answers tcp:failed with curl's code, and a certificate nobody
  vouches for fails TLS, unless the connection's (ca-file PATH) names it,
  when the text goes through TLS both ways; a malformed option is refused;
- a released connection, and a WebSocket operation on a TCP connection, are
  refused;
- 400 lines sent while the program sleeps all arrive, in order, through a
  queue limited to 16 KiB, so reading paused and resumed without loss.
"""
import argparse
import errno
import hashlib
import os
import re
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

FLOOD_COUNT = 400
REPLACEMENT = "\ufffd"


def flood_text(i):
    return "%04d " % i + "f" * 200


class Server:
    """One listening socket; each connection names its behavior first."""

    def __init__(self, context=None):
        self.observed = {}
        self.context = context
        self.socket = socket.socket()
        self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.socket.bind(("127.0.0.1", 0))
        self.socket.listen(16)
        self.port = self.socket.getsockname()[1]
        threading.Thread(target=self._accept, daemon=True).start()

    def _accept(self):
        while True:
            try:
                connection, _ = self.socket.accept()
            except OSError:
                return
            threading.Thread(target=self._serve, args=(connection,), daemon=True).start()

    def _serve(self, connection):
        try:
            if self.context:
                connection = self.context.wrap_socket(connection, server_side=True)
            stream = connection.makefile("rb")
            behavior = stream.readline().decode().strip()
            if behavior == "echo":
                received = []
                for line in stream:
                    received.append(line.decode())
                    connection.sendall(line)
                self.observed[behavior] = received
            elif behavior == "push":
                connection.sendall("one\r\ntwo\nπλάτων ✓ 🦄\n".encode() + b"\xff ok\n" + b"tail")
            elif behavior == "split":
                connection.sendall(b"\xc3")
                time.sleep(0.3)
                connection.sendall(b"\xa9!")
            elif behavior == "long":
                connection.sendall(b"x" * 100 + b"\n")
                stream.read()
            elif behavior == "flood":
                connection.sendall("".join(flood_text(i) + "\n" for i in range(FLOOD_COUNT)).encode())
            elif behavior == "quiet":
                self.observed[behavior] = stream.read().decode()
        except (OSError, ssl.SSLError):
            pass
        finally:
            connection.close()

    def stop(self):
        self.socket.close()


def recv_exact(connection, count):
    data = bytearray()
    while len(data) < count:
        chunk = connection.recv(count - len(data))
        if not chunk:
            return None
        data.extend(chunk)
    return bytes(data)


def recv_be32_frame(connection):
    header = recv_exact(connection, 4)
    if header is None:
        return None
    (size,) = struct.unpack("!I", header)
    return recv_exact(connection, size)


def pack_be32_frame(payload):
    return struct.pack("!I", len(payload)) + payload


class FramedServer:
    """One listening socket speaking 4-byte big-endian length-prefixed frames."""

    def __init__(self):
        self.observed = {}
        self.socket = socket.socket()
        self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.socket.bind(("127.0.0.1", 0))
        self.socket.listen(16)
        self.port = self.socket.getsockname()[1]
        threading.Thread(target=self._accept, daemon=True).start()

    def _accept(self):
        while True:
            try:
                connection, _ = self.socket.accept()
            except OSError:
                return
            threading.Thread(target=self._serve, args=(connection,), daemon=True).start()

    def _serve(self, connection):
        try:
            mode = recv_be32_frame(connection)
            if mode is None:
                return
            behavior = mode.decode("utf-8")
            if behavior == "echo":
                received = []
                while True:
                    frame = recv_be32_frame(connection)
                    if frame is None:
                        break
                    received.append(frame)
                    connection.sendall(pack_be32_frame(frame))
                self.observed[behavior] = received
            elif behavior == "split":
                first = pack_be32_frame(b"hello world")
                for b in first[:4]:
                    connection.sendall(bytes([b]))
                    time.sleep(0.03)
                connection.sendall(first[4:9])
                time.sleep(0.05)
                connection.sendall(first[9:] + pack_be32_frame(b"two") + pack_be32_frame(b""))
            elif behavior == "binary":
                raw = b"\x00\x80\xff\xfe\x01"
                connection.sendall(pack_be32_frame(raw))
                echo = recv_be32_frame(connection)
                self.observed[behavior] = echo
            elif behavior == "oversize":
                connection.sendall(struct.pack("!I", 200) + b"x" * 16)
                connection.recv(1024)
            elif behavior == "trunc_header":
                connection.sendall(pack_be32_frame(b"ok") + b"\x00\x00")
            elif behavior == "trunc_body":
                connection.sendall(struct.pack("!I", 10) + b"abcd")
            elif behavior == "flood":
                payload = b"".join(pack_be32_frame(flood_text(i).encode()) for i in range(FLOOD_COUNT))
                connection.sendall(payload)
        except OSError:
            pass
        finally:
            connection.close()

    def stop(self):
        self.socket.close()


class RawBytesServer:
    """One listening socket speaking raw byte streams for bytes framing & shutdown tests."""

    def __init__(self, family=socket.AF_INET, bind_host="127.0.0.1"):
        self.observed = {}
        self.socket = socket.socket(family, socket.SOCK_STREAM)
        self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.socket.bind((bind_host, 0))
        self.socket.listen(16)
        self.port = self.socket.getsockname()[1]
        threading.Thread(target=self._accept, daemon=True).start()

    def _accept(self):
        while True:
            try:
                connection, _ = self.socket.accept()
            except OSError:
                return
            threading.Thread(target=self._serve, args=(connection,), daemon=True).start()

    def _serve(self, connection):
        try:
            mode = bytearray()
            while len(mode) < 64:
                b = connection.recv(1)
                if not b:
                    return
                if b == b"\n":
                    break
                mode.extend(b)
            behavior = mode.decode("ascii")
            if behavior == "binary":
                raw = b"\x80\xff\x00\xfe\x01\xc3\x28\r\n"
                connection.sendall(raw)
                echo = recv_exact(connection, len(raw))
                self.observed[behavior] = echo
            elif behavior == "slice":
                connection.sendall(b"0123456789")
                connection.shutdown(socket.SHUT_WR)
                connection.recv(16)
            elif behavior == "cancel_idle":
                time.sleep(0.15)
                connection.sendall(b"after-cancel\xff")
                connection.shutdown(socket.SHUT_WR)
                connection.recv(16)
            elif behavior == "cancel_buffered":
                connection.sendall(b"ABCDEF")
                connection.shutdown(socket.SHUT_WR)
                connection.recv(16)
            elif behavior == "idle_shutdown":
                # Keep the peer open without sending until the client closes.
                connection.settimeout(5.0)
                while True:
                    chunk = connection.recv(64)
                    if not chunk:
                        break
            elif behavior == "shut_rd":
                connection.sendall(b"queued")
                reply = recv_exact(connection, 5)
                self.observed[behavior] = reply
            elif behavior == "shut_wr":
                data = bytearray()
                while True:
                    chunk = connection.recv(64)
                    if not chunk:
                        break
                    data.extend(chunk)
                self.observed[behavior] = bytes(data)
                connection.sendall(b"peer-saw-eof")
                time.sleep(0.08)
                connection.shutdown(socket.SHUT_WR)
            elif behavior == "rst":
                connection.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
                connection.close()
                return
            elif behavior == "ping":
                connection.sendall(b"pong")
                connection.shutdown(socket.SHUT_WR)
                connection.recv(16)
        except OSError:
            pass
        finally:
            try:
                connection.close()
            except OSError:
                pass

    def stop(self):
        self.socket.close()


class BackpressureServer:
    """Listening socket with a tiny SO_RCVBUF so client sends deterministically hit EAGAIN."""

    def __init__(self):
        self.observed = {}
        self.send_ended = threading.Event()
        self.socket = socket.socket()
        self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
        self.socket.bind(("127.0.0.1", 0))
        self.socket.listen(16)
        self.port = self.socket.getsockname()[1]
        threading.Thread(target=self._accept, daemon=True).start()

    def _accept(self):
        while True:
            try:
                connection, _ = self.socket.accept()
            except OSError:
                return
            threading.Thread(target=self._serve, args=(connection,), daemon=True).start()

    def _serve(self, connection):
        try:
            mode = bytearray()
            while len(mode) < 64:
                b = connection.recv(1)
                if not b:
                    return
                if b == b"\n":
                    break
                mode.extend(b)
            behavior = mode.decode("ascii")
            if behavior == "send_ended":
                self.send_ended.set()
                return
            # Signal readiness after consuming the mode line, then stall reads so
            # kernel send+recv buffers saturate under the client's 8 MiB send.  They
            # stay full until the client says that its send has ended, however long
            # that takes it.
            connection.sendall(b"!")
            self.send_ended.wait(60.0)
            self.send_ended.clear()
            total = 0
            tail = bytearray()
            all_prefix_a = True
            while True:
                chunk = connection.recv(65536)
                if not chunk:
                    break
                total += len(chunk)
                if behavior == "cancel_bp":
                    combined = bytes(tail) + chunk
                    if len(combined) > 8:
                        prefix = combined[:-8]
                        if any(byte != ord("A") for byte in prefix):
                            all_prefix_a = False
                        tail = bytearray(combined[-8:])
                    else:
                        tail = bytearray(combined)
            if behavior == "timed_bp":
                self.observed[behavior] = total
            elif behavior == "cancel_bp":
                self.observed[behavior] = (total, bytes(tail), all_prefix_a)
        except OSError:
            pass
        finally:
            try:
                connection.close()
            except OSError:
                pass

    def stop(self):
        self.socket.close()


def send_ended(url, options):
    """(send-ended): the client tells the BackpressureServer at URL to read on."""
    return ('(= (send-ended) (let* (((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes %s)))'
            ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
            ' ((io:pending $s) (io:submit (tcp:send $c (binary:utf8 "send_ended\\n"))))'
            ' ((io:event $s (tcp:sent $c)) (io:wait $s 5000))'
            ' ((io:pending $x) (io:submit (tcp:close $c)))) (io:wait $x 5000)))\n' % (url, options))


PROGRAM_HEAD = "!(import! &self (library io))\n!(import! &self (library str))\n!(import! &self (library binary))\n!(import! &self (library tensor))\n"
WAIT = "(io:wait %s 5000)"
DRAIN = """
(= (drain $c 0 $digest) $digest)
(= (drain $c $n $digest)
   (let* (((io:pending $r) (io:submit (tcp:receive $c))) ((io:event $r (tcp:received $c $line)) (io:wait $r 5000)))
     (drain $c (- $n 1) (str:sha256 (str:concat $digest $line)))))
"""


def connect(url, framing="lines", limit=4096, options=""):
    return '((io:pending $c) (io:submit (tcp:connect "%s" 5000 %d %s%s)))' % (url, limit, framing, options)


def send(name, text):
    return "((io:pending $%s) (io:submit (tcp:send $c %s))) ($%s %s)" % (
        name, '"' + text.replace("\n", "\\n").replace("\r", "\\r") + '"', name.upper(), WAIT % ("$" + name))


def receive(name):
    return "((io:pending $%s) (io:submit (tcp:receive $c))) ($%s %s)" % (name, name.upper(), WAIT % ("$" + name))


def cases(url):
    return [
        ("lines",
         "!(let* (%s ($o %s) %s %s %s %s %s %s %s) (println! (RESULT $o $S $R1 $R2 $R3 $R4 $R5 $R6)))"
         % (connect(url), WAIT % "$c", send("s", "push\n"), receive("r1"), receive("r2"), receive("r3"),
            receive("r4"), receive("r5"), receive("r6")),
         ['(RESULT (io:event C (tcp:connected C)) (io:event S (tcp:sent C)) (io:event R (tcp:received C "one"))'
          ' (io:event R (tcp:received C "two")) (io:event R (tcp:received C "πλάτων ✓ 🦄"))'
          ' (io:event R (tcp:received C "' + REPLACEMENT + ' ok")) (io:event R (tcp:received C "tail"))'
          ' (io:event R (tcp:closed C "")))'],
         {}),
        ("echo",
         "!(let* (%s ($o %s) %s %s %s %s ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s))"
         " (println! (RESULT $S $T $R1 $R2 $cx)))"
         % (connect(url), WAIT % "$c", send("s", "echo\nhello\r\n"), send("t", "ελληνικά\n"),
            receive("r1"), receive("r2"), WAIT % "$x"),
         ['(RESULT (io:event S (tcp:sent C)) (io:event S (tcp:sent C)) (io:event R (tcp:received C "hello"))'
          ' (io:event R (tcp:received C "ελληνικά")) (io:event X (tcp:closed C "")))'],
         {"echo": ["hello\r\n", "ελληνικά\n"]}),
        # The server's record shows that what was queued went out first.
        ("close writes what is queued",
         "!(let* (%s ($o %s) ((io:pending $s) (io:submit (tcp:send $c \"quiet\\nlast words\")))"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s)) (println! (RESULT $cx)))"
         % (connect(url), WAIT % "$c", WAIT % "$x"),
         ['(RESULT (io:event X (tcp:closed C "")))'],
         {"quiet": "last words"}),
        ("pieces keep characters whole",
         "!(let* (%s ($o %s) %s %s %s) (println! (RESULT $R1 $R2)))"
         % (connect(url, "pieces"), WAIT % "$c", send("s", "split\n"), receive("r1"), receive("r2")),
         ['(RESULT (io:event R (tcp:received C "é!")) (io:event R (tcp:closed C "")))'],
         {}),
        ("a line too long",
         "!(let* (%s ($o %s) %s %s) (println! (RESULT $R1)))"
         % (connect(url, "lines", 50), WAIT % "$c", send("s", "long\n"), receive("r1")),
         ['(RESULT (io:event R (tcp:closed C "line longer than max-bytes")))'],
         {}),
        # curl's wording varies by version; its code does not.
        ("no listener",
         "!(let* (%s ((io:event $c (tcp:failed $c $code $text)) %s)) (println! (RESULT $code)))"
         % (connect("tcp://127.0.0.1:1"), WAIT % "$c"),
         ["(RESULT 7)"],
         {}),
        ("released and mismatched connections are refused",
         "!(let* (%s ($o %s) ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s) ($late (io:submit (tcp:receive $c))))"
         " (println! (RESULT $late)))\n"
         "!(let* (%s ($o %s) ($wrong (io:submit (ws:receive $c)))) (println! (RESULT $wrong)))"
         % (connect(url), WAIT % "$c", WAIT % "$x", connect(url), WAIT % "$c"),
         ['(RESULT (Error (io:submit) "expected a TCP connection this runtime opened and has not released"))',
          '(RESULT (Error (io:submit) "expected a WebSocket connection this runtime opened and has not released"))'],
         {}),
        ("flood through a small queue",
         DRAIN + "!(let* (%s ($o %s) %s ((io:pending $t) (io:submit (timer:after 1000))) ($slept %s)"
         " ($digest (drain $c %d \"\"))) (println! (RESULT $digest)))"
         % (connect(url, "lines", 16384), WAIT % "$c", send("s", "flood\n"), WAIT % "$t", FLOOD_COUNT),
         ['(RESULT "%s")' % flood_digest()],
         {}),
    ]


def flood_digest():
    digest = ""
    for i in range(FLOOD_COUNT):
        digest = hashlib.sha256((digest + flood_text(i)).encode()).hexdigest()
    return digest


def normalize(line):
    """Request and connection IDs differ by run; both sides name them '?'."""
    return re.sub(r"\(io:event \d+ \((tcp:[a-z-]+) \d+", lambda m: "(io:event ? (%s ?" % m.group(1), line)


def shape(text):
    """The wanted lines name a request and a connection by letters."""
    return re.sub(r"\(io:event [A-Z] \((tcp:[a-z-]+) [A-Z]", lambda m: "(io:event ? (%s ?" % m.group(1), text)


def run(binary, directory, body, env=None):
    program = Path(directory) / "case.metta"
    program.write_text(PROGRAM_HEAD + body + "\n", encoding="utf-8")
    result = subprocess.run([str(binary), "--lang", "petta", str(program)],
                            capture_output=True, encoding="utf-8", errors="replace",
                            timeout=120, env=env)
    return result, [normalize(line) for line in result.stdout.split("\n") if line.startswith("(RESULT")]


def tls_cases(binary, directory):
    """A TLS server whose self-signed certificate no authority vouches for:
    the connection fails with curl's verification code, 60, and succeeds
    when its (ca-file PATH) names that certificate."""
    if not shutil.which("openssl"):
        return None
    key, cert = Path(directory) / "key.pem", Path(directory) / "cert.pem"
    made = subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-keyout", str(key),
                           "-out", str(cert), "-days", "1", "-subj", "/CN=127.0.0.1",
                           "-addext", "subjectAltName=IP:127.0.0.1"], capture_output=True)
    if made.returncode:
        return None
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.load_cert_chain(cert, key)
    server = Server(context)
    url = "tls://127.0.0.1:%d" % server.port
    trusted = ' ((ca-file "%s"))' % cert
    untrusted = run(binary, directory, "!(let* (%s ((io:event $c (tcp:failed $c $code $text)) %s))"
                    " (println! (RESULT $code)))" % (connect(url), WAIT % "$c"))
    echoed = run(binary, directory, "!(let* (%s ($o %s) %s %s) (println! (RESULT $o $R1)))"
                 % (connect(url, options=trusted), WAIT % "$c", send("s", "echo\nsecret\n"), receive("r1")))
    malformed = run(binary, directory, '!(println! (RESULT (io:submit (tcp:connect "%s" 5000 4096 lines ((ca-file 7))))))' % url)
    server.stop()
    return [("tls without a trusted certificate", untrusted, ["(RESULT 60)"]),
            ("tls with the certificate as its ca-file", echoed,
             [shape('(RESULT (io:event C (tcp:connected C)) (io:event R (tcp:received C "secret")))')]),
            ("a malformed connection option", malformed,
             ['(RESULT (Error (io:submit) "expected (tcp:connect url connect-timeout-ms max-bytes lines|pieces|frames-be32|bytes), '
              'optionally followed by ((ca-file path) (proxy none) (error-detail structured) (transport posix))"))'])]


def framed_cases(url):
    send_utf8 = lambda name, text: (
        '((io:pending $%s) (io:submit (tcp:send $c (binary:utf8 "%s")))) ($%s %s)'
        % (name, text, name.upper(), WAIT % ("$" + name))
    )
    drain_framed = """
(= (drain-framed $c 0 $digest) $digest)
(= (drain-framed $c $n $digest)
   (let* (((io:pending $r) (io:submit (tcp:receive $c)))
          ((io:event $r (tcp:received $c $bytes)) (io:wait $r 5000)))
     (drain-framed $c (- $n 1) (str:sha256 (str:concat $digest (binary:from-utf8 $bytes))))))
"""
    return [
        ("frames-be32 echo and empty frame",
         "!(let* (%s ($o %s) %s %s %s %s %s %s %s ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s))"
         " (println! (RESULT $o $S1 $S2 $S3 (binary:from-utf8 $B1) (binary:from-utf8 $B2) (binary:from-utf8 $B3) $cx)))"
         % (connect(url, "frames-be32"), WAIT % "$c",
            send_utf8("m", "echo"), send_utf8("s1", "hello"), send_utf8("s2", ""), send_utf8("s3", "ελληνικά"),
            "((io:pending $r1) (io:submit (tcp:receive $c))) ((io:event $r1 (tcp:received $c $B1)) %s)" % (WAIT % "$r1"),
            "((io:pending $r2) (io:submit (tcp:receive $c))) ((io:event $r2 (tcp:received $c $B2)) %s)" % (WAIT % "$r2"),
            "((io:pending $r3) (io:submit (tcp:receive $c))) ((io:event $r3 (tcp:received $c $B3)) %s)" % (WAIT % "$r3"),
            WAIT % "$x"),
         ['(RESULT (io:event C (tcp:connected C)) (io:event S (tcp:sent C)) (io:event S (tcp:sent C))'
          ' (io:event S (tcp:sent C)) "hello" "" "ελληνικά" (io:event X (tcp:closed C "")))'],
         {"echo": [b"hello", b"", "ελληνικά".encode()]}),
        ("frames-be32 split header, partial payload, coalesced frames, wait-ready",
         "!(let* (%s ($o %s) %s"
         " ((io:pending $r1) (io:submit (tcp:receive $c)))"
         " ($ready (io:wait-ready $r1 5000))"
         " ((io:event $r1 (tcp:received $c $b1)) %s)"
         " ((io:pending $r2) (io:submit (tcp:receive $c))) ((io:event $r2 (tcp:received $c $b2)) %s)"
         " ((io:pending $r3) (io:submit (tcp:receive $c))) ((io:event $r3 (tcp:received $c $b3)) %s)"
         " %s)"
         " (println! (RESULT (== $ready (io:ready ($r1))) (binary:from-utf8 $b1) (binary:from-utf8 $b2) (binary:from-utf8 $b3) $R4)))"
         % (connect(url, "frames-be32"), WAIT % "$c", send_utf8("m", "split"),
            WAIT % "$r1", WAIT % "$r2", WAIT % "$r3", receive("r4")),
         ['(RESULT true "hello world" "two" "" (io:event R (tcp:closed C "")))'],
         {}),
        ("frames-be32 raw non-UTF-8 binary round-trip",
         "!(let* (%s ($o %s) %s"
         " ((io:pending $r1) (io:submit (tcp:receive $c))) ((io:event $r1 (tcp:received $c $raw)) %s)"
         " ($want (tensor:from-values u8 (5) (0 128 255 254 1)))"
         " ($match (== $raw $want))"
         " ($utf8err (binary:from-utf8 $raw))"
         " ((io:pending $s) (io:submit (tcp:send $c $raw))) ($S %s)"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s))"
         " (println! (RESULT $match $utf8err $S $cx)))"
         % (connect(url, "frames-be32"), WAIT % "$c", send_utf8("m", "binary"),
            WAIT % "$r1", WAIT % "$s", WAIT % "$x"),
         ['(RESULT true (Binary:Fault invalid-utf8) (io:event S (tcp:sent C)) (io:event X (tcp:closed C "")))'],
         {"binary": b"\x00\x80\xff\xfe\x01"}),
        ("frames-be32 oversized frame refused",
         "!(let* (%s ($o %s) %s %s) (println! (RESULT $R1)))"
         % (connect(url, "frames-be32", 50), WAIT % "$c", send_utf8("m", "oversize"), receive("r1")),
         ['(RESULT (io:event R (tcp:closed C "frame longer than max-bytes")))'],
         {}),
        ("frames-be32 truncated header closes cleanly after prior complete frame",
         "!(let* (%s ($o %s) %s"
         " ((io:pending $r1) (io:submit (tcp:receive $c))) ((io:event $r1 (tcp:received $c $b1)) %s)"
         " %s) (println! (RESULT (binary:from-utf8 $b1) $R2)))"
         % (connect(url, "frames-be32"), WAIT % "$c", send_utf8("m", "trunc_header"),
            WAIT % "$r1", receive("r2")),
         ['(RESULT "ok" (io:event R (tcp:closed C "truncated frame")))'],
         {}),
        ("frames-be32 truncated payload refused without delivering partial bytes",
         "!(let* (%s ($o %s) %s %s) (println! (RESULT $R1)))"
         % (connect(url, "frames-be32"), WAIT % "$c", send_utf8("m", "trunc_body"), receive("r1")),
         ['(RESULT (io:event R (tcp:closed C "truncated frame")))'],
         {}),
        ("frames-be32 send rejects plain string instead of Bytes",
         "!(let* (%s ($o %s) ($bad (io:submit (tcp:send $c \"not-bytes\")))"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s)) (println! (RESULT $bad)))"
         % (connect(url, "frames-be32"), WAIT % "$c", WAIT % "$x"),
         ['(RESULT (Error (io:submit) "expected (tcp:send connection bytes)"))'],
         {}),
        ("frames-be32 flood through a small queue",
         drain_framed + "!(let* (%s ($o %s) %s ((io:pending $t) (io:submit (timer:after 500))) ($slept %s)"
         " ($digest (drain-framed $c %d \"\"))) (println! (RESULT $digest)))"
         % (connect(url, "frames-be32", 16384), WAIT % "$c", send_utf8("m", "flood"), WAIT % "$t", FLOOD_COUNT),
         ['(RESULT "%s")' % flood_digest()],
         {}),
    ]


def bytes_cases(url, text_url):
    send_bytes = lambda name, text: (
        '((io:pending $%s) (io:submit (tcp:send $c (binary:utf8 "%s")))) ($%s %s)'
        % (name, text, name.upper(), WAIT % ("$" + name))
    )
    recv_all_helper = """
(= (recv-until-close $c $chunk-size $acc)
   (let* (((io:pending $r) (io:submit (tcp:receive $c $chunk-size)))
          ((io:event $r $out) (io:wait $r 5000)))
     (case $out
       (((tcp:received $c $b)
         (recv-until-close $c $chunk-size (tensor:concatenate $acc $b 0)))
        ((tcp:closed $c $reason) (Pair $acc $reason))))))
(= (recv-n $c $need $acc)
   (if (<= $need 0)
       $acc
       (let* (((io:pending $r) (io:submit (tcp:receive $c $need)))
              ((io:event $r (tcp:received $c $b)) (io:wait $r 5000))
              (($got) (tensor:shape $b)))
         (recv-n $c (- $need $got) (tensor:concatenate $acc $b 0)))))
"""
    return [
        ("bytes raw non-UTF-8 binary round-trip",
         recv_all_helper +
         "!(let* (%s ($o %s) %s"
         " ($raw (recv-n $c 9 (tensor:from-values u8 (0) ())))"
         " ($want (tensor:from-values u8 (9) (128 255 0 254 1 195 40 13 10)))"
         " ($match (== $raw $want))"
         " ($utf8err (binary:from-utf8 $raw))"
         " ((io:pending $s) (io:submit (tcp:send $c $raw))) ($S %s)"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s))"
         " (println! (RESULT $match $utf8err $S $cx)))"
         % (connect(url, "bytes"), WAIT % "$c", send_bytes("m", "binary\\n"),
            WAIT % "$s", WAIT % "$x"),
         ['(RESULT true (Binary:Fault invalid-utf8) (io:event S (tcp:sent C)) (io:event X (tcp:closed C "")))'],
         {"binary": b"\x80\xff\x00\xfe\x01\xc3\x28\r\n"}),
        ("bytes caller count slicing preserves FIFO order and 1-arg default",
         "!(let* (%s ($o %s) %s"
         " ((io:pending $t) (io:submit (timer:after 60))) ($slept %s)"
         " ((io:pending $r1) (io:submit (tcp:receive $c 3))) ((io:event $r1 (tcp:received $c $b1)) %s)"
         " ((io:pending $r2) (io:submit (tcp:receive $c 3))) ((io:event $r2 (tcp:received $c $b2)) %s)"
         " ((io:pending $r3) (io:submit (tcp:receive $c 3))) ((io:event $r3 (tcp:received $c $b3)) %s)"
         " ((io:pending $r4) (io:submit (tcp:receive $c))) ((io:event $r4 (tcp:received $c $b4)) %s)"
         " ((io:pending $r5) (io:submit (tcp:receive $c 3))) ($R5 %s)"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s))"
         " (println! (RESULT (binary:from-utf8 $b1) (binary:from-utf8 $b2) (binary:from-utf8 $b3)"
         " (binary:from-utf8 $b4) $R5 $cx)))"
         % (connect(url, "bytes"), WAIT % "$c", send_bytes("m", "slice\\n"), WAIT % "$t",
            WAIT % "$r1", WAIT % "$r2", WAIT % "$r3", WAIT % "$r4", WAIT % "$r5", WAIT % "$x"),
         ['(RESULT "012" "345" "678" "9" (io:event R (tcp:closed C "")) (io:event X (tcp:closed C "")))'],
         {}),
        ("bytes io:cancel on timed-out pending receive preserves connection and later bytes",
         recv_all_helper +
         "!(let* (%s ($o %s) %s"
         " ((io:pending $r1) (io:submit (tcp:receive $c 4096)))"
         " ((io:pending $t1) (io:submit (timer:after 40)))"
         " ((io:event $winner $ev) (io:wait 5000))"
         " ($timer-won (== $winner $t1))"
         " ($cancelled (io:cancel $r1))"
         " ((Pair $all $reason) (recv-until-close $c 4096 (tensor:from-values u8 (0) ())))"
         " ($want (tensor:from-values u8 (13) (97 102 116 101 114 45 99 97 110 99 101 108 255)))"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s))"
         " (println! (RESULT $timer-won $cancelled (== $all $want) $reason $cx)))"
         % (connect(url, "bytes"), WAIT % "$c", send_bytes("m", "cancel_idle\\n"), WAIT % "$x"),
         ['(RESULT true () true "" (io:event X (tcp:closed C "")))'],
         {}),
        ("bytes io:cancel after partial take untakes bytes in exact FIFO order",
         recv_all_helper +
         "!(let* (%s ($o %s) %s"
         " ((io:pending $t) (io:submit (timer:after 60))) ($slept %s)"
         " ((io:pending $r1) (io:submit (tcp:receive $c 2)))"
         " ($ready (io:wait-ready $r1 5000))"
         " ($cancelled (io:cancel $r1))"
         " ((Pair $all $reason) (recv-until-close $c 6 (tensor:from-values u8 (0) ())))"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s))"
         " (println! (RESULT (== $ready (io:ready ($r1))) $cancelled (binary:from-utf8 $all) $reason $cx)))"
         % (connect(url, "bytes"), WAIT % "$c", send_bytes("m", "cancel_buffered\\n"), WAIT % "$t", WAIT % "$x"),
         ['(RESULT true () "ABCDEF" "" (io:event X (tcp:closed C "")))'],
         {}),
        ("tcp:shutdown rdwr wakes pending receive promptly while leaving handle owned",
         "!(let* (%s ($o %s) %s"
         " ((io:pending $r1) (io:submit (tcp:receive $c 4096)))"
         " ((io:pending $t) (io:submit (timer:after 30))) ($slept %s)"
         " ((io:pending $sh) (io:submit (tcp:shutdown $c rdwr)))"
         " ($SH (io:wait $sh 1000))"
         " ($R1 (io:wait $r1 1000))"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s)"
         " ($late (io:submit (tcp:shutdown $c rdwr))))"
         " (println! (RESULT $SH $R1 $cx $late)))"
         % (connect(url, "bytes"), WAIT % "$c", send_bytes("m", "idle_shutdown\\n"), WAIT % "$t", WAIT % "$x"),
         ['(RESULT (io:event S (tcp:shut-down C)) (io:event R (tcp:closed C "")) (io:event X (tcp:closed C ""))'
          ' (Error (io:submit) "expected a TCP connection this runtime opened and has not released"))'],
         {}),
        ("tcp:shutdown rd drains buffered bytes then closes reads while writes still succeed",
         "!(let* (%s ($o %s) %s"
         " ((io:pending $t) (io:submit (timer:after 60))) ($slept %s)"
         " ((io:pending $sh) (io:submit (tcp:shutdown $c rd))) ($SH %s)"
         " ((io:pending $r1) (io:submit (tcp:receive $c 64))) ((io:event $r1 (tcp:received $c $b1)) %s)"
         " ((io:pending $r2) (io:submit (tcp:receive $c 64))) ($R2 %s)"
         " %s"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s))"
         " (println! (RESULT $SH (binary:from-utf8 $b1) $R2 $W $cx)))"
         % (connect(url, "bytes"), WAIT % "$c", send_bytes("m", "shut_rd\\n"), WAIT % "$t",
            WAIT % "$sh", WAIT % "$r1", WAIT % "$r2", send_bytes("w", "reply"), WAIT % "$x"),
         ['(RESULT (io:event S (tcp:shut-down C)) "queued" (io:event R (tcp:closed C ""))'
          ' (io:event W (tcp:sent C)) (io:event X (tcp:closed C "")))'],
         {"shut_rd": b"reply"}),
        ("tcp:shutdown wr signals peer EOF while reads still succeed and later sends fail cleanly",
         recv_all_helper +
         "!(let* (%s ($o %s) %s %s"
         " ((io:pending $sh) (io:submit (tcp:shutdown $c wr))) ($SH %s)"
         " ((io:pending $late) (io:submit (tcp:send $c (binary:utf8 \"too-late\")))) ($LATE %s)"
         " ((Pair $reply $reason) (recv-until-close $c 64 (tensor:from-values u8 (0) ())))"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s))"
         " (println! (RESULT $SH $LATE (binary:from-utf8 $reply) $reason $cx)))"
         % (connect(url, "bytes"), WAIT % "$c", send_bytes("m", "shut_wr\\n"),
            send_bytes("w", "half-close"), WAIT % "$sh", WAIT % "$late", WAIT % "$x"),
         ['(RESULT (io:event S (tcp:shut-down C)) (io:event L (tcp:closed C "write shut down"))'
          ' "peer-saw-eof" "" (io:event X (tcp:closed C "")))'],
         {"shut_wr": b"half-close"}),
        ("bytes and shutdown argument refusals",
         "!(let* (%s ($o %s)"
         " ($e1 (io:submit (tcp:receive $c 0)))"
         " ($e2 (io:submit (tcp:receive $c -5)))"
         " ($e3 (io:submit (tcp:send $c \"plain\")))"
         " ($e4 (io:submit (tcp:shutdown $c bogus)))"
         " ($e5 (io:submit (tcp:send $c (binary:utf8 \"a\") 0)))"
         " ($e6 (io:submit (tcp:send $c (binary:utf8 \"a\") -1)))"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s))"
         " (println! (RESULT $e1 $e2 $e3 $e4 $e5 $e6)))\n"
         "!(let* (%s ($o %s)"
         " ($e7 (io:submit (tcp:receive $c 4)))"
         " ($e8 (io:submit (tcp:send $c \"hi\" 100)))"
         " ((io:pending $x) (io:submit (tcp:close $c))) ($cx %s))"
         " (println! (RESULT $e7 $e8)))\n"
         "!(println! (RESULT"
         " (io:submit (tcp:connect \"%s\" 5000 4096 bytes ((proxy none) (proxy none))))"
         " (io:submit (tcp:connect \"%s\" 5000 4096 bytes ((proxy http))))"
         " (io:submit (tcp:connect \"%s\" 5000 4096 bytes ((error-detail bogus))))))"
         % (connect(url, "bytes"), WAIT % "$c", WAIT % "$x",
            connect(text_url, "pieces"), WAIT % "$c", WAIT % "$x",
            url, url, url),
         ['(RESULT (Error (io:submit) "expected (tcp:receive connection [max-bytes])")'
          ' (Error (io:submit) "expected (tcp:receive connection [max-bytes])")'
          ' (Error (io:submit) "expected (tcp:send connection bytes [timeout-ms])")'
          ' (Error (io:submit) "expected (tcp:shutdown connection rd|wr|rdwr)")'
          ' (Error (io:submit) "expected (tcp:send connection bytes [timeout-ms])")'
          ' (Error (io:submit) "expected (tcp:send connection bytes [timeout-ms])"))',
          '(RESULT (Error (io:submit) "expected (tcp:receive connection)")'
          ' (Error (io:submit) "expected (tcp:send connection text)"))',
          '(RESULT (Error (io:submit) "expected (tcp:connect url connect-timeout-ms max-bytes lines|pieces|frames-be32|bytes),'
          ' optionally followed by ((ca-file path) (proxy none) (error-detail structured) (transport posix))")'
          ' (Error (io:submit) "expected (tcp:connect url connect-timeout-ms max-bytes lines|pieces|frames-be32|bytes),'
          ' optionally followed by ((ca-file path) (proxy none) (error-detail structured) (transport posix))")'
          ' (Error (io:submit) "expected (tcp:connect url connect-timeout-ms max-bytes lines|pieces|frames-be32|bytes),'
          ' optionally followed by ((ca-file path) (proxy none) (error-detail structured) (transport posix))"))'],
         {}),
    ]


def structured_proxy_and_backpressure_checks(binary, directory, raw_url, bp_url, bp_server):
    """Verify structured OS errors, no-proxy isolation, and controlled backpressure cancel/deadline."""
    results = []
    # 1. Structured ECONNREFUSED: exact POSIX errno + non-empty detail, while default stays 4-element.
    res_refused, got_refused = run(
        binary, directory,
        '!(let* (((io:pending $c) (io:submit (tcp:connect "tcp://127.0.0.1:1" 5000 4096 bytes ((proxy none) (error-detail structured)))))'
        ' ((io:event $c (tcp:failed $c $code $text (tcp:os-error $errnum $detail))) (io:wait $c 5000)))'
        ' (println! (RESULT $code $errnum $detail)))'
    )
    ok_refused = (
        res_refused.returncode == 0
        and len(got_refused) == 1
        and got_refused[0].startswith(f'(RESULT 7 {errno.ECONNREFUSED} "')
        and "127.0.0.1" in got_refused[0]
    )
    results.append((
        "structured error on ECONNREFUSED reports exact POSIX errno",
        ok_refused,
        res_refused.returncode, got_refused, [f'(RESULT 7 {errno.ECONNREFUSED} "...127.0.0.1...")'], res_refused.stderr[-600:]
    ))

    # 2. Structured peer RST (ECONNRESET) during receive.
    res_rst, got_rst = run(
        binary, directory,
        '!(let* (((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes ((proxy none) (error-detail structured)))))'
        ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
        ' ((io:pending $s) (io:submit (tcp:send $c (binary:utf8 "rst\\n"))))'
        ' ((io:event $s (tcp:sent $c)) (io:wait $s 5000))'
        ' ((io:pending $r) (io:submit (tcp:receive $c 64)))'
        ' ((io:event $r (tcp:failed $c $code $text (tcp:os-error $errnum $detail))) (io:wait $r 5000))'
        ' ((io:pending $x) (io:submit (tcp:close $c))) ($cx (io:wait $x 5000)))'
        ' (println! (RESULT $code $errnum $detail)))' % raw_url
    )
    ok_rst = (
        res_rst.returncode == 0
        and len(got_rst) == 1
        and got_rst[0].startswith(f'(RESULT 56 {errno.ECONNRESET} "')
        and not got_rst[0].endswith(' "")')
    )
    results.append((
        "structured error on peer RST reports exact ECONNRESET",
        ok_rst,
        res_rst.returncode, got_rst, [f'(RESULT 56 {errno.ECONNRESET} "<non-empty detail>")'], res_rst.stderr[-600:]
    ))

    # 3. Structured DNS failure: explicit uncertainty (errno=0, never invented) + curl code 6 + detail.
    res_dns, got_dns = run(
        binary, directory,
        '!(let* (((io:pending $c) (io:submit (tcp:connect "tcp://nonexistent.invalid:6667" 3000 4096 bytes ((proxy none) (error-detail structured)))))'
        ' ((io:event $c (tcp:failed $c $code $text (tcp:os-error $errnum $detail))) (io:wait $c 5000)))'
        ' (println! (RESULT $code $errnum $detail)))'
    )
    ok_dns = (
        res_dns.returncode == 0
        and len(got_dns) == 1
        and got_dns[0].startswith('(RESULT 6 0 "')
        and "nonexistent.invalid" in got_dns[0]
    )
    results.append((
        "structured error on DNS failure keeps errno 0 with curl code 6",
        ok_dns,
        res_dns.returncode, got_dns, ['(RESULT 6 0 "...nonexistent.invalid...")'], res_dns.stderr[-600:]
    ))

    # 4. (proxy none) bypasses dead http_proxy / ALL_PROXY while default env proxy intercepts.
    proxy_env = dict(os.environ)
    proxy_env["http_proxy"] = "http://127.0.0.1:1"
    proxy_env["HTTP_PROXY"] = "http://127.0.0.1:1"
    proxy_env["ALL_PROXY"] = "socks5://127.0.0.1:1"
    proxy_env.pop("no_proxy", None)
    proxy_env.pop("NO_PROXY", None)
    res_noproxy, got_noproxy = run(
        binary, directory,
        '!(let* (((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes ((proxy none) (error-detail structured)))))'
        ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
        ' ((io:pending $s) (io:submit (tcp:send $c (binary:utf8 "ping\\n"))))'
        ' ((io:event $s (tcp:sent $c)) (io:wait $s 5000))'
        ' ((io:pending $r) (io:submit (tcp:receive $c 64)))'
        ' ((io:event $r (tcp:received $c $b)) (io:wait $r 5000))'
        ' ((io:pending $x) (io:submit (tcp:close $c))) ($cx (io:wait $x 5000)))'
        ' (println! (RESULT (binary:from-utf8 $b))))' % raw_url,
        env=proxy_env
    )
    results.append((
        "(proxy none) bypasses dead http_proxy and ALL_PROXY env vars",
        res_noproxy.returncode == 0 and got_noproxy == ['(RESULT "pong")'],
        res_noproxy.returncode, got_noproxy, ['(RESULT "pong")'], res_noproxy.stderr[-600:]
    ))
    res_withproxy, got_withproxy = run(
        binary, directory,
        '!(let* (((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes)))'
        ' ((io:event $c (tcp:failed $c $code $text)) (io:wait $c 5000)))'
        ' (println! (RESULT $code)))' % raw_url,
        env=proxy_env
    )
    results.append((
        "default without (proxy none) honors env proxy (control check)",
        res_withproxy.returncode == 0 and got_withproxy == ["(RESULT 7)"],
        res_withproxy.returncode, got_withproxy, ["(RESULT 7)"], res_withproxy.stderr[-600:]
    ))

    # 5. Controlled backpressure: native send deadline drops unsent tail exactly.
    t0 = time.monotonic()
    res_bp_timed, got_bp_timed = run(
        binary, directory,
        send_ended(bp_url, '((proxy none) (error-detail structured))') +
        '(= (dup-t $t $n) (if (<= $n 0) $t (dup-t (tensor:concatenate $t $t 0) (- $n 1))))\n'
        '!(let* (($big (dup-t (binary:utf8 "AAAAAAAAAAAAAAAA") 19))'
        ' ((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes ((proxy none) (error-detail structured)))))'
        ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
        ' ((io:pending $m) (io:submit (tcp:send $c (binary:utf8 "timed_bp\\n"))))'
        ' ((io:event $m (tcp:sent $c)) (io:wait $m 5000))'
        ' ((io:pending $ack) (io:submit (tcp:receive $c 1)))'
        ' ((io:event $ack (tcp:received $c $bang)) (io:wait $ack 5000))'
        ' ((io:pending $s) (io:submit (tcp:send $c $big 80)))'
        ' ((io:event $s (tcp:timed-out $c $sent)) (io:wait $s 30000)) ($told (send-ended))'
        ' ((io:pending $x) (io:submit (tcp:close $c)))'
        ' ((io:event $x (tcp:closed $c $r)) (io:wait $x 5000)))'
        ' (println! (RESULT $sent)))' % bp_url
    )
    elapsed_bp_timed = time.monotonic() - t0
    reported_sent = None
    if res_bp_timed.returncode == 0 and len(got_bp_timed) == 1:
        m = re.fullmatch(r"\(RESULT (\d+)\)", got_bp_timed[0])
        if m:
            reported_sent = int(m.group(1))
    for _ in range(600):
        if "timed_bp" in bp_server.observed:
            break
        time.sleep(0.05)
    peer_timed_bytes = bp_server.observed.get("timed_bp")
    ok_bp_timed = (
        reported_sent is not None
        and 0 < reported_sent < 8388608
        and peer_timed_bytes == reported_sent
        # Had the deadline not held, no tcp:timed-out would have come; the clock
        # only catches a hang, also where the machine has other work.
        and elapsed_bp_timed < 60.0
    )
    results.append((
        "controlled backpressure: timed tcp:send drops unsent tail byte-exactly",
        ok_bp_timed,
        res_bp_timed.returncode,
        [f"reported={reported_sent} peer={peer_timed_bytes} elapsed={elapsed_bp_timed:.3f}s"],
        ["0 < reported == peer < 8388608 and elapsed < 60.0s"],
        res_bp_timed.stderr[-600:]
    ))

    # 6. Controlled backpressure: io:cancel on untimed tcp:send synchronously drops unsent tail.
    res_bp_cancel, got_bp_cancel = run(
        binary, directory,
        send_ended(bp_url, '((proxy none) (error-detail structured))') +
        '(= (dup-t $t $n) (if (<= $n 0) $t (dup-t (tensor:concatenate $t $t 0) (- $n 1))))\n'
        '!(let* (($big (dup-t (binary:utf8 "AAAAAAAAAAAAAAAA") 19))'
        ' ((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes ((proxy none) (error-detail structured)))))'
        ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
        ' ((io:pending $m) (io:submit (tcp:send $c (binary:utf8 "cancel_bp\\n"))))'
        ' ((io:event $m (tcp:sent $c)) (io:wait $m 5000))'
        ' ((io:pending $ack) (io:submit (tcp:receive $c 1)))'
        ' ((io:event $ack (tcp:received $c $bang)) (io:wait $ack 5000))'
        ' ((io:pending $s) (io:submit (tcp:send $c $big)))'
        ' ((io:pending $t) (io:submit (timer:after 60)))'
        ' ((io:event $winner $ev) (io:wait 5000))'
        ' ($timer-won (== $winner $t))'
        ' ($cancelled (io:cancel $s)) ($told (send-ended))'
        ' ((io:pending $end) (io:submit (tcp:send $c (binary:utf8 "ENDMARK!"))))'
        ' ((io:event $end (tcp:sent $c)) (io:wait $end 5000))'
        ' ((io:pending $x) (io:submit (tcp:close $c)))'
        ' ((io:event $x (tcp:closed $c $r)) (io:wait $x 5000)))'
        ' (println! (RESULT $timer-won $cancelled)))' % bp_url
    )
    for _ in range(600):
        if "cancel_bp" in bp_server.observed:
            break
        time.sleep(0.05)
    peer_cancel = bp_server.observed.get("cancel_bp")
    ok_bp_cancel = (
        res_bp_cancel.returncode == 0
        and got_bp_cancel == ["(RESULT true ())"]
        and peer_cancel is not None
        and 8 < peer_cancel[0] < 8388608
        and peer_cancel[1] == b"ENDMARK!"
        and peer_cancel[2] is True
    )
    results.append((
        "controlled backpressure: io:cancel on tcp:send drops unsent tail and keeps conn live",
        ok_bp_cancel,
        res_bp_cancel.returncode,
        [f"got={got_bp_cancel} peer={peer_cancel}"],
        ["got=['(RESULT true ())'], 8 < total < 8388608, tail=b'ENDMARK!', prefix_all_A=True"],
        res_bp_cancel.stderr[-600:]
    ))
    return results


def posix_transport_checks(binary, directory, raw_server):
    """Separate qualification checks for explicit (transport posix) on plain tcp://."""
    results = []
    raw_url = "tcp://127.0.0.1:%d" % raw_server.port
    localhost_url = "tcp://localhost:%d" % raw_server.port
    bp_posix = BackpressureServer()
    bp_url = "tcp://127.0.0.1:%d" % bp_posix.port
    opts = "((transport posix) (error-detail structured))"

    # 1. Exact POSIX EAI_* DNS error via (tcp:gai-error EAI-CODE DETAIL).
    try:
        socket.getaddrinfo("nonexistent.invalid", 6667, 0, socket.SOCK_STREAM)
        expected_eai = socket.EAI_NONAME
    except socket.gaierror as exc:
        expected_eai = exc.errno
    res_gai, got_gai = run(
        binary, directory,
        '!(let* (((io:pending $c) (io:submit (tcp:connect "tcp://nonexistent.invalid:6667" 3000 4096 bytes %s)))'
        ' ((io:event $c (tcp:failed $c $code $text (tcp:gai-error $eai $detail))) (io:wait $c 5000)))'
        ' (println! (RESULT $code $eai $detail)))' % opts
    )
    ok_gai = (
        res_gai.returncode == 0
        and len(got_gai) == 1
        and got_gai[0].startswith(f'(RESULT 6 {expected_eai} "')
        and not got_gai[0].endswith(' "")')
    )
    results.append((
        "posix transport: DNS failure emits exact (tcp:gai-error EAI-CODE DETAIL)",
        ok_gai,
        res_gai.returncode, got_gai, [f'(RESULT 6 {expected_eai} "<gai_strerror>")'], res_gai.stderr[-600:]
    ))

    # 2. Exact POSIX errno on ECONNREFUSED and non-routable per-address ETIMEDOUT.
    res_ref, got_ref = run(
        binary, directory,
        '!(let* (((io:pending $c) (io:submit (tcp:connect "tcp://127.0.0.1:1" 5000 4096 bytes %s)))'
        ' ((io:event $c (tcp:failed $c $code $text (tcp:os-error $errnum $detail))) (io:wait $c 5000)))'
        ' (println! (RESULT $code $errnum $detail)))' % opts
    )
    ok_ref = (
        res_ref.returncode == 0
        and len(got_ref) == 1
        and got_ref[0].startswith(f'(RESULT 7 {errno.ECONNREFUSED} "')
        and "refused" in got_ref[0].lower()
    )
    results.append((
        "posix transport: ECONNREFUSED emits exact POSIX errno and strerror",
        ok_ref,
        res_ref.returncode, got_ref, [f'(RESULT 7 {errno.ECONNREFUSED} "...refused...")'], res_ref.stderr[-600:]
    ))

    t0 = time.monotonic()
    res_to, got_to = run(
        binary, directory,
        '!(let* (((io:pending $c) (io:submit (tcp:connect "tcp://192.0.2.1:6667" 80 4096 bytes %s)))'
        ' ((io:event $c (tcp:failed $c $code $text (tcp:os-error $errnum $detail))) (io:wait $c 5000)))'
        ' (println! (RESULT $code $errnum $detail)))' % opts
    )
    dt_to = time.monotonic() - t0
    ok_to = (
        res_to.returncode == 0
        and len(got_to) == 1
        and got_to[0].startswith(f'(RESULT 28 {errno.ETIMEDOUT} "')
        and dt_to < 2.0
    )
    results.append((
        "posix transport: per-address connect timeout emits exact ETIMEDOUT promptly",
        ok_to,
        res_to.returncode, [f"{got_to} dt={dt_to:.3f}s"],
        [f'(RESULT 28 {errno.ETIMEDOUT} "<strerror>") dt<2.0s'], res_to.stderr[-600:]
    ))

    # 3. Exact POSIX ECONNRESET on peer RST.
    res_rst, got_rst = run(
        binary, directory,
        '!(let* (((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes %s)))'
        ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
        ' ((io:pending $s) (io:submit (tcp:send $c (binary:utf8 "rst\\n"))))'
        ' ((io:event $s (tcp:sent $c)) (io:wait $s 5000))'
        ' ((io:pending $r) (io:submit (tcp:receive $c 64)))'
        ' ((io:event $r (tcp:failed $c $code $text (tcp:os-error $errnum $detail))) (io:wait $r 5000))'
        ' ((io:pending $x) (io:submit (tcp:close $c))) ($cx (io:wait $x 5000)))'
        ' (println! (RESULT $code $errnum $detail)))' % (raw_url, opts)
    )
    ok_rst = (
        res_rst.returncode == 0
        and len(got_rst) == 1
        and got_rst[0].startswith(f'(RESULT 56 {errno.ECONNRESET} "')
        and "reset" in got_rst[0].lower()
    )
    results.append((
        "posix transport: peer RST emits exact ECONNRESET and strerror",
        ok_rst,
        res_rst.returncode, got_rst, [f'(RESULT 56 {errno.ECONNRESET} "...reset...")'], res_rst.stderr[-600:]
    ))

    # 4. Hostname lookup + IPv6 bracketed literal + env proxy immunity + raw non-UTF-8 bytes.
    proxy_env = dict(os.environ)
    proxy_env["http_proxy"] = "http://127.0.0.1:1"
    proxy_env["ALL_PROXY"] = "socks5://127.0.0.1:1"
    res_host, got_host = run(
        binary, directory,
        '!(let* (((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes %s)))'
        ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
        ' ((io:pending $s) (io:submit (tcp:send $c (binary:utf8 "ping\\n"))))'
        ' ((io:event $s (tcp:sent $c)) (io:wait $s 5000))'
        ' ((io:pending $r) (io:submit (tcp:receive $c 64)))'
        ' ((io:event $r (tcp:received $c $b)) (io:wait $r 5000))'
        ' ((io:pending $x) (io:submit (tcp:close $c))) ($cx (io:wait $x 5000)))'
        ' (println! (RESULT (binary:from-utf8 $b))))' % (localhost_url, opts),
        env=proxy_env
    )
    results.append((
        "posix transport: localhost getaddrinfo round-trip immune to env proxies",
        res_host.returncode == 0 and got_host == ['(RESULT "pong")'],
        res_host.returncode, got_host, ['(RESULT "pong")'], res_host.stderr[-600:]
    ))

    try:
        v6_server = RawBytesServer(family=socket.AF_INET6, bind_host="::1")
    except OSError:
        v6_server = None
    if v6_server is not None:
        v6_url = "tcp://[::1]:%d" % v6_server.port
        res_v6, got_v6 = run(
            binary, directory,
            '(= (recv-n $c $need $acc)'
            '   (if (<= $need 0) $acc'
            '       (let* (((io:pending $r) (io:submit (tcp:receive $c $need)))'
            '              ((io:event $r (tcp:received $c $b)) (io:wait $r 5000))'
            '              (($got) (tensor:shape $b)))'
            '         (recv-n $c (- $need $got) (tensor:concatenate $acc $b 0)))))\n'
            '!(let* (((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes %s)))'
            ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
            ' ((io:pending $m) (io:submit (tcp:send $c (binary:utf8 "binary\\n"))))'
            ' ((io:event $m (tcp:sent $c)) (io:wait $m 5000))'
            ' ($raw (recv-n $c 9 (tensor:from-values u8 (0) ())))'
            ' ($want (tensor:from-values u8 (9) (128 255 0 254 1 195 40 13 10)))'
            ' ((io:pending $s) (io:submit (tcp:send $c $raw))) ($S (io:wait $s 5000))'
            ' ((io:pending $x) (io:submit (tcp:close $c))) ($cx (io:wait $x 5000)))'
            ' (println! (RESULT (== $raw $want) $S $cx)))' % (v6_url, opts),
            env=proxy_env
        )
        for _ in range(40):
            if "binary" in v6_server.observed:
                break
            time.sleep(0.05)
        v6_obs = v6_server.observed.get("binary")
        v6_server.stop()
        results.append((
            "posix transport: IPv6 [::1] raw non-UTF-8 binary round-trip",
            res_v6.returncode == 0
            and got_v6 == [shape('(RESULT true (io:event S (tcp:sent C)) (io:event X (tcp:closed C "")))')]
            and v6_obs == b"\x80\xff\x00\xfe\x01\xc3\x28\r\n",
            res_v6.returncode, [got_v6, v6_obs],
            [shape('(RESULT true (io:event S (tcp:sent C)) (io:event X (tcp:closed C "")))'), b"\x80\xff\x00\xfe\x01\xc3\x28\r\n"],
            res_v6.stderr[-600:]
        ))

    # 5. Direct POSIX worker: receive cancel + half-close wr/rd/rdwr prompt wake.
    res_half, got_half = run(
        binary, directory,
        '(= (recv-until-close $c $chunk-size $acc)'
        '   (let* (((io:pending $r) (io:submit (tcp:receive $c $chunk-size)))'
        '          ((io:event $r $out) (io:wait $r 5000)))'
        '     (case $out'
        '       (((tcp:received $c $b) (recv-until-close $c $chunk-size (tensor:concatenate $acc $b 0)))'
        '        ((tcp:closed $c $reason) (Pair $acc $reason))))))\n'
        '!(let* (((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes %s)))'
        ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
        ' ((io:pending $m) (io:submit (tcp:send $c (binary:utf8 "shut_wr\\n"))))'
        ' ((io:event $m (tcp:sent $c)) (io:wait $m 5000))'
        ' ((io:pending $w) (io:submit (tcp:send $c (binary:utf8 "half-close"))))'
        ' ((io:event $w (tcp:sent $c)) (io:wait $w 5000))'
        ' ((io:pending $sh) (io:submit (tcp:shutdown $c wr))) ($SH (io:wait $sh 5000))'
        ' ((io:pending $late) (io:submit (tcp:send $c (binary:utf8 "late")))) ($LATE (io:wait $late 5000))'
        ' ((Pair $reply $reason) (recv-until-close $c 64 (tensor:from-values u8 (0) ())))'
        ' ((io:pending $x) (io:submit (tcp:close $c))) ($cx (io:wait $x 5000)))'
        ' (println! (RESULT $SH $LATE (binary:from-utf8 $reply) $reason $cx)))\n'
        '!(let* (((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes %s)))'
        ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
        ' ((io:pending $m) (io:submit (tcp:send $c (binary:utf8 "idle_shutdown\\n"))))'
        ' ((io:event $m (tcp:sent $c)) (io:wait $m 5000))'
        ' ((io:pending $r1) (io:submit (tcp:receive $c 4096)))'
        ' ((io:pending $t) (io:submit (timer:after 30))) ($slept (io:wait $t 5000))'
        ' ((io:pending $sh) (io:submit (tcp:shutdown $c rdwr)))'
        ' ($SH (io:wait $sh 1000)) ($R1 (io:wait $r1 1000))'
        ' ((io:pending $x) (io:submit (tcp:close $c))) ($cx (io:wait $x 5000)))'
        ' (println! (RESULT $SH $R1 $cx)))' % (raw_url, opts, raw_url, opts)
    )
    want_half = [
        shape('(RESULT (io:event S (tcp:shut-down C)) (io:event L (tcp:closed C "write shut down")) "peer-saw-eof" "" (io:event X (tcp:closed C "")))'),
        shape('(RESULT (io:event S (tcp:shut-down C)) (io:event R (tcp:closed C "")) (io:event X (tcp:closed C "")))'),
    ]
    results.append((
        "posix transport: half-close wr and idle shutdown rdwr prompt wakeup",
        res_half.returncode == 0 and got_half == want_half,
        res_half.returncode, got_half, want_half, res_half.stderr[-600:]
    ))

    # 6. Controlled backpressure on direct POSIX worker: timed send exact byte receipt + io:cancel tail drop.
    t0 = time.monotonic()
    res_bp_timed, got_bp_timed = run(
        binary, directory,
        send_ended(bp_url, opts) +
        '(= (dup-t $t $n) (if (<= $n 0) $t (dup-t (tensor:concatenate $t $t 0) (- $n 1))))\n'
        '!(let* (($big (dup-t (binary:utf8 "AAAAAAAAAAAAAAAA") 19))'
        ' ((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes %s)))'
        ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
        ' ((io:pending $m) (io:submit (tcp:send $c (binary:utf8 "timed_bp\\n"))))'
        ' ((io:event $m (tcp:sent $c)) (io:wait $m 5000))'
        ' ((io:pending $ack) (io:submit (tcp:receive $c 1)))'
        ' ((io:event $ack (tcp:received $c $bang)) (io:wait $ack 5000))'
        ' ((io:pending $s) (io:submit (tcp:send $c $big 80)))'
        ' ((io:event $s (tcp:timed-out $c $sent)) (io:wait $s 30000)) ($told (send-ended))'
        ' ((io:pending $x) (io:submit (tcp:close $c)))'
        ' ((io:event $x (tcp:closed $c $r)) (io:wait $x 5000)))'
        ' (println! (RESULT $sent)))' % (bp_url, opts)
    )
    dt_bp = time.monotonic() - t0
    rep_sent = None
    if res_bp_timed.returncode == 0 and len(got_bp_timed) == 1:
        m = re.fullmatch(r"\(RESULT (\d+)\)", got_bp_timed[0])
        if m:
            rep_sent = int(m.group(1))
    for _ in range(600):
        if "timed_bp" in bp_posix.observed:
            break
        time.sleep(0.05)
    peer_timed = bp_posix.observed.get("timed_bp")
    results.append((
        "posix transport backpressure: timed tcp:send drops unsent tail byte-exactly",
        rep_sent is not None and 0 < rep_sent < 8388608 and peer_timed == rep_sent and dt_bp < 60.0,
        res_bp_timed.returncode, [f"reported={rep_sent} peer={peer_timed} dt={dt_bp:.3f}s"],
        ["0 < reported == peer < 8388608 and dt < 60.0s"], res_bp_timed.stderr[-600:]
    ))

    res_bp_cancel, got_bp_cancel = run(
        binary, directory,
        send_ended(bp_url, opts) +
        '(= (dup-t $t $n) (if (<= $n 0) $t (dup-t (tensor:concatenate $t $t 0) (- $n 1))))\n'
        '!(let* (($big (dup-t (binary:utf8 "AAAAAAAAAAAAAAAA") 19))'
        ' ((io:pending $c) (io:submit (tcp:connect "%s" 5000 4096 bytes %s)))'
        ' ((io:event $c (tcp:connected $c)) (io:wait $c 5000))'
        ' ((io:pending $m) (io:submit (tcp:send $c (binary:utf8 "cancel_bp\\n"))))'
        ' ((io:event $m (tcp:sent $c)) (io:wait $m 5000))'
        ' ((io:pending $ack) (io:submit (tcp:receive $c 1)))'
        ' ((io:event $ack (tcp:received $c $bang)) (io:wait $ack 5000))'
        ' ((io:pending $s) (io:submit (tcp:send $c $big)))'
        ' ((io:pending $t) (io:submit (timer:after 60)))'
        ' ((io:event $winner $ev) (io:wait 5000))'
        ' ($timer-won (== $winner $t))'
        ' ($cancelled (io:cancel $s)) ($told (send-ended))'
        ' ((io:pending $end) (io:submit (tcp:send $c (binary:utf8 "ENDMARK!"))))'
        ' ((io:event $end (tcp:sent $c)) (io:wait $end 5000))'
        ' ((io:pending $x) (io:submit (tcp:close $c)))'
        ' ((io:event $x (tcp:closed $c $r)) (io:wait $x 5000)))'
        ' (println! (RESULT $timer-won $cancelled)))' % (bp_url, opts)
    )
    for _ in range(600):
        if "cancel_bp" in bp_posix.observed:
            break
        time.sleep(0.05)
    peer_cancel = bp_posix.observed.get("cancel_bp")
    bp_posix.stop()
    results.append((
        "posix transport backpressure: io:cancel drops unsent tail and keeps conn live",
        res_bp_cancel.returncode == 0
        and got_bp_cancel == ["(RESULT true ())"]
        and peer_cancel is not None
        and 8 < peer_cancel[0] < 8388608
        and peer_cancel[1] == b"ENDMARK!"
        and peer_cancel[2] is True,
        res_bp_cancel.returncode, [f"got={got_bp_cancel} peer={peer_cancel}"],
        ["got=['(RESULT true ())'], 8 < total < 8388608, tail=b'ENDMARK!', prefix_all_A=True"],
        res_bp_cancel.stderr[-600:]
    ))

    # 7. (transport posix) refusals: tls://, unix://, ca-file, malformed URL, bad/dup option.
    res_refuse, got_refuse = run(
        binary, directory,
        '!(println! (RESULT'
        ' (io:submit (tcp:connect "tls://127.0.0.1:6697" 5000 4096 bytes ((transport posix))))'
        ' (io:submit (tcp:connect "unix:///tmp/nope.sock" 5000 4096 bytes ((transport posix))))'
        ' (io:submit (tcp:connect "tcp://127.0.0.1:6667" 5000 4096 bytes ((transport posix) (ca-file "/etc/hosts"))))'
        ' (io:submit (tcp:connect "tcp://127.0.0.1" 5000 4096 bytes ((transport posix))))'
        ' (io:submit (tcp:connect "tcp://127.0.0.1:6667" 5000 4096 bytes ((transport bogus))))'
        ' (io:submit (tcp:connect "tcp://127.0.0.1:6667" 5000 4096 bytes ((transport posix) (transport posix))))))'
    )
    want_refuse = [
        '(RESULT (Error (io:submit) "transport posix supports tcp:// URLs only")'
        ' (Error (io:submit) "transport posix supports tcp:// URLs only")'
        ' (Error (io:submit) "transport posix does not accept ca-file")'
        ' (Error (io:submit) "expected tcp://host:port for transport posix")'
        ' (Error (io:submit) "expected (tcp:connect url connect-timeout-ms max-bytes lines|pieces|frames-be32|bytes),'
        ' optionally followed by ((ca-file path) (proxy none) (error-detail structured) (transport posix))")'
        ' (Error (io:submit) "expected (tcp:connect url connect-timeout-ms max-bytes lines|pieces|frames-be32|bytes),'
        ' optionally followed by ((ca-file path) (proxy none) (error-detail structured) (transport posix))"))'
    ]
    results.append((
        "posix transport: refuses tls://, unix://, ca-file, malformed URL, and bad/dup options",
        res_refuse.returncode == 0 and got_refuse == want_refuse,
        res_refuse.returncode, got_refuse, want_refuse, res_refuse.stderr[-600:]
    ))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("binary", type=Path)
    arguments = parser.parse_args()
    binary = arguments.binary.resolve()
    with tempfile.TemporaryDirectory() as directory:
        result, _ = run(binary, directory, "!(println! (io:capabilities))")
    if "tcp" not in result.stdout.replace("(", " ").replace(")", " ").split():
        print("io tcp: skipped, this build has no TCP provider")
        return 0
    server = Server()
    framed_server = FramedServer()
    raw_server = RawBytesServer()
    bp_server = BackpressureServer()
    url = "tcp://127.0.0.1:%d" % server.port
    framed_url = "tcp://127.0.0.1:%d" % framed_server.port
    raw_url = "tcp://127.0.0.1:%d" % raw_server.port
    bp_url = "tcp://127.0.0.1:%d" % bp_server.port
    failures, total = [], 0
    with tempfile.TemporaryDirectory() as directory:
        for name, body, want, observed in cases(url):
            result, got = run(binary, directory, body)
            total += 1
            if result.returncode or got != [shape(w) for w in want]:
                failures.append((name, result.returncode, got, [shape(w) for w in want], result.stderr[-600:]))
            for behavior, facts in observed.items():
                total += 1
                for _ in range(40):
                    if behavior in server.observed:
                        break
                    time.sleep(0.05)
                if server.observed.get(behavior) != facts:
                    failures.append((name + " (server)", 0, server.observed.get(behavior), facts, ""))
        for name, body, want, observed in framed_cases(framed_url):
            result, got = run(binary, directory, body)
            total += 1
            if result.returncode or got != [shape(w) for w in want]:
                failures.append((name, result.returncode, got, [shape(w) for w in want], result.stderr[-600:]))
            for behavior, facts in observed.items():
                total += 1
                for _ in range(40):
                    if behavior in framed_server.observed:
                        break
                    time.sleep(0.05)
                if framed_server.observed.get(behavior) != facts:
                    failures.append((name + " (server)", 0, framed_server.observed.get(behavior), facts, ""))
        for name, body, want, observed in bytes_cases(raw_url, url):
            t0 = time.monotonic()
            result, got = run(binary, directory, body)
            elapsed = time.monotonic() - t0
            total += 1
            if result.returncode or got != [shape(w) for w in want]:
                failures.append((name, result.returncode, got, [shape(w) for w in want], result.stderr[-600:]))
            elif "wakes pending receive promptly" in name and elapsed > 2.5:
                failures.append((name + " (latency)", 0, [f"{elapsed:.3f}s"], ["< 2.5s"], ""))
            for behavior, facts in observed.items():
                total += 1
                for _ in range(40):
                    if behavior in raw_server.observed:
                        break
                    time.sleep(0.05)
                if raw_server.observed.get(behavior) != facts:
                    failures.append((name + " (server)", 0, raw_server.observed.get(behavior), facts, ""))
        for name, ok, code, got, want, err in structured_proxy_and_backpressure_checks(
                binary, directory, raw_url, bp_url, bp_server):
            total += 1
            if not ok:
                failures.append((name, code, got, want, err))
        for name, ok, code, got, want, err in posix_transport_checks(
                binary, directory, raw_server):
            total += 1
            if not ok:
                failures.append((name, code, got, want, err))
        for name, (result, got), want in tls_cases(binary, directory) or []:
            total += 1
            if got != want:
                failures.append((name, result.returncode, got, want, result.stderr[-600:]))
    server.stop()
    framed_server.stop()
    raw_server.stop()
    bp_server.stop()
    for name, code, got, want, err in failures:
        print("FAIL %s (exit %s):\n  got  %s\n  want %s\n  %s" % (name, code, str(got)[:600], want, err.strip()[:300]))
    print("io tcp: %d checks, %d failures" % (total, len(failures)))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
