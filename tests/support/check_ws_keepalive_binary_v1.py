#!/usr/bin/env python3
"""Verify native WebSocket keepalive, pong/close deadlines, and opt-in binary
text-vs-bytes distinction across HE, PeTTa, and Prime dialects with accelerated
millisecond controls and real RFC 6455 wire frames."""
from __future__ import annotations

import argparse
import base64
import hashlib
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


def run_cetta(binary: Path, dialect: str, code: str, timeout: float = 20.0) -> subprocess.CompletedProcess[str]:
    cmd = [str(binary), "--lang", dialect]
    if dialect == "petta":
        cmd += ["--profile", "extended"]
    cmd.append("/dev/stdin")
    env = os.environ.copy()
    for k in ("http_proxy", "https_proxy", "HTTP_PROXY", "HTTPS_PROXY", "all_proxy", "ALL_PROXY"):
        env.pop(k, None)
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


def _recv_exact(conn: socket.socket, n: int) -> bytes | None:
    buf = bytearray()
    while len(buf) < n:
        try:
            chunk = conn.recv(n - len(buf))
        except socket.timeout:
            return b"" if not buf else None
        except OSError:
            return None
        if not chunk:
            return None
        buf.extend(chunk)
    return bytes(buf)


def _read_frame(conn: socket.socket) -> tuple[int, bytes] | None:
    hdr = _recv_exact(conn, 2)
    if hdr is None:
        return None
    if hdr == b"":
        return (-1, b"")
    opcode = hdr[0] & 0x0F
    masked = bool(hdr[1] & 0x80)
    length = hdr[1] & 0x7F
    if length == 126:
        ext = _recv_exact(conn, 2)
        if not ext or len(ext) < 2:
            return None
        length = struct.unpack("!H", ext)[0]
    elif length == 127:
        ext = _recv_exact(conn, 8)
        if not ext or len(ext) < 8:
            return None
        length = struct.unpack("!Q", ext)[0]
    mask = _recv_exact(conn, 4) if masked else b""
    if masked and (not mask or len(mask) < 4):
        return None
    payload = _recv_exact(conn, length) if length else b""
    if payload is None or len(payload) < length:
        return None
    if masked:
        payload = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
    return opcode, payload


def _encode_frame(opcode: int, payload: bytes) -> bytes:
    header = bytearray([0x80 | (opcode & 0x0F)])
    n = len(payload)
    if n < 126:
        header.append(n)
    elif n < 65536:
        header.append(126)
        header.extend(struct.pack("!H", n))
    else:
        header.append(127)
        header.extend(struct.pack("!Q", n))
    return bytes(header) + payload


class ScriptedWsServer:
    def __init__(self) -> None:
        self.lock = threading.Lock()
        self.pings: list[bytes] = []
        self.texts: list[str] = []
        self.binaries: list[bytes] = []
        self.closes: list[tuple[int, str]] = []
        self.reply_to_pings: bool = True
        self.corrupt_pong: bool = False
        self.ignore_close: bool = False
        self.delay_close_reply_s: float = 0.0
        self.close_reply_reason: str = "late"
        self.initial_frames: list[tuple[int, bytes]] = []

        self._srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self._srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self._srv.bind(("127.0.0.1", 0))
        self._srv.listen(8)
        self._srv.settimeout(0.1)
        self.port = self._srv.getsockname()[1]
        self._stop = threading.Event()
        self._thread = threading.Thread(target=self._accept_loop, daemon=True)

    def reset(self) -> None:
        with self.lock:
            self.pings.clear()
            self.texts.clear()
            self.binaries.clear()
            self.closes.clear()
            self.reply_to_pings = True
            self.corrupt_pong = False
            self.ignore_close = False
            self.delay_close_reply_s = 0.0
            self.close_reply_reason = "late"
            self.initial_frames = []

    def url(self) -> str:
        return f"ws://127.0.0.1:{self.port}/ws"

    def start(self) -> "ScriptedWsServer":
        self._thread.start()
        return self

    def stop(self) -> None:
        self._stop.set()
        try:
            self._srv.close()
        except OSError:
            pass
        self._thread.join(timeout=2.0)

    def _accept_loop(self) -> None:
        while not self._stop.is_set():
            try:
                conn, _ = self._srv.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._serve_one, args=(conn,), daemon=True).start()

    def _serve_one(self, conn: socket.socket) -> None:
        conn.settimeout(2.0)
        try:
            buf = bytearray()
            while b"\r\n\r\n" not in buf and len(buf) < 16384:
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
            with self.lock:
                init_f = list(self.initial_frames)
            for op, pl in init_f:
                conn.sendall(_encode_frame(op, pl))
            conn.settimeout(0.05)
            while not self._stop.is_set():
                fr = _read_frame(conn)
                if fr is None:
                    break
                op, pl = fr
                if op == -1:
                    continue
                if op == 0x9:
                    with self.lock:
                        self.pings.append(pl)
                        do_reply = self.reply_to_pings
                        corrupt = self.corrupt_pong
                    if do_reply:
                        conn.sendall(_encode_frame(0xA, b"XXXX" if corrupt else pl))
                elif op == 0x1:
                    txt = pl.decode("utf-8", errors="replace")
                    with self.lock:
                        self.texts.append(txt)
                    conn.sendall(_encode_frame(0x1, f"echo:{txt}".encode()))
                elif op == 0x2:
                    with self.lock:
                        self.binaries.append(pl)
                    conn.sendall(_encode_frame(0x2, b"BIN:" + pl))
                elif op == 0x8:
                    code = struct.unpack("!H", pl[:2])[0] if len(pl) >= 2 else 1005
                    reason = pl[2:].decode("utf-8", errors="replace") if len(pl) > 2 else ""
                    with self.lock:
                        self.closes.append((code, reason))
                        ignore = self.ignore_close
                        delay = self.delay_close_reply_s
                        rep_reason = self.close_reply_reason
                    if ignore:
                        # Hold socket open without sending a Close frame so client close-timeout fires.
                        end = time.monotonic() + 1.5
                        while not self._stop.is_set() and time.monotonic() < end:
                            try:
                                more = conn.recv(64)
                                if not more:
                                    break
                            except socket.timeout:
                                continue
                            except OSError:
                                break
                        break
                    if delay > 0:
                        time.sleep(delay)
                        conn.sendall(_encode_frame(0x8, struct.pack("!H", code) + rep_reason.encode("utf-8")))
                    else:
                        conn.sendall(_encode_frame(0x8, pl[:2]))
                    break
        except OSError:
            pass
        finally:
            try:
                conn.close()
            except OSError:
                pass

    def __enter__(self) -> "ScriptedWsServer":
        return self.start()

    def __exit__(self, *args: object) -> None:
        self.stop()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("binary", type=Path)
    args = ap.parse_args()
    binary = args.binary.resolve()
    if "ws" not in io_providers(binary):
        print("SKIP: ws-keepalive-binary needs the WebSocket client")
        return 0

    checks = 0
    failures = 0

    def check(label: str, cond: bool, detail: object = "") -> None:
        nonlocal checks, failures
        checks += 1
        if not cond:
            failures += 1
            print(f"FAIL {label}: {detail}", file=sys.stderr)

    raw_bin_payload = b"\x00\x01\x89PNG\xff\xfe\x80\x00END"
    raw_send_payload = b"\x00\xab\xcd\x00\xff"

    with ScriptedWsServer() as srv, tempfile.TemporaryDirectory() as td:
        url = srv.url()
        out_file = Path(td) / "recv_bin.dat"
        in_file = Path(td) / "send_bin.dat"
        in_file.write_bytes(raw_send_payload)

        for dialect in languages(binary):
            hdr = "(scope:profile lexical-fresh per-call reference)\n" if dialect == "prime" else ""
            preamble = hdr + """
!(import! &self (library io))
!(import! &self (library str))
!(import! &self (library fs))
(= (await $req)
   (case (io:submit $req)
     (((io:pending $id) (io:wait $id 5000))
      ($o $o))))
"""
            # 1. Default ws:connect STILL rejects binary frames with 1003 and sends 0 unsolicited pings
            srv.reset()
            srv.initial_frames = [(0x2, raw_bin_payload)]
            p = run_cetta(binary, dialect, preamble + f"""
!(case (await (ws:connect "{url}" 5000 65536))
   (((io:event $eid (ws:connected $c)) (await (ws:receive $c)))
    ($o $o)))
""")
            out = parse_lines(dialect, p.stdout)[-1]
            check(f"{dialect} default rejects binary with 1003",
                  "(ws:closed " in out and "1003" in out and "binary messages are not accepted" in out, out)

            # 2. Opt-in (binary accept): interleaved text -> ws:message, binary -> ws:binary (NUL-safe),
            #    ws:send-binary -> opcode 0x2, cancelled recv preserves ws:binary!
            srv.reset()
            srv.initial_frames = [(0x1, b"hello-text"), (0x2, raw_bin_payload)]
            if out_file.exists():
                out_file.unlink()
            p = run_cetta(binary, dialect, preamble + f"""
!(case (await (ws:connect "{url}" 5000 65536 ((binary accept))))
   (((io:event $eid (ws:connected $c))
     (case (await (ws:receive $c))
       (((io:event $r1id (ws:message $c1 $txt))
         (case (await (ws:receive $c))
           (((io:event $r2id (ws:binary $c2 $bin))
             (case (fs:open-write "{out_file}" ("create" "truncate") 420)
               (((NativeHandle $wk $wi)
                 (case (fs:write-all (NativeHandle $wk $wi) $bin)
                   (($wr (case (fs:close (NativeHandle $wk $wi))
                           (($wc
                             (case (fs:open-read "{in_file}" file)
                               (((NativeHandle $rk $ri)
                                 (case (fs:read-chunk (NativeHandle $rk $ri) 64)
                                   (((fs:chunk $to-send $rn)
                                     (case (fs:close (NativeHandle $rk $ri))
                                       (($rc
                                         (case (await (ws:send-binary $c $to-send))
                                           (((io:event $sid (ws:sent $cs))
                                             (case (await (ws:receive $c))
                                               (((io:event $r3id (ws:binary $c3 $echo-bin))
                                                 (case (await (ws:close $c 1000 "bin-done"))
                                                   (($cl (BinRoundtrip $txt (str:byte-length $bin) (str:byte-length $echo-bin))))))
                                                ($e3 (Err3 $e3)))))
                                            ($es (ErrS $es))))))))
                                    ($er (ErrR $er)))))
                                ($eo (ErrO $eo)))))))))))
                ($ew (ErrW $ew)))))
            ($e2 (Err2 $e2)))))
        ($e1 (Err1 $e1)))))
    ($o $o)))
""")
            out = parse_lines(dialect, p.stdout)[-1]
            check(f"{dialect} binary accept rc==0", p.returncode == 0, p.stderr)
            check(f"{dialect} binary accept text+binary+send-binary roundtrip",
                  out == f'(BinRoundtrip "hello-text" {len(raw_bin_payload)} {len(raw_send_payload) + 4})',
                  out)
            check(f"{dialect} binary accept exact bytes with NUL on disk",
                  out_file.exists() and out_file.read_bytes() == raw_bin_payload,
                  out_file.read_bytes() if out_file.exists() else "missing")
            with srv.lock:
                check(f"{dialect} server received ws:send-binary opcode 0x2 exact bytes",
                      srv.binaries == [raw_send_payload], srv.binaries)

            # 3. Healthy keepalive: (ping-interval 60) (ping-timeout 150) over 220ms -> >=3 real pings, stays open!
            srv.reset()
            p = run_cetta(binary, dialect, preamble + f"""
!(case (await (ws:connect "{url}" 5000 65536 ((ping-interval 60) (ping-timeout 150))))
   (((io:event $eid (ws:connected $c))
     (case (await (timer:after 230))
       (($t (case (await (ws:send $c "still-alive"))
              (($s (case (await (ws:receive $c))
                     (($r (case (await (ws:close $c 1000 "ka-ok"))
                            (($cl ($r $cl))))))))))))))
    ($o $o)))
""")
            out = parse_lines(dialect, p.stdout)[-1]
            with srv.lock:
                pings = list(srv.pings)
            check(f"{dialect} healthy keepalive stays open and exchanges msg",
                  p.returncode == 0 and '"echo:still-alive"' in out and "(ws:closed " in out, out)
            check(f"{dialect} healthy keepalive sent >=3 real 4-byte RFC6455 pings",
                  len(pings) >= 3 and all(len(x) == 4 for x in pings) and len(set(pings)) == len(pings),
                  pings)

            # 4. Keepalive pong timeout: peer ignores pings -> closes with 1011 "keepalive ping timeout"
            srv.reset()
            srv.reply_to_pings = False
            t0 = time.monotonic()
            p = run_cetta(binary, dialect, preamble + f"""
!(case (await (ws:connect "{url}" 5000 65536 ((ping-interval 50) (ping-timeout 80))))
   (((io:event $eid (ws:connected $c)) (await (ws:receive $c)))
    ($o $o)))
""")
            dt = time.monotonic() - t0
            out = parse_lines(dialect, p.stdout)[-1]
            with srv.lock:
                pings = list(srv.pings)
                closes = list(srv.closes)
            check(f"{dialect} keepalive timeout closes 1011 quickly",
                  p.returncode == 0 and "1011" in out and "keepalive ping timeout" in out and dt < 1.5,
                  (dt, out))
            check(f"{dialect} keepalive timeout observed real ping + 1011 close frame",
                  len(pings) >= 1 and any(c == 1011 and r == "keepalive ping timeout" for c, r in closes),
                  (pings, closes))

            # 5. Keepalive corrupted/mismatched pong STILL triggers 1011 timeout
            srv.reset()
            srv.reply_to_pings = True
            srv.corrupt_pong = True
            p = run_cetta(binary, dialect, preamble + f"""
!(case (await (ws:connect "{url}" 5000 65536 ((ping-interval 40) (ping-timeout 80))))
   (((io:event $eid (ws:connected $c)) (await (ws:receive $c)))
    ($o $o)))
""")
            out = parse_lines(dialect, p.stdout)[-1]
            check(f"{dialect} keepalive mismatched pong still times out 1011",
                  p.returncode == 0 and "1011" in out and "keepalive ping timeout" in out, out)

            # 6. Keepalive ping-interval > 0 with ping-timeout 0 (no pong deadline) stays open even with silent peer
            srv.reset()
            srv.reply_to_pings = False
            p = run_cetta(binary, dialect, preamble + f"""
!(case (await (ws:connect "{url}" 5000 65536 ((ping-interval 50) (ping-timeout 0))))
   (((io:event $eid (ws:connected $c))
     (case (await (timer:after 180))
       (($t (case (await (ws:send $c "no-pong-ok"))
              (($s (case (await (ws:receive $c))
                     (($r (case (await (ws:close $c 1000 "done"))
                            (($cl $r)))))))))))))
    ($o $o)))
""")
            out = parse_lines(dialect, p.stdout)[-1]
            with srv.lock:
                pings = list(srv.pings)
            check(f"{dialect} keepalive ping-timeout=0 stays open with silent peer",
                  p.returncode == 0 and '"echo:no-pong-ok"' in out and len(pings) >= 2, (out, pings))

            # 7. Close timeout (100 ms) against stalled peer completes in ~100-400 ms (vs 5000ms default)
            srv.reset()
            srv.ignore_close = True
            t0 = time.monotonic()
            p = run_cetta(binary, dialect, preamble + f"""
!(case (await (ws:connect "{url}" 5000 65536 ((close-timeout 100))))
   (((io:event $eid (ws:connected $c)) (await (ws:close $c 1000 "short-close")))
    ($o $o)))
""")
            dt = time.monotonic() - t0
            out = parse_lines(dialect, p.stdout)[-1]
            check(f"{dialect} close-timeout 100ms finishes before 5000ms default",
                  p.returncode == 0 and "(ws:closed " in out and '"short-close"' in out and 0.08 <= dt < 1.0,
                  (dt, out))

            # 8. Close timeout 0ms finishes immediately
            srv.reset()
            srv.ignore_close = True
            t0 = time.monotonic()
            p = run_cetta(binary, dialect, preamble + f"""
!(case (await (ws:connect "{url}" 5000 65536 ((close-timeout 0))))
   (((io:event $eid (ws:connected $c)) (await (ws:close $c 1000 "zero-close")))
    ($o $o)))
""")
            dt = time.monotonic() - t0
            out = parse_lines(dialect, p.stdout)[-1]
            check(f"{dialect} close-timeout 0ms finishes immediately",
                  p.returncode == 0 and "(ws:closed " in out and '"zero-close"' in out and dt < 0.5,
                  (dt, out))

            # 9. Close timeout none waits for delayed peer Close (250ms) and receives peer's close reason
            srv.reset()
            srv.delay_close_reply_s = 0.25
            srv.close_reply_reason = "peer-late-ack"
            t0 = time.monotonic()
            p = run_cetta(binary, dialect, preamble + f"""
!(case (await (ws:connect "{url}" 5000 65536 ((close-timeout none))))
   (((io:event $eid (ws:connected $c)) (await (ws:close $c 1000 "wait-none")))
    ($o $o)))
""")
            dt = time.monotonic() - t0
            out = parse_lines(dialect, p.stdout)[-1]
            check(f"{dialect} close-timeout none waits for delayed peer close",
                  p.returncode == 0 and "(ws:closed " in out and '"peer-late-ack"' in out and dt >= 0.22,
                  (dt, out))

            # 10. ws:send UTF-8 text containing embedded NUL -> opcode 0x1 TEXT exact bytes + ws:close 1011!
            srv.reset()
            nul_text = b"alpha\x00beta\x00\xe2\x9c\x93"
            nul_in = Path(td) / f"nul_text_in_{dialect}.txt"
            nul_out = Path(td) / f"nul_text_out_{dialect}.txt"
            nul_in.write_bytes(nul_text)
            if nul_out.exists():
                nul_out.unlink()
            p = run_cetta(binary, dialect, preamble + f"""
!(case (await (ws:connect "{url}" 5000 65536))
   (((io:event $eid (ws:connected $c))
     (case (fs:open-read "{nul_in}" file)
       (((NativeHandle $rk $ri)
         (case (fs:read-chunk (NativeHandle $rk $ri) 64)
           (((fs:chunk $txt $rn)
             (case (fs:close (NativeHandle $rk $ri))
               (($rc
                 (case (await (ws:send $c $txt))
                   (((io:event $sid (ws:sent $cs))
                     (case (await (ws:receive $c))
                       (((io:event $rid (ws:message $cm $echo))
                         (case (fs:open-write "{nul_out}" ("create" "truncate") 420)
                           (((NativeHandle $wk $wi)
                             (case (fs:write-all (NativeHandle $wk $wi) $echo)
                               (($wr (case (fs:close (NativeHandle $wk $wi))
                                       (($wc
                                         (case (await (ws:close $c 1011 "body-exception"))
                                           (((io:event $cid (ws:closed $cc $code $reason))
                                             (NulTextAnd1011 (str:byte-length $echo) $code))
                                            ($ec (ErrC $ec)))))))))))
                            ($ew (ErrW $ew)))))
                        ($er (ErrRecv $er)))))
                    ($es (ErrSend $es))))))))
            ($erd (ErrRd $erd)))))
        ($eo (ErrOpen $eo)))))
    ($o $o)))
""")
            lines10 = parse_lines(dialect, p.stdout)
            out = lines10[-1] if lines10 else p.stderr.strip()
            with srv.lock:
                got_texts = list(srv.texts)
                got_bins = list(srv.binaries)
                got_closes = list(srv.closes)
            check(f"{dialect} ws:send NUL UTF-8 text + ws:close 1011 result",
                  p.returncode == 0 and out == f"(NulTextAnd1011 {len(nul_text) + 5} 1011)",
                  out)
            check(f"{dialect} ws:send NUL UTF-8 observed on wire as opcode 0x1 TEXT (not binary)",
                  got_texts == [nul_text.decode("utf-8")] and got_bins == [],
                  (got_texts, got_bins))
            check(f"{dialect} ws:message echoed NUL UTF-8 exact bytes on disk",
                  nul_out.exists() and nul_out.read_bytes() == b"echo:" + nul_text,
                  nul_out.read_bytes() if nul_out.exists() else "missing")
            check(f"{dialect} ws:close 1011 observed on wire as opcode 0x8 CLOSE",
                  (1011, "body-exception") in got_closes,
                  got_closes)

        # 11. PeTTa-specific option validation, reserved close-code refusals (without leaking conn),
        #     and untake binary preservation on io:cancel
        srv.reset()
        srv.initial_frames = [(0x2, raw_bin_payload)]
        cancel_code = f"""
!(import! &self (library io))
!(import! &self (library str))
!(io:try-submit (ws:connect "{url}" 5000 65536 ((ping-interval -1))))
!(io:try-submit (ws:connect "{url}" 5000 65536 ((ping-interval 10) (ping-interval 20))))
!(io:try-submit (ws:connect "{url}" 5000 65536 ((binary maybe))))
!(io:try-submit (ws:connect "{url}" 5000 65536 ((close-timeout 10) (close-timeout none))))
!(case (io:submit (ws:connect "{url}" 5000 65536 ((binary accept))))
   (((io:pending $cid)
     (case (io:wait $cid 5000)
       (((io:event $_ (ws:connected $c))
         (let* (($t (io:wait (case (io:submit (timer:after 60)) (((io:pending $tid) $tid))) 500))
                ((io:pending $r1) (io:submit (ws:receive $c)))
                ($_ (io:wait-ready $r1 5000))
                ($canc (io:cancel $r1))
                ((io:pending $r2) (io:submit (ws:receive $c)))
                ($ev2 (io:wait $r2 5000))
                ($bad999 (io:try-submit (ws:close $c 999 "bad")))
                ($bad1004 (io:try-submit (ws:close $c 1004 "bad")))
                ($bad1005 (io:try-submit (ws:close $c 1005 "bad")))
                ($bad1006 (io:try-submit (ws:close $c 1006 "bad")))
                ($bad1015 (io:try-submit (ws:close $c 1015 "bad")))
                ($bad2999 (io:try-submit (ws:close $c 2999 "bad")))
                ($bad5000 (io:try-submit (ws:close $c 5000 "bad")))
                ((io:pending $clid) (io:submit (ws:close $c 1000 "ok")))
                ($cl-ev (io:wait $clid 5000)))
           ($canc
            (case $ev2 (((io:event $_ (ws:binary $_ $b)) (UntakeBinOk (str:byte-length $b))) ($o $o)))
            (BadCloseRefusals $bad999 $bad1004 $bad1005 $bad1006 $bad1015 $bad2999 $bad5000)
            (CleanCloseAfterRefusal (case $cl-ev (((io:event $_ (ws:closed $_ $cc $cr)) ($cc $cr)) ($o $o)))))))
        ($o $o))))
    ($o $o)))
"""
        p = run_cetta(binary, "petta", cancel_code)
        res = parse_lines("petta", p.stdout)[-5:]
        check("petta invalid ping-interval -1 refused", res[0] == "(io:failed)", res)
        check("petta duplicate ping-interval refused", res[1] == "(io:failed)", res)
        check("petta invalid binary mode refused", res[2] == "(io:failed)", res)
        check("petta duplicate close-timeout refused", res[3] == "(io:failed)", res)
        check("petta io:cancel untake preserves ws:binary",
              f"(UntakeBinOk {len(raw_bin_payload)})" in res[4], res[4])
        check("petta invalid/reserved close codes 999/1004/1005/1006/1015/2999/5000 all refused",
              "(BadCloseRefusals (io:failed) (io:failed) (io:failed) (io:failed) (io:failed) (io:failed) (io:failed))" in res[4],
              res[4])
        check("petta connection still closes cleanly after invalid close-code refusals",
              '(CleanCloseAfterRefusal (1000 ""))' in res[4], res[4])

    print(f"ws keepalive+binary: {checks} checks, {failures} failures")
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
