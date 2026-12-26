#!/usr/bin/env python3
"""Verification for CeTTa direct evaluator-owned raw TCP listeners, kernel
MSG_DONTWAIT partial send/receive, distinct read-EOF/write-half states
(pre-FIN drain + write-after-FIN), cooperative kernel poll(2) tcp:watch,
detachment safety, FD hygiene, and RPC bidirectional + reconnect replay.
"""
from __future__ import annotations

import json
import os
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

from engine_features import languages

POLLIN = select.POLLIN        # 1
POLLOUT = select.POLLOUT      # 4
POLLERR = select.POLLERR      # 8
POLLHUP = select.POLLHUP      # 16
POLLNVAL = select.POLLNVAL    # 32
POLLRDHUP = select.POLLRDHUP  # 8192


def run_cetta(
    binary: Path,
    code: str,
    *,
    lang: str = "petta",
    use_strace: bool = False,
    timeout: float = 25.0,
) -> tuple[int, str, str, dict[str, int] | None]:
    with tempfile.TemporaryDirectory(prefix="cetta_tcp_direct_") as td:
        prog = Path(td) / "prog.metta"
        prog.write_text(code, encoding="utf-8")
        slog = Path(td) / "strace.log"
        cmd = [str(binary), "--lang", lang, str(prog)]
        if use_strace:
            cmd = ["strace", "-f", "-e", "trace=execve", "-o", str(slog)] + cmd
        p = subprocess.run(
            cmd,
            cwd=td,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        st = None
        if use_strace:
            txt = slog.read_text(encoding="utf-8", errors="replace")
            execs = [ln for ln in txt.splitlines() if "execve(" in ln and "= 0" in ln]
            py_refs = [ln for ln in txt.splitlines() if "python" in ln.lower()]
            st = {"exec_count": len(execs), "python_references": len(py_refs)}
        return p.returncode, p.stdout, p.stderr, st


def parse_json_last(stdout: str) -> Any:
    for ln in reversed(stdout.splitlines()):
        s = ln.strip()
        if s.startswith('"{') and s.endswith('}"'):
            return json.loads(json.loads(s))
        if s.startswith("{") and s.endswith("}"):
            return json.loads(s)
    raise AssertionError(f"No JSON object in stdout: {stdout!r}")


def check_prefin_drain_and_write_after_fin(binary: Path) -> int:
    """Distinct read-EOF and write-half states:
      1. Peer sends 13 bytes + shutdown(SHUT_WR) (FIN, read side stays open).
      2. CeTTa observes exact POLLIN|POLLRDHUP (8193), drains 5 + 8 bytes, then
         observes (tcp:eof cid) while write half stays open.
      3. CeTTa observes POLLOUT (4) and writes 14 bytes AFTER FIN via nowait.
      4. Peer receives exact 14 bytes, CeTTa calls (tcp:shutdown cid wr), peer
         sees EOF, and subsequent nowait send fails with EPIPE (32).
      5. Separate check: local (tcp:shutdown cid wr) still allows reading peer reply.
    """
    srv = socket.create_server(("127.0.0.1", 0))
    port = srv.getsockname()[1]
    peer_obs: dict[str, Any] = {}

    def peer() -> None:
        # Connection 1: pre-FIN drain + write-after-FIN
        c1, _ = srv.accept()
        try:
            c1.sendall(b"HELLO-PRE-FIN")
            c1.shutdown(socket.SHUT_WR)
            got = bytearray()
            while True:
                chunk = c1.recv(64)
                if not chunk:
                    break
                got.extend(chunk)
            peer_obs["after_fin_received"] = bytes(got).decode("utf-8")
        finally:
            c1.close()

        # Connection 2: local shutdown(wr) + peer still writes reply
        c2, _ = srv.accept()
        try:
            eof_chunk = c2.recv(64)
            peer_obs["c2_saw_eof"] = (eof_chunk == b"")
            c2.sendall(b"REPLY-AFTER-LOCAL-SHUT-WR")
        finally:
            c2.close()

    t = threading.Thread(target=peer, daemon=True)
    t.start()
    try:
        code = f"""
!(import! &self (library io))
!(import! &self (library binary))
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
!(let* (
   ((tcp:connected $c1) (await (tcp:connect "tcp://127.0.0.1:{port}" 5000 65536 bytes ((transport posix-direct) (error-detail structured))) 5000))
   ; Wait for peer's 13 bytes + FIN (POLLIN|POLLRDHUP = 8193)
   ($w1 (await (tcp:watch (($c1 {POLLIN | POLLRDHUP}))) 3000))
   ; Partial drain 5 bytes then 8 bytes, then clean read EOF
   ((tcp:received $c1 $b1) (await (tcp:receive $c1 5 nowait) 1000))
   ((tcp:received $c1 $b2) (await (tcp:receive $c1 64 nowait) 1000))
   ($eof1 (await (tcp:receive $c1 64 nowait) 1000))
   ; Post-drain watch still observes POLLIN|POLLRDHUP, and POLLOUT is still ready!
   ($w-post (await (tcp:watch (($c1 {POLLIN | POLLRDHUP}))) 1000))
   ($w-out  (await (tcp:watch (($c1 {POLLOUT}))) 1000))
   ; Write AFTER peer FIN via kernel MSG_DONTWAIT
   ($s-after (await (tcp:send $c1 (binary:raw-bytes "PONG-AFTER-FIN") nowait) 1000))
   ; Shut down local write half -> peer gets EOF; further nowait send gets EPIPE (32)
   ($sh-wr (await (tcp:shutdown $c1 wr) 1000))
   ($s-epipe (await (tcp:send $c1 (binary:raw-bytes "LATE") nowait) 1000))
   ($cl1 (await (tcp:close $c1) 1000))
   ; Connection 2: local shutdown(wr), then read peer reply
   ((tcp:connected $c2) (await (tcp:connect "tcp://127.0.0.1:{port}" 5000 65536 bytes ((transport posix-direct) (error-detail structured))) 5000))
   ($sh2 (await (tcp:shutdown $c2 wr) 1000))
   ($w2 (await (tcp:watch (($c2 {POLLIN}))) 3000))
   ((tcp:received $c2 $b3) (await (tcp:receive $c2 64 nowait) 1000))
   ($cl2 (await (tcp:close $c2) 1000))
)
 (println! (json:stringify (JsonObject (
   (JsonPair "c1" (JsonNumber (str:number->string $c1)))
   (JsonPair "w1" (JsonString (repr $w1)))
   (JsonPair "part1" (JsonString (binary:from-raw-bytes $b1)))
   (JsonPair "part2" (JsonString (binary:from-raw-bytes $b2)))
   (JsonPair "eof1" (JsonString (repr $eof1)))
   (JsonPair "w_post" (JsonString (repr $w-post)))
   (JsonPair "w_out" (JsonString (repr $w-out)))
   (JsonPair "s_after" (JsonString (repr $s-after)))
   (JsonPair "sh_wr" (JsonString (repr $sh-wr)))
   (JsonPair "s_epipe" (JsonString (repr $s-epipe)))
   (JsonPair "cl1" (JsonString (repr $cl1)))
   (JsonPair "sh2" (JsonString (repr $sh2)))
   (JsonPair "w2" (JsonString (repr $w2)))
   (JsonPair "reply2" (JsonString (binary:from-raw-bytes $b3)))
   (JsonPair "cl2" (JsonString (repr $cl2))))))))
"""
        rc, out, err, _ = run_cetta(binary, code)
        assert rc == 0, f"prefin test rc={rc} err={err}"
        r = parse_json_last(out)
        c1 = r["c1"]
        assert r["part1"] == "HELLO", r
        assert r["part2"] == "-PRE-FIN", r
        assert r["eof1"] == f"(tcp:eof {c1})", r
        assert r["w_post"] == f"(tcp:watched (({c1} {POLLIN | POLLRDHUP})))", r
        assert r["w_out"] == f"(tcp:watched (({c1} {POLLOUT})))", r
        assert r["s_after"] == f"(tcp:sent-some {c1} 14)", r
        assert r["sh_wr"] == f"(tcp:shut-down {c1})", r
        assert "(tcp:os-error 32 " in r["s_epipe"], r
        assert r["cl1"] == f'(tcp:closed {c1} "")', r
        assert r["reply2"] == "REPLY-AFTER-LOCAL-SHUT-WR", r
    finally:
        t.join(timeout=5.0)
        srv.close()

    assert peer_obs.get("after_fin_received") == "PONG-AFTER-FIN", peer_obs
    assert peer_obs.get("c2_saw_eof") is True, peer_obs
    return 10


def check_kernel_backpressure_and_rst(binary: Path) -> int:
    """Kernel-exact MSG_DONTWAIT partial-write counts under SO_RCVBUF=4096
    backpressure + immediate ECONNRESET/EPIPE on peer RST (no phantom queue).
    """
    srv = socket.create_server(("127.0.0.1", 0))
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
    port = srv.getsockname()[1]
    peer_obs: dict[str, Any] = {}

    def peer() -> None:
        # Conn 1: tiny receive buffer, stall reading until CeTTa hits would-block
        # and verifies POLLOUT stays idle during its 60ms watch.
        c1, _ = srv.accept()
        c1.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
        try:
            time.sleep(0.25)
            received = bytearray()
            while True:
                chunk = c1.recv(65536)
                if not chunk:
                    break
                received.extend(chunk)
            peer_obs["received_len"] = len(received)
            peer_obs["ends_with_marker"] = received.endswith(b"ENDMARK!")
        finally:
            c1.close()

        # Conn 2: immediate RST via SO_LINGER(1, 0)
        c2, _ = srv.accept()
        c2.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        c2.close()

    t = threading.Thread(target=peer, daemon=True)
    t.start()
    try:
        # 64 KiB chunk sent repeatedly via nowait until would-block -> exact kernel sum!
        code = f"""
!(import! &self (library io))
!(import! &self (library binary))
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
(= (double-n $s $k)
   (if (<= $k 0) $s (double-n (str:concat $s $s) (- $k 1))))
(= (fill-kernel $cid $chunk $acc $iters)
   (if (<= $iters 0) (Filled $acc False)
     (case (await (tcp:send $cid $chunk nowait) 1000)
       (((tcp:sent-some $cid $n) (fill-kernel $cid $chunk (+ $acc $n) (- $iters 1)))
        ((tcp:would-block $cid) (Filled $acc True))
        ($other (FillErr $acc $other))))))
!(let* (
   ($chunk (binary:raw-bytes (double-n "A" 16)))
   ((tcp:connected $c1) (await (tcp:connect "tcp://127.0.0.1:{port}" 5000 65536 bytes ((transport posix-direct) (error-detail structured))) 5000))
   ((Filled $written $hit-wb) (fill-kernel $c1 $chunk 0 512))
   ; While saturated, POLLOUT must NOT fire immediately (60ms timeout -> Idle)
   ($w-full (await (tcp:watch (($c1 {POLLOUT}))) 60))
   ; Wait for peer to start draining -> POLLOUT fires!
   ($w-drain (await (tcp:watch (($c1 {POLLOUT}))) 5000))
   ; Send 8-byte sentinel after drain
   ($s-end (await (tcp:send $c1 (binary:raw-bytes "ENDMARK!") nowait) 1000))
   ($cl1 (await (tcp:close $c1) 1000))
   ; Conn 2: peer sends RST -> watch observes POLLERR|POLLHUP, nowait send fails (never sent-some!)
   ((tcp:connected $c2) (await (tcp:connect "tcp://127.0.0.1:{port}" 5000 65536 bytes ((transport posix-direct) (error-detail structured))) 5000))
   ($w-rst (await (tcp:watch (($c2 {POLLIN | POLLRDHUP}))) 3000))
   ($s-rst (await (tcp:send $c2 (binary:raw-bytes "MUST-FAIL") nowait) 1000))
   ($cl2 (await (tcp:close $c2) 1000))
)
 (println! (json:stringify (JsonObject (
   (JsonPair "written" (JsonNumber (str:number->string $written)))
   (JsonPair "hit_wb" (JsonString (repr $hit-wb)))
   (JsonPair "w_full" (JsonString (repr $w-full)))
   (JsonPair "w_drain" (JsonString (repr $w-drain)))
   (JsonPair "s_end" (JsonString (repr $s-end)))
   (JsonPair "c1" (JsonNumber (str:number->string $c1)))
   (JsonPair "c2" (JsonNumber (str:number->string $c2)))
   (JsonPair "w_rst" (JsonString (repr $w-rst)))
   (JsonPair "s_rst" (JsonString (repr $s-rst))))))))
"""
        rc, out, err, _ = run_cetta(binary, code)
        assert rc == 0, f"backpressure/rst rc={rc} err={err}"
        r = parse_json_last(out)
        c1, c2 = r["c1"], r["c2"]
        assert r["hit_wb"].lower() == "true", f"Expected kernel EAGAIN backpressure: {r}"
        assert r["written"] > 0, r
        assert r["w_full"] == "Idle", f"POLLOUT fired while saturated: {r}"
        assert r["w_drain"] == f"(tcp:watched (({c1} {POLLOUT})))", r
        assert r["s_end"] == f"(tcp:sent-some {c1} 8)", r
        # RST check: revents contains POLLERR(8) and/or POLLHUP(16)
        assert f"(tcp:watched (({c2} " in r["w_rst"], r
        rev = int(r["w_rst"].split()[-1].rstrip(")"))
        assert (rev & (POLLERR | POLLHUP)) != 0, (rev, r)
        assert "(tcp:failed " in r["s_rst"] and "(tcp:os-error " in r["s_rst"], r
    finally:
        t.join(timeout=5.0)
        srv.close()

    # Exact kernel byte accounting: peer received == sum(sent-some) + 8 ("ENDMARK!")!
    assert peer_obs.get("received_len") == r["written"] + 8, (peer_obs, r["written"])
    assert peer_obs.get("ends_with_marker") is True, peer_obs
    return 8


def check_listener_detach_and_rpc_reconnect(binary: Path) -> int:
    """Raw TCP listener (tcp:listen/accept/stop), SO_REUSEADDR immediate rebind,
    detachment safety (POLLNVAL / tcp:listen-closed / EBADF), empty watch timeout,
    FD leak check (20 cycles), and Autotests/mock/rpc.py-style bidirectional +
    client-reconnect replay.
    """
    # Part A: CeTTa raw TCP server accepting 2 sequential Python RPC clients
    # (exact 4-byte BE JSON framing + POLLRDHUP disconnect detection + immediate port rebind!)
    with tempfile.TemporaryDirectory(prefix="rpc_srv_") as td:
        port_file = Path(td) / "port.txt"
        code = f"""
!(import! &self (library io))
!(import! &self (library fs))
!(import! &self (library binary))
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
(= (serve-one $lid)
   (let* (
      ; Watch listener for POLLIN, then non-blocking accept
      ($wl (await (tcp:watch (($lid {POLLIN}))) 5000))
      ((tcp:accepted $cid $phost $pport) (await (tcp:accept $lid nowait) 1000))
      ; Wait for framed request via POLLIN|POLLRDHUP
      ($wr (await (tcp:watch (($cid {POLLIN | POLLRDHUP}))) 5000))
      ((tcp:received $cid $raw) (await (tcp:receive $cid 4096 nowait) 1000))
      ; Wait for POLLOUT and echo the exact framed message back
      ($wo (await (tcp:watch (($cid {POLLOUT}))) 1000))
      ((tcp:sent-some $cid $n) (await (tcp:send $cid $raw nowait) 1000))
      ; Detect peer disconnect via POLLRDHUP (just like rpc.py:297-304!)
      ($wd (await (tcp:watch (($cid {POLLIN | POLLRDHUP}))) 5000))
      ($cl (await (tcp:close $cid) 1000))
   )
    (Served $phost $pport $n $wd)))
!(let* (
   ; Test empty watch list waits and times out cleanly
   ($w-empty (await (tcp:watch ()) 25))
   ; Bind listener on ephemeral port with structured errors + ipv4
   ((tcp:listening $lid $port) (await (tcp:listen "127.0.0.1" 0 16 ((error-detail structured) (family ipv4))) 1000))
   ; Non-blocking accept while no client -> would-block
   ($acc-wb (await (tcp:accept $lid nowait) 1000))
   ; Verify EADDRINUSE on same port when reuse-addr=false
   ($dup-fail (await (tcp:listen "127.0.0.1" $port 16 ((error-detail structured) (family ipv4) (reuse-addr false))) 1000))
   ($_ (fs:write "{port_file}" (str:number->string $port)))
   ; Serve Client 1, detect disconnect via POLLRDHUP, then accept & serve Client 2!
   ($s1 (serve-one $lid))
   ($s2 (serve-one $lid))
   ; Detachment safety: submit pending accept + watch on listener, then tcp:stop!
   ((io:pending $p-acc) (io:submit (tcp:accept $lid)))
   ((io:pending $p-wat) (io:submit (tcp:watch (($lid {POLLIN})))))
   ($stopped (await (tcp:stop $lid) 1000))
   ((io:event $p-acc $ev-acc) (io:wait $p-acc 1000))
   ((io:event $p-wat $ev-wat) (io:wait $p-wat 1000))
   ; Immediate re-bind on the exact SAME port (SO_REUSEADDR) -> must succeed!
   ((tcp:listening $lid2 $port2) (await (tcp:listen "127.0.0.1" $port 16 ((error-detail structured) (family ipv4))) 1000))
   ($stopped2 (await (tcp:stop $lid2) 1000))
)
 (println! (json:stringify (JsonObject (
   (JsonPair "w_empty" (JsonString (repr $w-empty)))
   (JsonPair "acc_wb" (JsonString (repr $acc-wb)))
   (JsonPair "dup_fail" (JsonString (repr $dup-fail)))
   (JsonPair "s1" (JsonString (repr $s1)))
   (JsonPair "s2" (JsonString (repr $s2)))
   (JsonPair "ev_acc" (JsonString (repr $ev-acc)))
   (JsonPair "ev_wat" (JsonString (repr $ev-wat)))
   (JsonPair "rebound_same_port" (JsonString (repr (== $port $port2))))
   (JsonPair "stopped" (JsonString (repr $stopped)))
   (JsonPair "stopped2" (JsonString (repr $stopped2))))))))
"""
        prog = Path(td) / "server.metta"
        prog.write_text(code, encoding="utf-8")
        slog = Path(td) / "strace.log"
        proc = subprocess.Popen(
            ["strace", "-f", "-e", "trace=execve", "-o", str(slog),
             str(binary), "--lang", "petta", str(prog)],
            cwd=td,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            deadline = time.monotonic() + 5.0
            while not port_file.exists() or not port_file.read_text().strip():
                assert time.monotonic() < deadline, "Server did not publish bound port"
                time.sleep(0.02)
            port = int(port_file.read_text().strip())

            # Run 2 sequential RPC clients (simulating test_request_client_reconnect!)
            for idx, word in enumerate(("abcd", "cdef")):
                payload = json.dumps({
                    "type": "request",
                    "id": idx,
                    "method": "reverse",
                    "param": json.dumps({"arg": word}),
                }).encode("utf-8")
                frame = len(payload).to_bytes(4, "big") + payload
                cli = socket.create_connection(("127.0.0.1", port), timeout=5)
                try:
                    cli.sendall(frame)
                    echo = b""
                    while len(echo) < len(frame):
                        chunk = cli.recv(len(frame) - len(echo))
                        assert chunk, "Unexpected EOF from CeTTa server"
                        echo += chunk
                    assert echo == frame, (echo, frame)
                finally:
                    cli.close()

            stdout, stderr = proc.communicate(timeout=10.0)
            assert proc.returncode == 0, f"server rc={proc.returncode} err={stderr}"
            r = parse_json_last(stdout)
            assert r["w_empty"] == "Idle", r
            assert "(tcp:would-block " in r["acc_wb"], r
            assert "(tcp:listen-failed " in r["dup_fail"] and "(tcp:os-error 98 " in r["dup_fail"], r
            assert str(POLLIN | POLLRDHUP) in r["s1"], r
            assert str(POLLIN | POLLRDHUP) in r["s2"], r
            assert "(tcp:listen-closed " in r["ev_acc"], r
            assert f" {POLLNVAL})))" in r["ev_wat"], r
            assert r["rebound_same_port"].lower() == "true", r
            st_txt = slog.read_text(encoding="utf-8", errors="replace")
            execs = [ln for ln in st_txt.splitlines() if "execve(" in ln and "= 0" in ln]
            py_refs = [ln for ln in st_txt.splitlines() if "python" in ln.lower()]
            assert len(execs) == 1 and len(py_refs) == 0, (execs, py_refs)
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()

    # Part B: Local close detaches pending watch (POLLNVAL=32) + pending receive (EBADF=9)
    #         AND 20 connect/accept/close cycles leave /proc/self/fd delta == 0!
    code_cycles = f"""
!(import! &self (library io))
!(import! &self (library fs))
!(import! &self (library str))
!(import! &self (library json))
(= (await $req $ms)
   (case (io:submit $req)
     (((io:pending $id)
       (case (io:wait $id $ms) (((io:event $id $ev) $ev) ($o $o))))
      ($e $e))))
(= (cycle $lid $port $n)
   (if (<= $n 0) True
     (let* (
        ((io:pending $pc) (io:submit (tcp:connect (str:concat "tcp://127.0.0.1:" (str:number->string $port)) 5000 4096 bytes ((transport posix-direct) (error-detail structured)))))
        ((io:pending $pa) (io:submit (tcp:accept $lid)))
        ((io:event $pc (tcp:connected $c)) (io:wait $pc 5000))
        ((io:event $pa (tcp:accepted $s $_ $_)) (io:wait $pa 5000))
        ($_ (await (tcp:close $c) 1000))
        ($_ (await (tcp:close $s) 1000))
     )
      (cycle $lid $port (- $n 1)))))
(= (list-len $xs) (if (== $xs ()) 0 (+ 1 (list-len (cdr-atom $xs)))))
(= (fd-count)
   (list-len (fs:entries "/proc/self/fd")))
; A close that is reported can still be under way: wait for it, but not for ever.
(= (fd-count-after $before $tries)
   (let $now (fd-count)
      (if (or (<= $now $before) (== $tries 0)) $now
          (let $_ (io:sleep 20) (fd-count-after $before (- $tries 1))))))
!(let* (
   ($fd0 (fd-count))
   ((tcp:listening $lid $port) (await (tcp:listen "127.0.0.1" 0 32 ((error-detail structured) (family ipv4))) 1000))
   ; One pair to test tcp:close detachment of pending receive (EBADF=9) + watch (POLLNVAL=32)
   ((io:pending $pc0) (io:submit (tcp:connect (str:concat "tcp://127.0.0.1:" (str:number->string $port)) 5000 4096 bytes ((transport posix-direct) (error-detail structured)))))
   ((io:pending $pa0) (io:submit (tcp:accept $lid)))
   ((io:event $pc0 (tcp:connected $c0)) (io:wait $pc0 5000))
   ((io:event $pa0 (tcp:accepted $s0 $_ $_)) (io:wait $pa0 5000))
   ((io:pending $pr0) (io:submit (tcp:receive $c0 64)))
   ((io:pending $pw0) (io:submit (tcp:watch (($c0 {POLLIN})))))
   ($_ (await (tcp:close $c0) 1000))
   ((io:event $pr0 $ev-r) (io:wait $pr0 1000))
   ((io:event $pw0 $ev-w) (io:wait $pw0 1000))
   ($_ (await (tcp:close $s0) 1000))
   ; 20 cycles
   ($_ (cycle $lid $port 20))
   ($_ (await (tcp:stop $lid) 1000))
   ($fd1 (fd-count-after $fd0 100))
)
 (println! (json:stringify (JsonObject (
   (JsonPair "ev_r" (JsonString (repr $ev-r)))
   (JsonPair "ev_w" (JsonString (repr $ev-w)))
   (JsonPair "fd_delta" (JsonNumber (str:number->string (- $fd1 $fd0)))))))))
"""
    rc, out, err, _ = run_cetta(binary, code_cycles)
    assert rc == 0, f"cycles rc={rc} err={err}"
    r2 = parse_json_last(out)
    assert "(tcp:os-error 9 " in r2["ev_r"], r2
    assert f" {POLLNVAL})))" in r2["ev_w"], r2
    assert r2["fd_delta"] == 0, f"FD leak detected: {r2}"
    return 10


def check_dialects_and_ipv6(binary: Path) -> int:
    """Verify tcp:listen/accept/watch/stop + IPv6 ::1 + HE/PeTTa/Prime."""
    # IPv6 ::1 loopback listen + posix-direct connect
    code_v6 = f"""
!(import! &self (library io))
!(import! &self (library binary))
!(import! &self (library str))
!(import! &self (library json))
(= (await $req $ms)
   (case (io:submit $req)
     (((io:pending $id)
       (case (io:wait $id $ms) (((io:event $id $ev) $ev) ($o $o))))
      ($e $e))))
!(let* (
   ((tcp:listening $lid $port) (await (tcp:listen "::1" 0 8 ((error-detail structured) (family ipv6))) 1000))
   ((io:pending $pc) (io:submit (tcp:connect (str:concat (str:concat "tcp://[::1]:" (str:number->string $port)) "") 5000 4096 bytes ((transport posix-direct) (error-detail structured)))))
   ((io:pending $pa) (io:submit (tcp:accept $lid)))
   ((io:event $pc (tcp:connected $c)) (io:wait $pc 5000))
   ((io:event $pa (tcp:accepted $s $host $_)) (io:wait $pa 5000))
   ((tcp:sent-some $c 4) (await (tcp:send $c (binary:raw-bytes "IPV6") nowait) 1000))
   ($_ (await (tcp:watch (($s {POLLIN}))) 2000))
   ((tcp:received $s $raw) (await (tcp:receive $s 16 nowait) 1000))
   ($_ (await (tcp:close $c) 1000))
   ($_ (await (tcp:close $s) 1000))
   ($_ (await (tcp:stop $lid) 1000))
)
 (println! (json:stringify (JsonObject (
   (JsonPair "host" (JsonString $host))
   (JsonPair "got" (JsonString (binary:from-raw-bytes $raw))))))))
"""
    rc, out, err, _ = run_cetta(binary, code_v6)
    assert rc == 0, f"ipv6 rc={rc} err={err}"
    rv6 = parse_json_last(out)
    assert rv6["host"] == "::1" and rv6["got"] == "IPV6", rv6

    # Multi-dialect sanity (HE, PeTTa, Prime)
    for dialect in languages(binary):
        dcode = """
!(import! &self (library io))
!(let (io:pending $id) (io:submit (tcp:listen "127.0.0.1" 0 8 ((error-detail structured) (family ipv4))))
   (let (io:event $id (tcp:listening $lid $port)) (io:wait $id 1000)
     (let (io:pending $sid) (io:submit (tcp:stop $lid))
       (io:wait $sid 1000))))
"""
        rc_d, out_d, err_d, _ = run_cetta(binary, dcode, lang=dialect)
        assert rc_d == 0 and "(tcp:stopped " in out_d, (dialect, rc_d, out_d, err_d)

    return 4


def check_multi_watch_cancel_and_capabilities(binary: Path) -> int:
    """Verify io:capabilities advertises tcp-direct, multi-handle tcp:watch
    returns ONLY ready handles (matching select.poll.poll()), zero-length
    nowait send, blocking tcp:send on direct sockets, and io:cancel hygiene.
    """
    code = f"""
!(import! &self (library io))
!(import! &self (library binary))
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
!(let* (
   ($caps (io:capabilities))
   ((tcp:listening $lid $port) (await (tcp:listen "127.0.0.1" 0 8 ((error-detail structured) (family ipv4))) 1000))
   ; Cancel a pending accept + pending watch on idle listener -> listener remains usable
   ((io:pending $ca) (io:submit (tcp:accept $lid)))
   ((io:pending $cw) (io:submit (tcp:watch (($lid {POLLIN})))))
   ($c1-res (io:cancel $ca))
   ($c2-res (io:cancel $cw))
   ; Connect one direct client + accept on the same listener
   ((io:pending $pc) (io:submit (tcp:connect (str:concat "tcp://127.0.0.1:" (str:number->string $port)) 5000 4096 bytes ((transport posix-direct) (error-detail structured)))))
   ((io:pending $pa) (io:submit (tcp:accept $lid)))
   ((io:event $pc (tcp:connected $cli)) (io:wait $pc 5000))
   ((io:event $pa (tcp:accepted $srv $_ $_)) (io:wait $pa 5000))
   ; Multi-handle watch: $lid(POLLIN idle), $srv(POLLIN idle), $cli(POLLOUT ready) -> ONLY $cli returned!
   ($mw1 (await (tcp:watch (($lid {POLLIN}) ($srv {POLLIN}) ($cli {POLLOUT}))) 1000))
   ; Zero-length nowait send -> (tcp:sent-some $cli 0)
   ($s0 (await (tcp:send $cli (binary:raw-bytes "") nowait) 1000))
   ; Blocking (non-nowait) send on direct socket -> (tcp:sent $cli), then $srv sees POLLIN
   ($sb (await (tcp:send $cli (binary:raw-bytes "BLOCK-OK")) 1000))
   ($mw2 (await (tcp:watch (($lid {POLLIN}) ($srv {POLLIN}))) 1000))
   ((tcp:received $srv $got) (await (tcp:receive $srv 32 nowait) 1000))
   ; Close $cli, then multi-watch ($lid idle, $cli closed) -> ONLY ($cli 32) POLLNVAL!
   ($_ (await (tcp:close $cli) 1000))
   ($mw-nval (await (tcp:watch (($lid {POLLIN}) ($cli {POLLIN}))) 1000))
   ($_ (await (tcp:close $srv) 1000))
   ($_ (await (tcp:stop $lid) 1000))
)
 (println! (json:stringify (JsonObject (
   (JsonPair "caps" (JsonString (repr $caps)))
   (JsonPair "cli" (JsonNumber (str:number->string $cli)))
   (JsonPair "srv" (JsonNumber (str:number->string $srv)))
   (JsonPair "mw1" (JsonString (repr $mw1)))
   (JsonPair "s0" (JsonString (repr $s0)))
   (JsonPair "sb" (JsonString (repr $sb)))
   (JsonPair "mw2" (JsonString (repr $mw2)))
   (JsonPair "got" (JsonString (binary:from-raw-bytes $got)))
   (JsonPair "mw_nval" (JsonString (repr $mw-nval))))))))
"""
    rc, out, err, _ = run_cetta(binary, code)
    assert rc == 0, f"multi-watch/caps rc={rc} err={err}"
    r = parse_json_last(out)
    cli, srv = r["cli"], r["srv"]
    assert "tcp-direct" in r["caps"], r
    assert r["mw1"] == f"(tcp:watched (({cli} {POLLOUT})))", r
    assert r["s0"] == f"(tcp:sent-some {cli} 0)", r
    assert r["sb"] == f"(tcp:sent {cli})", r
    assert r["mw2"] == f"(tcp:watched (({srv} {POLLIN})))", r
    assert r["got"] == "BLOCK-OK", r
    assert r["mw_nval"] == f"(tcp:watched (({cli} {POLLNVAL})))", r
    return 7


def main() -> int:
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <cetta-binary>", file=sys.stderr)
        return 2
    binary = Path(sys.argv[1]).resolve()
    total = 0
    total += check_prefin_drain_and_write_after_fin(binary)
    total += check_kernel_backpressure_and_rst(binary)
    total += check_listener_detach_and_rpc_reconnect(binary)
    total += check_dialects_and_ipv6(binary)
    total += check_multi_watch_cancel_and_capabilities(binary)
    print(f"io_tcp_direct: {total} checks, 0 failures")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
