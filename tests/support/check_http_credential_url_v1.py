#!/usr/bin/env python3
"""Verification of host-authorized scoped credential URLs (http:credential-url)
over local loopback fixtures across PeTTa, HE, and Prime."""

from __future__ import annotations

import argparse
import http.server
import json
import os
import socket
import socketserver
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

from engine_features import io_providers, languages

FIXTURE_ID = "999001"
FIXTURE_TAIL = "AAFixtureSecretTail9876543210"
FIXTURE_TOKEN = f"{FIXTURE_ID}:{FIXTURE_TAIL}"
FIXTURE_DOTENV_TOKEN = "999002:BBFixtureDotenvSecret1234567890"
FIXTURE_EXTRA_HEADER_SECRET = "fixture-extra-header-secret-777"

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
(= (check-head $id)
   (let $_r (io:wait-ready $id 5000)
     (let $_st (io:try-status $id)
       (let $_h (io:http-head $id)
         (let $_c (io:cancel $id)
           (HEAD $_h $_c))))))
(= (check-read $id)
   (let $_r (io:wait-ready $id 5000)
     (let $_rd (io:http-read $id 0 64)
       (let $_c (io:cancel $id)
         (READ $_rd $_c)))))
"""

HELPERS_PRIME = """
(= (wait-ev $id)
   (case (io:wait $id 5000)
     (((io:event $rid $ev) $ev)
      ($o2 $o2))){$rid $ev $o2})
(= (run-req $req)
   (case (io:submit $req)
     (((io:pending $id) (wait-ev $id))
      ($o1 $o1))){$id $o1})
(= (check-head $id)
   (let $_r (io:wait-ready $id 5000)
     (let $_st (io:try-status $id)
       (let $_h (io:http-head $id)
         (let $_c (io:cancel $id)
           (HEAD $_h $_c)){$_c}){$_h}){$_st}){$_r})
(= (check-read $id)
   (let $_r (io:wait-ready $id 5000)
     (let $_rd (io:http-read $id 0 64)
       (let $_c (io:cancel $id)
         (READ $_rd $_c)){$_c}){$_rd}){$_r})
"""

HELPERS = {
    "petta": HELPERS_STD,
    "he": HELPERS_STD,
    "prime": HELPERS_PRIME,
}


def mstr(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)


class _LoopbackHandler(http.server.BaseHTTPRequestHandler):
    seen: list[dict[str, object]] = []

    def log_message(self, format: str, *args: object) -> None:
        return

    def _handle(self) -> None:
        length = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(length) if length > 0 else b""
        self.__class__.seen.append(
            {
                "method": self.command,
                "path": self.path,
                "body": body.decode("utf-8", "replace"),
                "extra": self.headers.get("X-Extra-Auth", ""),
            }
        )
        if self.path == "/telegram/getMe":
            payload = b'{"ok":true,"via":"proxy"}'
            self.send_response(200)
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
            return
        if self.path.endswith("/getMe"):
            payload = json.dumps(
                {"ok": True, "result": {"id": int(FIXTURE_ID), "username": "fixture_bot"}}
            ).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
            return
        if "/getUpdates" in self.path or self.path.endswith("/sendMessage") or self.path.endswith("/doc.txt"):
            payload = b'{"ok":true,"result":"ok"}'
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
            return
        if self.path.endswith("/binary"):
            payload = b"BIN\x00OK"
            self.send_response(200)
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
            return
        if self.path.endswith("/reflect-full"):
            payload = f"leaked:{FIXTURE_TOKEN}:end".encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
            return
        if self.path.endswith("/reflect-tail"):
            payload = f"tail:{FIXTURE_TAIL}:end".encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
            return
        if self.path.endswith("/reflect-header"):
            payload = b"ok-body"
            self.send_response(200)
            self.send_header("X-Echo-Secret", FIXTURE_TOKEN)
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
            return
        if self.path.endswith("/reflect-chunked"):
            # Split the reflected secret across two flushes so incremental io:http-read
            # must withhold the boundary window until inspection completes.
            self.send_response(200)
            self.send_header("Content-Type", "text/plain")
            self.end_headers()
            mid = len(FIXTURE_TOKEN) // 2
            self.wfile.write(("prefix-" + FIXTURE_TOKEN[:mid]).encode("utf-8"))
            self.wfile.flush()
            self.wfile.write((FIXTURE_TOKEN[mid:] + "-suffix").encode("utf-8"))
            self.wfile.flush()
            return
        self.send_response(404)
        self.send_header("Content-Length", "9")
        self.end_headers()
        self.wfile.write(b"not-found")

    def do_GET(self) -> None:
        self._handle()

    def do_POST(self) -> None:
        self._handle()


class _ReusableTCPServer(socketserver.ThreadingMixIn, socketserver.TCPServer):
    allow_reuse_address = True
    daemon_threads = True


def unused_loopback_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def run_case(binary: Path, dialect: str, body: str, env: dict[str, str], work: Path, tag: str) -> str:
    prog = work / f"cred_url_{dialect}_{tag}.metta"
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
    # Hard security invariant: no fixture secret may ever appear in stdout or stderr!
    for secret in (FIXTURE_TOKEN, FIXTURE_TAIL, FIXTURE_DOTENV_TOKEN, FIXTURE_EXTRA_HEADER_SECRET):
        assert secret not in stdout, f"{dialect}/{tag}: SECRET LEAKED IN STDOUT: {stdout!r}"
        assert secret not in stderr, f"{dialect}/{tag}: SECRET LEAKED IN STDERR: {stderr!r}"
    return stdout


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--dialect", action="append", choices=sorted(IMPORTS))
    args = parser.parse_args()
    dialects = args.dialect or languages(args.binary.resolve())
    if "http" not in io_providers(args.binary.resolve()):
        print("SKIP: http-credential-url needs the native HTTP provider")
        return 0

    httpd = _ReusableTCPServer(("127.0.0.1", 0), _LoopbackHandler)
    port = httpd.server_address[1]
    closed_port = unused_loopback_port()
    thread = threading.Thread(target=httpd.serve_forever, daemon=True)
    thread.start()

    checks = 0
    try:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            dotenv_file = work / "fixture.env"
            dotenv_file.write_text(f"BOT_TOKEN={FIXTURE_DOTENV_TOKEN}\n", encoding="utf-8")

            base_env = {k: v for k, v in os.environ.items() if not k.startswith("CETTA_IO_AUTH_")}
            padded_unicode_token = (
                " \t\r\n\u00a0\u1680\u2000\u2003\u2028\u2029\u202f\u205f\u3000\u0085"
                + FIXTURE_TOKEN
                + "\u3000\u200a\u00a0\t\r\n "
            )
            base_env.update(
                {
                    "BOT_TOKEN": FIXTURE_TOKEN,
                    "PADDED_BOT_TOKEN": padded_unicode_token,
                    "WS_ASCII_TOKEN": "   \t\r\n  ",
                    "WS_UNICODE_TOKEN": "\u00a0\u1680\u2003\u2028\u2029\u3000\u0085",
                    "INTERIOR_ASCII_TOKEN": "  999001:AAFixture SecretTail9876543210  ",
                    "INTERIOR_UNICODE_TOKEN": "\u00a0999001:AAFixture\u00a0SecretTail9876543210\u3000",
                    "PADDED_BAD_SLASH_TOKEN": "  123:bad/token  ",
                    "EXTRA_HEADER_SECRET": FIXTURE_EXTRA_HEADER_SECRET,
                    "BAD_SECRET": "123:bad/token",
                    "EMPTY_SECRET": "",
                    # 1. Exact path-segment prefix
                    "CETTA_IO_AUTH_BOT_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_BOT_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_BOT_ENV": "BOT_TOKEN",
                    # 1b. Python-trimmed path-segment aliases (padded, empty, whitespace, interior ws, bogus trim)
                    "CETTA_IO_AUTH_BOTTRIM_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_BOTTRIM_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_BOTTRIM_ENV": "PADDED_BOT_TOKEN",
                    "CETTA_IO_AUTH_BOTTRIM_URL_TRIM": "python",
                    "CETTA_IO_AUTH_BOTNOTRIM_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_BOTNOTRIM_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_BOTNOTRIM_ENV": "PADDED_BOT_TOKEN",
                    "CETTA_IO_AUTH_BOTNONE_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_BOTNONE_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_BOTNONE_ENV": "PADDED_BOT_TOKEN",
                    "CETTA_IO_AUTH_BOTNONE_URL_TRIM": "none",
                    "CETTA_IO_AUTH_TRIMEMPTY_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_TRIMEMPTY_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_TRIMEMPTY_ENV": "EMPTY_SECRET",
                    "CETTA_IO_AUTH_TRIMEMPTY_URL_TRIM": "python",
                    "CETTA_IO_AUTH_TRIMWSASCII_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_TRIMWSASCII_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_TRIMWSASCII_ENV": "WS_ASCII_TOKEN",
                    "CETTA_IO_AUTH_TRIMWSASCII_URL_TRIM": "python",
                    "CETTA_IO_AUTH_TRIMWSUNI_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_TRIMWSUNI_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_TRIMWSUNI_ENV": "WS_UNICODE_TOKEN",
                    "CETTA_IO_AUTH_TRIMWSUNI_URL_TRIM": "python",
                    "CETTA_IO_AUTH_TRIMINTASCII_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_TRIMINTASCII_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_TRIMINTASCII_ENV": "INTERIOR_ASCII_TOKEN",
                    "CETTA_IO_AUTH_TRIMINTASCII_URL_TRIM": "python",
                    "CETTA_IO_AUTH_TRIMINTUNI_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_TRIMINTUNI_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_TRIMINTUNI_ENV": "INTERIOR_UNICODE_TOKEN",
                    "CETTA_IO_AUTH_TRIMINTUNI_URL_TRIM": "python",
                    "CETTA_IO_AUTH_TRIMBADSLASH_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_TRIMBADSLASH_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_TRIMBADSLASH_ENV": "PADDED_BAD_SLASH_TOKEN",
                    "CETTA_IO_AUTH_TRIMBADSLASH_URL_TRIM": "python",
                    "CETTA_IO_AUTH_TRIMBOGUS_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_TRIMBOGUS_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_TRIMBOGUS_ENV": "BOT_TOKEN",
                    "CETTA_IO_AUTH_TRIMBOGUS_URL_TRIM": "bogus",
                    # 2. Trailing-slash origin prefix (allows /bot and /file/bot in 3-arg form)
                    "CETTA_IO_AUTH_BOTDIR_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_BOTDIR_URL_PREFIX": f"http://127.0.0.1:{port}/",
                    "CETTA_IO_AUTH_BOTDIR_ENV": "BOT_TOKEN",
                    # 3. Stricter suffix prefix
                    "CETTA_IO_AUTH_STRICT_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_STRICT_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_STRICT_ENV": "BOT_TOKEN",
                    "CETTA_IO_AUTH_STRICT_URL_SUFFIX_PREFIX": "/get",
                    # 4. Header-only alias (MUST be refused by http:credential-url)
                    "CETTA_IO_AUTH_HDRONLY_URL_PREFIX": f"http://127.0.0.1:{port}/",
                    "CETTA_IO_AUTH_HDRONLY_HEADER": "X-Extra-Auth",
                    "CETTA_IO_AUTH_HDRONLY_ENV": "EXTRA_HEADER_SECRET",
                    "CETTA_IO_AUTH_HDRONLY_PREFIX": "Bearer ",
                    # 5. Bad secret & empty secret & invalid prefix (no path slash)
                    "CETTA_IO_AUTH_BADSEC_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_BADSEC_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_BADSEC_ENV": "BAD_SECRET",
                    "CETTA_IO_AUTH_EMPTY_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_EMPTY_URL_PREFIX": f"http://127.0.0.1:{port}/bot",
                    "CETTA_IO_AUTH_EMPTY_ENV": "EMPTY_SECRET",
                    "CETTA_IO_AUTH_NOSLASH_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_NOSLASH_URL_PREFIX": f"http://127.0.0.1:{port}",
                    "CETTA_IO_AUTH_NOSLASH_ENV": "BOT_TOKEN",
                    # 6. Closed port for transport-error sanitization check
                    "CETTA_IO_AUTH_DEAD_URL_CREDENTIAL": "path-segment",
                    "CETTA_IO_AUTH_DEAD_URL_PREFIX": f"http://127.0.0.1:{closed_port}/bot",
                    "CETTA_IO_AUTH_DEAD_ENV": "BOT_TOKEN",
                }
            )

            for dialect in dialects:
                # 1. 2-arg GET /getMe (public bot id 999001 does not false-positive)
                _LoopbackHandler.seen.clear()
                out = run_case(
                    args.binary,
                    dialect,
                    '!(println! (run-req (http:request "GET" (http:credential-url "BOT" "/getMe") () "" 5000 65536 False)))\n',
                    base_env,
                    work,
                    "getme",
                )
                assert "200" in out and "fixture_bot" in out, out
                assert _LoopbackHandler.seen[-1]["path"] == f"/bot{FIXTURE_TOKEN}/getMe", _LoopbackHandler.seen[-1]
                checks += 1

                # 2. 2-arg GET with query containing encoded %2F + POST with form body + plain proxy branch
                _LoopbackHandler.seen.clear()
                out = run_case(
                    args.binary,
                    dialect,
                    f'!(println! (run-req (http:request "GET" (http:credential-url "BOT" "/getUpdates?timeout=1&text=a%2Fb") () "" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "POST" (http:credential-url "BOT" "/sendMessage") ((http:header "Content-Type" "application/x-www-form-urlencoded")) "chat_id=1&text=hi" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" "http://127.0.0.1:{port}/telegram/getMe" () "" 5000 65536 False)))\n',
                    base_env,
                    work,
                    "query_post_proxy",
                )
                assert out.count("200") == 3 and "proxy" in out, out
                assert _LoopbackHandler.seen[0]["path"] == f"/bot{FIXTURE_TOKEN}/getUpdates?timeout=1&text=a%2Fb"
                assert _LoopbackHandler.seen[1]["method"] == "POST"
                assert _LoopbackHandler.seen[1]["path"] == f"/bot{FIXTURE_TOKEN}/sendMessage"
                assert _LoopbackHandler.seen[1]["body"] == "chat_id=1&text=hi"
                assert _LoopbackHandler.seen[2]["path"] == "/telegram/getMe"
                checks += 3

                # 3. 3-arg exact prefix + 3-arg subpath descent (/file/bot) + combined header credential
                _LoopbackHandler.seen.clear()
                out = run_case(
                    args.binary,
                    dialect,
                    f'!(println! (run-req (http:request "GET" (http:credential-url "BOT" "http://127.0.0.1:{port}/bot" "/getMe") ((http:credential "HDRONLY")) "" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" (http:credential-url "BOTDIR" "http://127.0.0.1:{port}/file/bot" "/doc.txt") () "" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" (http:credential-url "STRICT" "/getMe") () "" 5000 65536 False)))\n',
                    base_env,
                    work,
                    "three_arg_and_header",
                )
                assert out.count("200") == 3, out
                assert _LoopbackHandler.seen[0]["path"] == f"/bot{FIXTURE_TOKEN}/getMe"
                assert _LoopbackHandler.seen[0]["extra"] == f"Bearer {FIXTURE_EXTRA_HEADER_SECRET}"
                assert _LoopbackHandler.seen[1]["path"] == f"/file/bot{FIXTURE_TOKEN}/doc.txt"
                assert _LoopbackHandler.seen[2]["path"] == f"/bot{FIXTURE_TOKEN}/getMe"
                checks += 3

                # 4. Dotenv override=True supplies host secret to http:credential-url
                _LoopbackHandler.seen.clear()
                dotenv_code = (
                    f'!(let $_l (system:dotenv-load {mstr(str(dotenv_file))} True True "utf-8" ())\n'
                    f'   (println! (run-req (http:request "GET" (http:credential-url "BOT" "/getMe") () "" 5000 65536 False))))\n'
                )
                if dialect == "prime":
                    dotenv_code = (
                        f'!(let $_l (system:dotenv-load {mstr(str(dotenv_file))} True True "utf-8" ())\n'
                        f'   (println! (run-req (http:request "GET" (http:credential-url "BOT" "/getMe") () "" 5000 65536 False)))){{$_l}}\n'
                    )
                out = run_case(args.binary, dialect, dotenv_code, base_env, work, "dotenv")
                assert "200" in out, out
                assert _LoopbackHandler.seen[-1]["path"] == f"/bot{FIXTURE_DOTENV_TOKEN}/getMe"
                checks += 1

                # 5. All admission refusals (MUST produce zero server hits and sanitized errors!)
                refusal_cases = [
                    ("follow_true", '(http:request "GET" (http:credential-url "BOT" "/getMe") () "" 5000 65536 True)'),
                    ("hdr_only_alias", '(http:request "GET" (http:credential-url "HDRONLY" "/getMe") () "" 5000 65536 False)'),
                    ("url_alias_in_hdr", f'(http:request "GET" "http://127.0.0.1:{port}/bot/x" ((http:credential "BOT")) "" 5000 65536 False)'),
                    ("oob_prefix_host", '(http:request "GET" (http:credential-url "BOT" "http://evil.invalid/bot" "/getMe") () "" 5000 65536 False)'),
                    ("oob_prefix_spoof", f'(http:request "GET" (http:credential-url "BOT" "http://127.0.0.1:{port}/bot2" "/getMe") () "" 5000 65536 False)'),
                    ("oob_prefix_trav", f'(http:request "GET" (http:credential-url "BOTDIR" "http://127.0.0.1:{port}/../bot" "/getMe") () "" 5000 65536 False)'),
                    ("suffix_no_slash", '(http:request "GET" (http:credential-url "BOT" "getMe") () "" 5000 65536 False)'),
                    ("suffix_at_host", '(http:request "GET" (http:credential-url "BOT" "@evil.invalid/x") () "" 5000 65536 False)'),
                    ("suffix_dbl_slash", '(http:request "GET" (http:credential-url "BOT" "//evil.invalid/x") () "" 5000 65536 False)'),
                    ("suffix_dotdot", '(http:request "GET" (http:credential-url "BOT" "/../leak") () "" 5000 65536 False)'),
                    ("suffix_dot", '(http:request "GET" (http:credential-url "BOT" "/./leak") () "" 5000 65536 False)'),
                    ("suffix_pct2e", '(http:request "GET" (http:credential-url "BOT" "/%2e%2e/leak") () "" 5000 65536 False)'),
                    ("suffix_pct2f", '(http:request "GET" (http:credential-url "BOT" "/a%2fb") () "" 5000 65536 False)'),
                    ("suffix_pct5c", '(http:request "GET" (http:credential-url "BOT" "/a%5cb") () "" 5000 65536 False)'),
                    ("suffix_frag", '(http:request "GET" (http:credential-url "BOT" "/getMe#frag") () "" 5000 65536 False)'),
                    ("suffix_space", '(http:request "GET" (http:credential-url "BOT" "/get Me") () "" 5000 65536 False)'),
                    ("strict_suffix", '(http:request "GET" (http:credential-url "STRICT" "/sendMessage") () "" 5000 65536 False)'),
                    ("bad_secret", '(http:request "GET" (http:credential-url "BADSEC" "/getMe") () "" 5000 65536 False)'),
                    ("empty_secret", '(http:request "GET" (http:credential-url "EMPTY" "/getMe") () "" 5000 65536 False)'),
                    ("noslash_scope", '(http:request "GET" (http:credential-url "NOSLASH" "/getMe") () "" 5000 65536 False)'),
                    ("unknown_alias", '(http:request "GET" (http:credential-url "NO_SUCH" "/getMe") () "" 5000 65536 False)'),
                ]
                for tag, req_expr in refusal_cases:
                    _LoopbackHandler.seen.clear()
                    # Run each refusal via io:try-submit (works uniformly in HE, PeTTa, Prime)
                    out = run_case(
                        args.binary,
                        dialect,
                        f"!(println! (io:try-submit {req_expr}))\n",
                        base_env,
                        work,
                        f"refuse_{tag}",
                    )
                    assert ("failed" in out or "outside its host scope" in out) and "pending" not in out, f"{dialect}/{tag}: {out!r}"
                    assert len(_LoopbackHandler.seen) == 0, f"{dialect}/{tag}: sent unexpected HTTP request!"
                    checks += 1

                # 6. Reflection guards: full body, post-colon tail, http:binary, http:save, io:http-head, incremental io:http-read
                save_ok = work / f"saved_ok_{dialect}.bin"
                save_bad = work / f"saved_bad_{dialect}.bin"
                for tag, req_expr, want_substr in [
                    ("reflect_full", '(http:request "GET" (http:credential-url "BOT" "/reflect-full") () "" 5000 65536 False)', "credential-in-response"),
                    ("reflect_tail", '(http:request "GET" (http:credential-url "BOT" "/reflect-tail") () "" 5000 65536 False)', "credential-in-response"),
                    ("reflect_bin", '(http:request "GET" (http:credential-url "BOT" "/reflect-full") () "" 5000 65536 False (http:binary))', "credential-in-response"),
                    ("clean_bin", '(http:request "GET" (http:credential-url "BOT" "/binary") () "" 5000 65536 False (http:binary))', "bytes-response"),
                    ("reflect_save", f'(http:request "GET" (http:credential-url "BOT" "/reflect-full") () "" 5000 65536 False (http:save {mstr(str(save_bad))}))', "credential-in-response"),
                    ("clean_save", f'(http:request "GET" (http:credential-url "BOT" "/getMe") () "" 5000 65536 False (http:save {mstr(str(save_ok))}))', "saved"),
                    ("dead_port", '(http:request "GET" (http:credential-url "DEAD" "/getMe") () "" 2000 65536 False)', "transport"),
                ]:
                    out = run_case(
                        args.binary,
                        dialect,
                        f"!(println! (run-req {req_expr}))\n",
                        base_env,
                        work,
                        tag,
                    )
                    assert want_substr in out, f"{dialect}/{tag}: expected {want_substr!r} in {out!r}"
                    checks += 1
                assert not save_bad.exists(), f"{dialect}: reflected save file must not be created!"
                assert save_ok.exists() and b"fixture_bot" in save_ok.read_bytes()
                checks += 2

                # 7. io:http-head reflection guard, io:http-read chunked reflection guard, io:status & io:cancel ownership
                if dialect == "prime":
                    head_prog = (
                        '!(case (io:submit (http:request "GET" (http:credential-url "BOT" "/reflect-header") () "" 5000 65536 False))\n'
                        '   (((io:pending $id) (println! (check-head $id))))){$id}\n'
                    )
                    read_prog = (
                        '!(case (io:submit (http:request "GET" (http:credential-url "BOT" "/reflect-chunked") () "" 5000 65536 False))\n'
                        '   (((io:pending $id2) (println! (check-read $id2))))){$id2}\n'
                    )
                else:
                    head_prog = (
                        '!(case (io:submit (http:request "GET" (http:credential-url "BOT" "/reflect-header") () "" 5000 65536 False))\n'
                        '   (((io:pending $id) (println! (check-head $id)))))\n'
                    )
                    read_prog = (
                        '!(case (io:submit (http:request "GET" (http:credential-url "BOT" "/reflect-chunked") () "" 5000 65536 False))\n'
                        '   (((io:pending $id2) (println! (check-read $id2)))))\n'
                    )
                out_h = run_case(args.binary, dialect, head_prog, base_env, work, "head_reflect")
                assert "credential-in-response" in out_h, out_h
                out_r = run_case(args.binary, dialect, read_prog, base_env, work, "read_reflect")
                assert "credential-in-response" in out_r, out_r
                checks += 2

                # Explicit io:http-head check after response headers arrive (using http:save so headers are collected & checked on wait too!)
                save_hdr = work / f"saved_hdr_{dialect}.bin"
                out = run_case(
                    args.binary,
                    dialect,
                    f'!(println! (run-req (http:request "GET" (http:credential-url "BOT" "/reflect-header") () "" 5000 65536 False (http:save {mstr(str(save_hdr))}))))\n',
                    base_env,
                    work,
                    "reflect_header_save",
                )
                assert "credential-in-response" in out and not save_hdr.exists(), out
                checks += 1

                # 8. Host-controlled Python trim (_URL_TRIM=python): parity with crypto:env-trimmed-nonempty?,
                #    2-arg & 3-arg padded Unicode token, reflection guarding of retained segment, and refusals.
                _LoopbackHandler.seen.clear()
                out = run_case(
                    args.binary,
                    dialect,
                    '!(println! (TRIM-NONEMPTY (crypto:env-trimmed-nonempty? "PADDED_BOT_TOKEN") (crypto:env-trimmed-nonempty? "WS_UNICODE_TOKEN") (crypto:env-trimmed-nonempty? "EMPTY_SECRET")))\n'
                    '!(println! (run-req (http:request "GET" (http:credential-url "BOTTRIM" "/getMe") () "" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" (http:credential-url "BOTTRIM" "http://127.0.0.1:{port}/bot" "/getMe") () "" 5000 65536 False)))\n',
                    base_env,
                    work,
                    "trim_python_ok",
                )
                assert "(TRIM-NONEMPTY True False False)" in out or "(TRIM-NONEMPTY true false false)" in out, out
                assert out.count("fixture_bot") == 2, out
                assert _LoopbackHandler.seen[0]["path"] == f"/bot{FIXTURE_TOKEN}/getMe"
                assert _LoopbackHandler.seen[1]["path"] == f"/bot{FIXTURE_TOKEN}/getMe"
                checks += 3

                # Reflection guards on the retained trimmed segment (full, post-colon tail, http:save)
                save_trim_bad = work / f"saved_trim_bad_{dialect}.bin"
                for tag, req_expr in [
                    ("trim_reflect_full", '(http:request "GET" (http:credential-url "BOTTRIM" "/reflect-full") () "" 5000 65536 False)'),
                    ("trim_reflect_tail", '(http:request "GET" (http:credential-url "BOTTRIM" "/reflect-tail") () "" 5000 65536 False)'),
                    ("trim_reflect_save", f'(http:request "GET" (http:credential-url "BOTTRIM" "/reflect-full") () "" 5000 65536 False (http:save {mstr(str(save_trim_bad))}))'),
                ]:
                    out = run_case(args.binary, dialect, f"!(println! (run-req {req_expr}))\n", base_env, work, tag)
                    assert "credential-in-response" in out, f"{dialect}/{tag}: {out!r}"
                    checks += 1
                assert not save_trim_bad.exists(), f"{dialect}: reflected trimmed save file must not be created!"
                checks += 1

                # Trim refusals: ordinary untrimmed alias, explicit none, empty, pure ASCII/Unicode ws,
                # interior ASCII/Unicode ws, padded bad char, unknown trim mode, and follow-redirects=True.
                trim_refusals = [
                    ("trim_untouched_default", '(http:request "GET" (http:credential-url "BOTNOTRIM" "/getMe") () "" 5000 65536 False)'),
                    ("trim_explicit_none", '(http:request "GET" (http:credential-url "BOTNONE" "/getMe") () "" 5000 65536 False)'),
                    ("trim_empty", '(http:request "GET" (http:credential-url "TRIMEMPTY" "/getMe") () "" 5000 65536 False)'),
                    ("trim_ws_ascii", '(http:request "GET" (http:credential-url "TRIMWSASCII" "/getMe") () "" 5000 65536 False)'),
                    ("trim_ws_unicode", '(http:request "GET" (http:credential-url "TRIMWSUNI" "/getMe") () "" 5000 65536 False)'),
                    ("trim_interior_ascii", '(http:request "GET" (http:credential-url "TRIMINTASCII" "/getMe") () "" 5000 65536 False)'),
                    ("trim_interior_unicode", '(http:request "GET" (http:credential-url "TRIMINTUNI" "/getMe") () "" 5000 65536 False)'),
                    ("trim_bad_slash", '(http:request "GET" (http:credential-url "TRIMBADSLASH" "/getMe") () "" 5000 65536 False)'),
                    ("trim_bogus_mode", '(http:request "GET" (http:credential-url "TRIMBOGUS" "/getMe") () "" 5000 65536 False)'),
                    ("trim_follow_true", '(http:request "GET" (http:credential-url "BOTTRIM" "/getMe") () "" 5000 65536 True)'),
                ]
                for tag, req_expr in trim_refusals:
                    _LoopbackHandler.seen.clear()
                    out = run_case(args.binary, dialect, f"!(println! (io:try-submit {req_expr}))\n", base_env, work, tag)
                    assert ("failed" in out or "outside its host scope" in out) and "pending" not in out, f"{dialect}/{tag}: {out!r}"
                    assert len(_LoopbackHandler.seen) == 0, f"{dialect}/{tag}: sent unexpected HTTP request!"
                    checks += 1

    finally:
        httpd.shutdown()
        httpd.server_close()

    print(f"http credential-url: {checks} checks ({','.join(dialects)}), 0 failures")
    return 0


if __name__ == "__main__":
    sys.exit(main())
