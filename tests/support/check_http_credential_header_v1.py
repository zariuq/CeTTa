#!/usr/bin/env python3
"""Verification of host-authorized scoped credential headers (http:credential):
1-arg preserved aliases, 3-arg (http:credential ALIAS HEADER PUBLIC-PREFIX)
verification, explicit multi-scope (_URL_PREFIX / _URL_PREFIXES), and optional
host-controlled Python trim (_TRIM=python) over synthetic loopback fixtures
across PeTTa, HE, and Prime."""

from __future__ import annotations

import argparse
import http.server
import json
import os
import socketserver
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

from engine_features import io_providers, languages

FIXTURE_TOKEN = "fixture-secret-fixture-999001-AaBbCcDdEeFf001122334455"
FIXTURE_DOTENV_TOKEN = "fixture-secret-dotenv-999002-ZzYyXxWwVv998877665544"
FIXTURE_ACCESS_KEY = "fixture-secret-key-777888999000"
FIXTURE_BASIC_VAL = "Basic dXNlcjpmaXh0dXJl"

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
       (let $_w (wait-ev $id)
         (READ $_rd $_w)))))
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
(= (check-head $id)
   (let $_r (io:wait-ready $id 5000)
     (let $_st (io:try-status $id)
       (let $_h (io:http-head $id)
         (let $_c (io:cancel $id)
           (HEAD $_h $_c))))))
(= (check-read $id)
   (let $_r (io:wait-ready $id 5000)
     (let $_rd (io:http-read $id 0 64)
       (let $_w (wait-ev $id)
         (READ $_rd $_w)))))
"""

HELPERS = {
    "petta": HELPERS_STD,
    "he": HELPERS_STD,
    "prime": HELPERS_PRIME,
}


def mstr(text: str) -> str:
    return json.dumps(text)


def make_handler(origin_label: str, seen: list[dict[str, object]]):
    class _Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: object) -> None:
            pass

        def _handle(self) -> None:
            length = int(self.headers.get("Content-Length", "0") or "0")
            body = self.rfile.read(length) if length > 0 else b""
            seen.append(
                {
                    "origin": origin_label,
                    "method": self.command,
                    "path": self.path,
                    "auth": self.headers.get("Authorization"),
                    "apikey": self.headers.get("X-Api-Key"),
                    "raw_keys": list(self.headers.keys()),
                    "body": body.decode("utf-8", "replace"),
                }
            )
            if self.path.endswith("/reflect-full"):
                payload = f"leaked:{FIXTURE_TOKEN}:end".encode("utf-8")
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
                self.send_response(200)
                self.send_header("Content-Type", "text/plain")
                self.end_headers()
                mid = len(FIXTURE_TOKEN) // 2
                self.wfile.write(("prefix-" + FIXTURE_TOKEN[:mid]).encode("utf-8"))
                self.wfile.flush()
                self.wfile.write((FIXTURE_TOKEN[mid:] + "-suffix").encode("utf-8"))
                self.wfile.flush()
                return
            if self.path.endswith("/binary"):
                payload = b"BIN\x00OK"
                self.send_response(200)
                self.send_header("Content-Length", str(len(payload)))
                self.end_headers()
                self.wfile.write(payload)
                return
            payload = json.dumps({"ok": True, "origin": origin_label, "path": self.path}).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)

        def do_GET(self) -> None:
            self._handle()

        def do_POST(self) -> None:
            self._handle()

    return _Handler


class _ReusableTCPServer(socketserver.ThreadingMixIn, socketserver.TCPServer):
    allow_reuse_address = True
    daemon_threads = True


def run_case(binary: Path, dialect: str, body: str, env: dict[str, str], work: Path, tag: str) -> str:
    prog = work / f"cred_hdr_{dialect}_{tag}.metta"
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
    for secret in (FIXTURE_TOKEN, FIXTURE_DOTENV_TOKEN, FIXTURE_ACCESS_KEY, FIXTURE_BASIC_VAL):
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
        print("SKIP: http-credential-header needs the native HTTP provider")
        return 0

    seen: list[dict[str, object]] = []
    servers = {}
    ports = {}
    for label in ("api", "files1", "files2", "unauth"):
        srv = _ReusableTCPServer(("127.0.0.1", 0), make_handler(label, seen))
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        servers[label] = srv
        ports[label] = srv.server_address[1]

    api_scope = f"http://127.0.0.1:{ports['api']}/api/"
    f1_scope = f"http://127.0.0.1:{ports['files1']}/"
    f2_scope = f"http://127.0.0.1:{ports['files2']}/"
    unauth_base = f"http://127.0.0.1:{ports['unauth']}"

    padded_token = (
        " \t\r\n\u00a0\u1680\u2000\u2003\u2028\u2029\u202f\u205f\u3000\u0085"
        + FIXTURE_TOKEN
        + "\u3000\u200a\u00a0\t\r\n "
    )
    padded_spaces_only = "  " + FIXTURE_TOKEN + "  "
    padded_basic = " \t\u3000" + FIXTURE_BASIC_VAL + "\u00a0\r\n "
    checks = 0

    try:
        with tempfile.TemporaryDirectory(prefix="cetta_cred_hdr_") as td:
            work = Path(td)
            dotenv_file = work / "fixture.env"
            dotenv_file.write_text(
                f'TRIM_DOTENV_SECRET="\u3000 {FIXTURE_DOTENV_TOKEN} \u00a0"\n',
                encoding="utf-8",
            )
            dotenv_reserved_trim = work / "reserved_trim.env"
            dotenv_reserved_trim.write_text(
                "CETTA_IO_AUTH_MULTI_ONLY_TRIM=none\n",
                encoding="utf-8",
            )
            dotenv_reserved_scopes = work / "reserved_scopes.env"
            dotenv_reserved_scopes.write_text(
                f"CETTA_IO_AUTH_MULTI_ONLY_URL_PREFIXES={unauth_base}/\n",
                encoding="utf-8",
            )

            base_env = {k: v for k, v in os.environ.items() if not k.startswith("CETTA_IO_AUTH_")}
            base_env.update(
                {
                    # Secrets
                    "HDR_PLAIN_SECRET": FIXTURE_TOKEN,
                    "HDR_PADDED_SECRET": padded_token,
                    "HDR_SPACED_SECRET": padded_spaces_only,
                    "HDR_APIKEY_SECRET": FIXTURE_ACCESS_KEY,
                    "HDR_BASIC_PADDED": padded_basic,
                    "HDR_EMPTY_SECRET": "",
                    "HDR_WS_ASCII": " \t\r\n ",
                    "HDR_WS_UNICODE": "\u00a0\u1680\u2000\u2028\u2029\u202f\u205f\u3000\u0085",
                    "HDR_INT_LF": "fixture-secret-bad\nsecret",
                    "HDR_INT_CR": "fixture-secret-bad\rsecret",
                    "HDR_INT_TAB": "fixture-secret-bad\tsecret",
                    "HDR_INT_VTAB": "fixture-secret-bad\x0bsecret",
                    "HDR_INT_UNI_NBSP": "fixture-secret-bad\u00a0secret",
                    "HDR_INT_UNI_IDEO": "fixture-secret-bad\u3000secret",
                    "TRIM_DOTENV_SECRET": "initial-unused",
                    # 1. Preserved single-scope ordinary alias (no _TRIM)
                    "CETTA_IO_AUTH_LEGACY_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_LEGACY_HEADER": "Authorization",
                    "CETTA_IO_AUTH_LEGACY_ENV": "HDR_PLAIN_SECRET",
                    "CETTA_IO_AUTH_LEGACY_PREFIX": "Bearer ",
                    # 2. Ordinary untrimmed alias on space-padded secret (must keep literal spaces)
                    "CETTA_IO_AUTH_UNTRIM_SP_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_UNTRIM_SP_HEADER": "Authorization",
                    "CETTA_IO_AUTH_UNTRIM_SP_ENV": "HDR_SPACED_SECRET",
                    "CETTA_IO_AUTH_UNTRIM_SP_PREFIX": "Bearer ",
                    # 3. Explicit _TRIM=none on CR/LF-padded secret (must refuse, not trim)
                    "CETTA_IO_AUTH_TRIMNONE_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_TRIMNONE_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIMNONE_ENV": "HDR_PADDED_SECRET",
                    "CETTA_IO_AUTH_TRIMNONE_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIMNONE_TRIM": "none",
                    # 4. Multi-scope via _URL_PREFIXES only (3 origins, space + newline + tab) + _TRIM=python
                    "CETTA_IO_AUTH_MULTI_ONLY_URL_PREFIXES": f" {api_scope}\n\t{f1_scope}  {f2_scope} ",
                    "CETTA_IO_AUTH_MULTI_ONLY_HEADER": "Authorization",
                    "CETTA_IO_AUTH_MULTI_ONLY_ENV": "HDR_PADDED_SECRET",
                    "CETTA_IO_AUTH_MULTI_ONLY_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_MULTI_ONLY_TRIM": "python",
                    # 5. Multi-scope via _URL_PREFIX + _URL_PREFIXES + _TRIM=python
                    "CETTA_IO_AUTH_MULTI_BOTH_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_MULTI_BOTH_URL_PREFIXES": f"{f1_scope} {f2_scope}",
                    "CETTA_IO_AUTH_MULTI_BOTH_HEADER": "Authorization",
                    "CETTA_IO_AUTH_MULTI_BOTH_ENV": "HDR_PADDED_SECRET",
                    "CETTA_IO_AUTH_MULTI_BOTH_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_MULTI_BOTH_TRIM": "python",
                    # 6. Empty prefix alias (X-Api-Key with unset _PREFIX)
                    "CETTA_IO_AUTH_APIKEY_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_APIKEY_HEADER": "X-Api-Key",
                    "CETTA_IO_AUTH_APIKEY_ENV": "HDR_APIKEY_SECRET",
                    # 7. Trimmed opaque header preserving interior ASCII space (PREFIX="")
                    "CETTA_IO_AUTH_BASICTRIM_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_BASICTRIM_HEADER": "Authorization",
                    "CETTA_IO_AUTH_BASICTRIM_ENV": "HDR_BASIC_PADDED",
                    "CETTA_IO_AUTH_BASICTRIM_PREFIX": "",
                    "CETTA_IO_AUTH_BASICTRIM_TRIM": "python",
                    # 8. Dotenv-fed trimmed alias
                    "CETTA_IO_AUTH_DOTENVTRIM_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_DOTENVTRIM_HEADER": "Authorization",
                    "CETTA_IO_AUTH_DOTENVTRIM_ENV": "TRIM_DOTENV_SECRET",
                    "CETTA_IO_AUTH_DOTENVTRIM_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_DOTENVTRIM_TRIM": "python",
                    # 9. Malformed multi-scope configurations (must fail closed for the whole alias)
                    "CETTA_IO_AUTH_BAD_NOSLASH_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_BAD_NOSLASH_URL_PREFIXES": f"http://127.0.0.1:{ports['files1']}",
                    "CETTA_IO_AUTH_BAD_NOSLASH_HEADER": "Authorization",
                    "CETTA_IO_AUTH_BAD_NOSLASH_ENV": "HDR_PLAIN_SECRET",
                    "CETTA_IO_AUTH_BAD_NOSLASH_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_BAD_COMMA_URL_PREFIXES": f"{api_scope},{f1_scope}",
                    "CETTA_IO_AUTH_BAD_COMMA_HEADER": "Authorization",
                    "CETTA_IO_AUTH_BAD_COMMA_ENV": "HDR_PLAIN_SECRET",
                    "CETTA_IO_AUTH_BAD_COMMA_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_BAD_AT_URL_PREFIXES": f"{api_scope} http://user@127.0.0.1:{ports['files1']}/",
                    "CETTA_IO_AUTH_BAD_AT_HEADER": "Authorization",
                    "CETTA_IO_AUTH_BAD_AT_ENV": "HDR_PLAIN_SECRET",
                    "CETTA_IO_AUTH_BAD_AT_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_BAD_WS_MULTI_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_BAD_WS_MULTI_URL_PREFIXES": "   \t\n ",
                    "CETTA_IO_AUTH_BAD_WS_MULTI_HEADER": "Authorization",
                    "CETTA_IO_AUTH_BAD_WS_MULTI_ENV": "HDR_PLAIN_SECRET",
                    "CETTA_IO_AUTH_BAD_WS_MULTI_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_BAD_NOSCOPE_HEADER": "Authorization",
                    "CETTA_IO_AUTH_BAD_NOSCOPE_ENV": "HDR_PLAIN_SECRET",
                    "CETTA_IO_AUTH_BAD_NOSCOPE_PREFIX": "Bearer ",
                    # 10. Trim error / rejection aliases
                    "CETTA_IO_AUTH_TRIM_EMPTY_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_TRIM_EMPTY_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_EMPTY_ENV": "HDR_EMPTY_SECRET",
                    "CETTA_IO_AUTH_TRIM_EMPTY_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_EMPTY_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_WS_ASCII_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_TRIM_WS_ASCII_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_WS_ASCII_ENV": "HDR_WS_ASCII",
                    "CETTA_IO_AUTH_TRIM_WS_ASCII_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_WS_ASCII_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_WS_UNI_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_TRIM_WS_UNI_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_WS_UNI_ENV": "HDR_WS_UNICODE",
                    "CETTA_IO_AUTH_TRIM_WS_UNI_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_WS_UNI_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_INT_LF_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_TRIM_INT_LF_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_INT_LF_ENV": "HDR_INT_LF",
                    "CETTA_IO_AUTH_TRIM_INT_LF_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_INT_LF_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_INT_CR_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_TRIM_INT_CR_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_INT_CR_ENV": "HDR_INT_CR",
                    "CETTA_IO_AUTH_TRIM_INT_CR_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_INT_CR_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_INT_TAB_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_TRIM_INT_TAB_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_INT_TAB_ENV": "HDR_INT_TAB",
                    "CETTA_IO_AUTH_TRIM_INT_TAB_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_INT_TAB_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_INT_VTAB_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_TRIM_INT_VTAB_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_INT_VTAB_ENV": "HDR_INT_VTAB",
                    "CETTA_IO_AUTH_TRIM_INT_VTAB_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_INT_VTAB_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_INT_NBSP_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_TRIM_INT_NBSP_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_INT_NBSP_ENV": "HDR_INT_UNI_NBSP",
                    "CETTA_IO_AUTH_TRIM_INT_NBSP_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_INT_NBSP_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_INT_IDEO_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_TRIM_INT_IDEO_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_INT_IDEO_ENV": "HDR_INT_UNI_IDEO",
                    "CETTA_IO_AUTH_TRIM_INT_IDEO_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_INT_IDEO_TRIM": "python",
                    "CETTA_IO_AUTH_TRIM_BOGUS_URL_PREFIX": api_scope,
                    "CETTA_IO_AUTH_TRIM_BOGUS_HEADER": "Authorization",
                    "CETTA_IO_AUTH_TRIM_BOGUS_ENV": "HDR_PLAIN_SECRET",
                    "CETTA_IO_AUTH_TRIM_BOGUS_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_TRIM_BOGUS_TRIM": "bogus",
                }
            )

            for dialect in dialects:
                # 1. Preserved 1-arg alias & untrimmed literal spaces
                seen.clear()
                out = run_case(
                    args.binary,
                    dialect,
                    f'!(println! (run-req (http:request "POST" "{api_scope}auth.test" ((http:credential "LEGACY")) "{{}}" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" "{api_scope}spaces" ((http:credential "UNTRIM_SP")) "" 5000 65536 False)))\n',
                    base_env,
                    work,
                    "legacy_ok",
                )
                assert out.count("http:response 200") == 2, out
                assert len(seen) == 2
                assert seen[0]["auth"] == f"Bearer {FIXTURE_TOKEN}"
                assert seen[1]["auth"] == f"Bearer {padded_spaces_only}"
                checks += 2

                # 2. 3-arg (http:credential ALIAS HEADER PUBLIC-PREFIX) verification:
                #    exact header, case-insensitive header, empty prefix, interior ASCII space with _TRIM=python
                seen.clear()
                out = run_case(
                    args.binary,
                    dialect,
                    f'!(println! (run-req (http:request "POST" "{api_scope}chat.postMessage" ((http:credential "LEGACY" "Authorization" "Bearer ")) "{{}}" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" "{api_scope}auth.case" ((http:credential "LEGACY" "authorization" "Bearer ")) "" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" "{api_scope}key.check" ((http:credential "APIKEY" "X-Api-Key" "")) "" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" "{api_scope}basic.check" ((http:credential "BASICTRIM" "Authorization" "")) "" 5000 65536 False)))\n',
                    base_env,
                    work,
                    "verified_3arg_ok",
                )
                assert out.count("http:response 200") == 4, out
                assert len(seen) == 4
                assert seen[0]["auth"] == f"Bearer {FIXTURE_TOKEN}"
                assert seen[1]["auth"] == f"Bearer {FIXTURE_TOKEN}"
                assert "Authorization" in seen[1]["raw_keys"]
                assert seen[2]["apikey"] == FIXTURE_ACCESS_KEY
                assert seen[3]["auth"] == FIXTURE_BASIC_VAL
                checks += 4

                # 3. Multi-scope (_URL_PREFIXES alone & _URL_PREFIX + _URL_PREFIXES) with _TRIM=python,
                #    parity with crypto:env-trimmed-nonempty?, query %2F cursor, and @ in file path
                seen.clear()
                out = run_case(
                    args.binary,
                    dialect,
                    '!(println! (TRIM-NONEMPTY (crypto:env-trimmed-nonempty? "HDR_PADDED_SECRET") (crypto:env-trimmed-nonempty? "HDR_WS_UNICODE") (crypto:env-trimmed-nonempty? "HDR_EMPTY_SECRET")))\n'
                    f'!(println! (run-req (http:request "GET" "{api_scope}conversations.list?cursor=abc%2Fdef&email=u@e.test" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" "{f1_scope}files-pri/T1/photo@2x.png?download=1" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" "{f2_scope}pub/doc.pdf" ((http:credential "MULTI_ONLY")) "" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "POST" "{api_scope}files.info" ((http:credential "MULTI_BOTH" "Authorization" "Bearer ")) "{{}}" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" "{f1_scope}files-pri/T1/a.bin" ((http:credential "MULTI_BOTH" "Authorization" "Bearer ")) "" 5000 65536 False)))\n'
                    f'!(println! (run-req (http:request "GET" "{f2_scope}files-tmb/T1/b.bin" ((http:credential "MULTI_BOTH" "Authorization" "Bearer ")) "" 5000 65536 False)))\n',
                    base_env,
                    work,
                    "multi_scope_trim_ok",
                )
                assert "(TRIM-NONEMPTY True False False)" in out or "(TRIM-NONEMPTY true false false)" in out, out
                assert out.count("http:response 200") == 6, out
                assert len(seen) == 6
                assert [row["origin"] for row in seen] == ["api", "files1", "files2", "api", "files1", "files2"]
                for row in seen:
                    assert row["auth"] == f"Bearer {FIXTURE_TOKEN}", row
                checks += 7

                # 4. Dotenv overlay override=True feeds Unicode-padded secret to _TRIM=python alias,
                #    while .env attempts to override _TRIM or _URL_PREFIXES fail closed.
                seen.clear()
                if dialect == "prime":
                    dotenv_prog = (
                        f'!(let $_l (system:dotenv-load {mstr(str(dotenv_file))} True True "utf-8" ())\n'
                        f'   (println! (run-req (http:request "GET" "{api_scope}from-dotenv" ((http:credential "DOTENVTRIM" "Authorization" "Bearer ")) "" 5000 65536 False)))){{$_l}}\n'
                        f'!(println! (system:dotenv-load {mstr(str(dotenv_reserved_trim))} True True "utf-8" ()))\n'
                        f'!(println! (system:dotenv-load {mstr(str(dotenv_reserved_scopes))} True True "utf-8" ()))\n'
                    )
                else:
                    dotenv_prog = (
                        f'!(let $_l (system:dotenv-load {mstr(str(dotenv_file))} True True "utf-8" ())\n'
                        f'   (println! (run-req (http:request "GET" "{api_scope}from-dotenv" ((http:credential "DOTENVTRIM" "Authorization" "Bearer ")) "" 5000 65536 False))))\n'
                        f'!(println! (system:dotenv-load {mstr(str(dotenv_reserved_trim))} True True "utf-8" ()))\n'
                        f'!(println! (system:dotenv-load {mstr(str(dotenv_reserved_scopes))} True True "utf-8" ()))\n'
                    )
                out = run_case(args.binary, dialect, dotenv_prog, base_env, work, "dotenv_trim")
                assert "http:response 200" in out, out
                assert "reserved-credential-scope" in out and out.count("reserved-credential-scope") == 2, out
                assert len(seen) == 1 and seen[0]["auth"] == f"Bearer {FIXTURE_DOTENV_TOKEN}"
                checks += 3

                # 5. Reflection guards on retained trimmed secret:
                #    http:response, http:binary, http:save, io:http-head, incremental io:http-read
                save_ok = work / f"saved_ok_{dialect}.bin"
                save_bad = work / f"saved_bad_{dialect}.bin"
                save_hdr = work / f"saved_hdr_{dialect}.bin"
                for tag, req_expr, want in [
                    ("reflect_body", f'(http:request "GET" "{f1_scope}reflect-full" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)', "credential-in-response"),
                    ("reflect_bin", f'(http:request "GET" "{f2_scope}reflect-full" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False (http:binary))', "credential-in-response"),
                    ("clean_bin", f'(http:request "GET" "{f2_scope}binary" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False (http:binary))', "bytes-response"),
                    ("reflect_save", f'(http:request "GET" "{f1_scope}reflect-full" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False (http:save {mstr(str(save_bad))}))', "credential-in-response"),
                    ("clean_save", f'(http:request "GET" "{f1_scope}files-pri/ok.txt" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False (http:save {mstr(str(save_ok))}))', "saved"),
                    ("reflect_hdr_save", f'(http:request "GET" "{f1_scope}reflect-header" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False (http:save {mstr(str(save_hdr))}))', "credential-in-response"),
                ]:
                    out = run_case(args.binary, dialect, f"!(println! (run-req {req_expr}))\n", base_env, work, tag)
                    assert want in out, f"{dialect}/{tag}: expected {want!r} in {out!r}"
                    checks += 1
                assert not save_bad.exists() and not save_hdr.exists()
                assert save_ok.exists() and b"files1" in save_ok.read_bytes()
                checks += 2

                if dialect == "prime":
                    head_prog = (
                        f'!(case (io:submit (http:request "GET" "{f1_scope}reflect-header" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False))\n'
                        '   (((io:pending $id) (println! (check-head $id))))){$id}\n'
                    )
                    read_prog = (
                        f'!(case (io:submit (http:request "GET" "{f1_scope}reflect-chunked" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False))\n'
                        '   (((io:pending $id2) (println! (check-read $id2))))){$id2}\n'
                    )
                else:
                    head_prog = (
                        f'!(case (io:submit (http:request "GET" "{f1_scope}reflect-header" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False))\n'
                        '   (((io:pending $id) (println! (check-head $id)))))\n'
                    )
                    read_prog = (
                        f'!(case (io:submit (http:request "GET" "{f1_scope}reflect-chunked" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False))\n'
                        '   (((io:pending $id2) (println! (check-read $id2)))))\n'
                    )
                out_h = run_case(args.binary, dialect, head_prog, base_env, work, "head_reflect")
                assert "credential-in-response" in out_h, out_h
                out_r = run_case(args.binary, dialect, read_prog, base_env, work, "read_reflect")
                assert "credential-in-response" in out_r, out_r
                checks += 2

                # 6. Comprehensive fail-closed refusals (all must perform ZERO HTTP requests!)
                refusals = [
                    # Authored header / prefix mismatches
                    ("bad_header_name", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" "X-Api-Key" "Bearer ")) "" 5000 65536 False)'),
                    ("bad_prefix_word", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" "Authorization" "Token ")) "" 5000 65536 False)'),
                    ("bad_prefix_nospace", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" "Authorization" "Bearer")) "" 5000 65536 False)'),
                    ("bad_prefix_case", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" "Authorization" "bearer ")) "" 5000 65536 False)'),
                    ("bad_prefix_empty", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" "Authorization" "")) "" 5000 65536 False)'),
                    ("bad_prefix_nonempty", f'(http:request "GET" "{api_scope}ok" ((http:credential "APIKEY" "X-Api-Key" "Bearer ")) "" 5000 65536 False)'),
                    ("bad_header_crlf", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" "Authorization\\r\\nX-Bad" "Bearer ")) "" 5000 65536 False)'),
                    ("bad_arity_2", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" "Authorization")) "" 5000 65536 False)'),
                    ("bad_arity_4", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" "Authorization" "Bearer " "extra")) "" 5000 65536 False)'),
                    ("bad_nonstring_hdr", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" 123 "Bearer ")) "" 5000 65536 False)'),
                    ("override_header", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ") (http:header "authorization" "override")) "" 5000 65536 False)'),
                    ("dup_credential", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ") (http:credential "LEGACY")) "" 5000 65536 False)'),
                    # Scope / traversal / redirect refusals
                    ("unauth_origin", f'(http:request "GET" "{unauth_base}/api/ok" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("wrong_path_prefix", f'(http:request "GET" "http://127.0.0.1:{ports["api"]}/other/ok" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("exact_prefix_only", f'(http:request "GET" "{api_scope}" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("dotdot_mid", f'(http:request "GET" "{api_scope}../other" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("dotdot_trail", f'(http:request "GET" "{api_scope}.." ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("dot_trail", f'(http:request "GET" "{api_scope}." ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("pct2e_path", f'(http:request "GET" "{api_scope}%2e%2e/other" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("pct2f_path", f'(http:request "GET" "{api_scope}a%2fb" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("double_slash", f'(http:request "GET" "{api_scope}/evil" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("fragment", f'(http:request "GET" "{api_scope}ok#frag" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("follow_true", f'(http:request "GET" "{api_scope}ok" ((http:credential "MULTI_ONLY" "Authorization" "Bearer ")) "" 5000 65536 True)'),
                    # Malformed host multi-scope configs (whole alias must fail closed)
                    ("bad_noslash", f'(http:request "GET" "{api_scope}ok" ((http:credential "BAD_NOSLASH" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("bad_comma", f'(http:request "GET" "{api_scope}ok" ((http:credential "BAD_COMMA" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("bad_at", f'(http:request "GET" "{api_scope}ok" ((http:credential "BAD_AT" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("bad_ws_multi", f'(http:request "GET" "{api_scope}ok" ((http:credential "BAD_WS_MULTI" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("bad_noscope", f'(http:request "GET" "{api_scope}ok" ((http:credential "BAD_NOSCOPE" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    # Trim refusals
                    ("trim_none_padded_crlf", f'(http:request "GET" "{api_scope}ok" ((http:credential "TRIMNONE" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("trim_empty", f'(http:request "GET" "{api_scope}ok" ((http:credential "TRIM_EMPTY" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("trim_ws_ascii", f'(http:request "GET" "{api_scope}ok" ((http:credential "TRIM_WS_ASCII" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("trim_ws_uni", f'(http:request "GET" "{api_scope}ok" ((http:credential "TRIM_WS_UNI" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("trim_int_lf", f'(http:request "GET" "{api_scope}ok" ((http:credential "TRIM_INT_LF" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("trim_int_cr", f'(http:request "GET" "{api_scope}ok" ((http:credential "TRIM_INT_CR" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("trim_int_tab", f'(http:request "GET" "{api_scope}ok" ((http:credential "TRIM_INT_TAB" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("trim_int_vtab", f'(http:request "GET" "{api_scope}ok" ((http:credential "TRIM_INT_VTAB" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("trim_int_nbsp", f'(http:request "GET" "{api_scope}ok" ((http:credential "TRIM_INT_NBSP" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("trim_int_ideo", f'(http:request "GET" "{api_scope}ok" ((http:credential "TRIM_INT_IDEO" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                    ("trim_bogus_mode", f'(http:request "GET" "{api_scope}ok" ((http:credential "TRIM_BOGUS" "Authorization" "Bearer ")) "" 5000 65536 False)'),
                ]
                for tag, req_expr in refusals:
                    seen.clear()
                    out = run_case(args.binary, dialect, f"!(println! (io:try-submit {req_expr}))\n", base_env, work, tag)
                    assert (
                        "failed" in out
                        or "outside its host scope" in out
                        or "http:header" in out
                        or "overridden or duplicated" in out
                    ) and "pending" not in out, f"{dialect}/{tag}: {out!r}"
                    assert len(seen) == 0, f"{dialect}/{tag}: sent unexpected HTTP request: {seen}"
                    checks += 1
    finally:
        for srv in servers.values():
            srv.shutdown()
            srv.server_close()

    print(f"http credential-header: {checks} checks ({','.join(dialects)}), 0 failures")
    return 0


if __name__ == "__main__":
    sys.exit(main())
