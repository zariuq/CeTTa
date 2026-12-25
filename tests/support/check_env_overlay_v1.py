#!/usr/bin/env python3
"""Self-contained verification for CeTTa native env overlay, dotenv loader,
monotonic bootstrap seal, scoped HTTP/crypto credential hooks, secret redaction,
and stream-isatty? across HE, PeTTa, and Prime. Uses fixture secrets only.
"""
from __future__ import annotations

import http.server
import json
import os
import pty
import socketserver
import subprocess
import sys
import tempfile
import threading
from pathlib import Path
from typing import Any

from engine_features import io_providers, languages

FIXTURE_DOTENV = "sk-fixture-dotenv-99182736"
FIXTURE_PROC = "sk-fixture-proc-44556677"
FIXTURE_RELOAD = "sk-fixture-reload-77889900"
FIXTURE_AUTH = "omega-fixture-auth-11223344"
FIXTURE_SECRETS = [FIXTURE_DOTENV, FIXTURE_PROC, FIXTURE_RELOAD, FIXTURE_AUTH]


def mstr(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def run_cetta(binary: Path, code: str, *, lang: str = "petta", env_extra: dict[str, str] | None = None) -> tuple[int, str, str]:
    env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"}
    if env_extra:
        env.update(env_extra)
    with tempfile.TemporaryDirectory(prefix="cetta_env_overlay_test_") as td:
        prog = Path(td) / "test.metta"
        prog.write_text(code, encoding="utf-8")
        p = subprocess.run(
            [str(binary), "--lang", lang, str(prog)],
            cwd=td,
            env=env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=20.0,
        )
        for sec in FIXTURE_SECRETS:
            assert sec not in p.stdout, f"secret leaked to stdout: {sec}"
            assert sec not in p.stderr, f"secret leaked to stderr: {sec}"
        return p.returncode, p.stdout, p.stderr


def parse_json_last(stdout: str) -> Any:
    for ln in reversed(stdout.splitlines()):
        s = ln.strip()
        if s.startswith('"{') and s.endswith('}"'):
            return json.loads(json.loads(s))
        if s.startswith("{") and s.endswith("}"):
            return json.loads(s)
    raise AssertionError(f"no JSON object in stdout: {stdout!r}")


class _Handler(http.server.BaseHTTPRequestHandler):
    seen: list[dict[str, Any]] = []

    def log_message(self, fmt: str, *args: Any) -> None:
        return

    def do_POST(self) -> None:
        n = int(self.headers.get("Content-Length", "0"))
        if n:
            self.rfile.read(n)
        rec = {
            "path": self.path,
            "auth": self.headers.get("Authorization"),
            "derived": self.headers.get("X-Derived"),
        }
        self.seen.append(rec)
        if self.path == "/v1/reflect":
            body = json.dumps({"echo": rec["auth"] or ""}).encode("utf-8")
        else:
            body = b'{"ok":true}'
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


def main() -> int:
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <cetta-binary>", file=sys.stderr)
        return 2
    binary = Path(sys.argv[1]).resolve()
    checks = 0

    # 1. Ordinary values, process overrides (incl. empty vs absent), transitive
    #    taint across reloads, monotonic seal, and CETTA_IO_AUTH_* refusal.
    with tempfile.TemporaryDirectory(prefix="env_overlay_core_") as td:
        tdp = Path(td)
        f1 = tdp / "one.env"
        f1.write_text(
            f"ORD=v1\nORD_EMPTY=\nPROC_WIN=v1\nPROC_EMPTY_WIN=v1\n"
            f"OPENAI_API_KEY={FIXTURE_DOTENV}\n"
            f"DERIVED=tok-${{OPENAI_API_KEY}}\n"
            f"HOP2=h-${{DERIVED}}\n"
            f"OMEGA_AUTH_SECRET=  {FIXTURE_AUTH}  \n",
            encoding="utf-8",
        )
        f2 = tdp / "two.env"
        f2.write_text(
            f"DERIVED=plain_attempt\nHOP3=r-${{DERIVED}}\nORD_TWO=v2\n",
            encoding="utf-8",
        )
        f3 = tdp / "three.env"
        f3.write_text(f"ORD=post_seal_attempt\nOPENAI_API_KEY={FIXTURE_RELOAD}\n", encoding="utf-8")
        finj = tdp / "inj.env"
        finj.write_text("SHOULD_NOT_LOAD=1\nCETTA_IO_AUTH_OPENAI_URL_PREFIX=http://127.0.0.1/\n", encoding="utf-8")

        code = f"""
!(import! &self (library system))
!(import! &self (library crypto))
!(import! &self (library json))
!(let* (($l-inj (system:dotenv-load {mstr(str(finj))} True True "utf-8" ()))
        ($st-inj (system:env-state "SHOULD_NOT_LOAD"))
        ($l1 (system:dotenv-load {mstr(str(f1))} False True "utf-8" ()))
        ($l2 (system:dotenv-load {mstr(str(f2))} False True "utf-8" ()))
        ($c-ok (crypto:env-trimmed-compare-digest "OMEGA_AUTH_SECRET" {mstr(FIXTURE_AUTH)}))
        ($c-no (crypto:env-trimmed-compare-digest "OMEGA_AUTH_SECRET" "nope"))
        ($red1 (system:redact-secrets "Bearer {FIXTURE_DOTENV}"))
        ($red2 (system:redact-secrets "x=tok-{FIXTURE_DOTENV}"))
        ($sl (system:env-seal))
        ($l3 (system:dotenv-load {mstr(str(f3))} True True "utf-8" ())))
   (println! (json:stringify (JsonObject (
     (JsonPair "l_inj" (JsonString (repr $l-inj)))
     (JsonPair "st_inj" (JsonString (repr $st-inj)))
     (JsonPair "l1" (JsonString (repr $l1)))
     (JsonPair "l2" (JsonString (repr $l2)))
     (JsonPair "ord" (JsonString (system:env-ordinary "ORD" "fb")))
     (JsonPair "ord_empty" (JsonString (repr (Obs (system:env-state "ORD_EMPTY") (system:env-ordinary "ORD_EMPTY" "fb")))))
     (JsonPair "proc_win" (JsonString (system:env-ordinary "PROC_WIN" "fb")))
     (JsonPair "proc_empty" (JsonString (repr (Obs (system:env-state "PROC_EMPTY_WIN") (system:env-ordinary "PROC_EMPTY_WIN" "fb")))))
     (JsonPair "key_st" (JsonString (repr (system:env-state "OPENAI_API_KEY"))))
     (JsonPair "key_ord" (JsonString (repr (system:env-ordinary "OPENAI_API_KEY" "fb"))))
     (JsonPair "der_ord" (JsonString (repr (system:env-ordinary "DERIVED" "fb"))))
     (JsonPair "hop2_ord" (JsonString (repr (system:env-ordinary "HOP2" "fb"))))
     (JsonPair "hop3_ord" (JsonString (repr (system:env-ordinary "HOP3" "fb"))))
     (JsonPair "c_ok" (JsonString (repr $c-ok)))
     (JsonPair "c_no" (JsonString (repr $c-no)))
     (JsonPair "red1" (JsonString $red1))
     (JsonPair "red2" (JsonString $red2))
     (JsonPair "sl" (JsonString (repr ($sl (system:env-sealed?)))))
     (JsonPair "l3" (JsonString (repr $l3))))))))
"""
        rc, out, err = run_cetta(binary, code, env_extra={"PROC_WIN": "from_proc", "PROC_EMPTY_WIN": ""})
        assert rc == 0, err
        r = parse_json_last(out)
        exp = {
            "l_inj": '(system:dotenv-error reserved-credential-scope "CETTA_IO_AUTH_OPENAI_URL_PREFIX")',
            "st_inj": "absent",
            "l1": "(system:dotenv-loaded true)",
            "l2": "(system:dotenv-loaded true)",
            "ord": "v1",
            "ord_empty": '(Obs empty "")',
            "proc_win": "from_proc",
            "proc_empty": '(Obs empty "")',
            "key_st": "nonempty",
            "key_ord": '(system:env-protected "OPENAI_API_KEY")',
            "der_ord": '(system:env-protected "DERIVED")',
            "hop2_ord": '(system:env-protected "HOP2")',
            "hop3_ord": '(system:env-protected "HOP3")',
            "c_ok": "true",
            "c_no": "false",
            "red1": "Bearer [redacted]",
            "red2": "x=[redacted]",
            "sl": "(true true)",
            "l3": '(system:dotenv-error sealed "environment overlay is sealed")',
        }
        for k, v in exp.items():
            assert r[k] == v, f"{k}: {r[k]!r} != {v!r}"
            checks += 1

        # 2. Live loopback scoped HTTP auth (dotenv, proc override, dotenv override,
        #    interpolated credential, empty refusal, out-of-scope, reflection guard)
        if "http" in io_providers(binary):
            _Handler.seen = []
            httpd = socketserver.TCPServer(("127.0.0.1", 0), _Handler)
            port = httpd.server_address[1]
            t = threading.Thread(target=httpd.serve_forever, daemon=True)
            t.start()
            try:
                scope = {
                    "CETTA_IO_AUTH_OPENAI_URL_PREFIX": f"http://127.0.0.1:{port}/v1/",
                    "CETTA_IO_AUTH_OPENAI_HEADER": "Authorization",
                    "CETTA_IO_AUTH_OPENAI_ENV": "OPENAI_API_KEY",
                    "CETTA_IO_AUTH_OPENAI_PREFIX": "Bearer ",
                    "CETTA_IO_AUTH_DERIVED_URL_PREFIX": f"http://127.0.0.1:{port}/v1/",
                    "CETTA_IO_AUTH_DERIVED_HEADER": "X-Derived",
                    "CETTA_IO_AUTH_DERIVED_ENV": "DERIVED",
                    "CETTA_IO_AUTH_DERIVED_PREFIX": "",
                }

                def do_http(override: bool, url: str, alias: str, extra_env: dict[str, str]) -> str:
                    hcode = f"""
!(import! &self (library system))
!(import! &self (library io))
!(import! &self (library json))
(= (go $req) (case (catch (io:submit $req)) (((io:pending $id) (io:wait $id 5000)) ($e $e))))
!(let* (($_ (system:dotenv-load {mstr(str(f1))} {"True" if override else "False"} True "utf-8" ()))
        ($res (go (http:request "POST" {mstr(url)} ((http:credential {mstr(alias)})) "{{}}" 5000 65536 False))))
   (println! (json:stringify (JsonObject ((JsonPair "res" (JsonString (repr $res))))))))
"""
                    rc2, out2, err2 = run_cetta(binary, hcode, env_extra=dict(scope, **extra_env))
                    assert rc2 == 0, err2
                    return parse_json_last(out2)["res"]

                url_ok = f"http://127.0.0.1:{port}/v1/emb"
                assert "(http:response 200 " in do_http(False, url_ok, "OPENAI", {})
                assert _Handler.seen[-1]["auth"] == f"Bearer {FIXTURE_DOTENV}"
                checks += 1

                assert "(http:response 200 " in do_http(False, url_ok, "OPENAI", {"OPENAI_API_KEY": FIXTURE_PROC})
                assert _Handler.seen[-1]["auth"] == f"Bearer {FIXTURE_PROC}"
                checks += 1

                assert "(http:response 200 " in do_http(True, url_ok, "OPENAI", {"OPENAI_API_KEY": FIXTURE_PROC})
                assert _Handler.seen[-1]["auth"] == f"Bearer {FIXTURE_DOTENV}"
                checks += 1

                assert "(http:response 200 " in do_http(False, url_ok, "DERIVED", {"OPENAI_API_KEY": FIXTURE_PROC})
                assert _Handler.seen[-1]["derived"] == f"tok-{FIXTURE_PROC}"
                checks += 1

                _Handler.seen.clear()
                assert "http:response" not in do_http(False, url_ok, "OPENAI", {"OPENAI_API_KEY": ""})
                assert len(_Handler.seen) == 0
                checks += 1

                assert "http:response" not in do_http(False, f"http://127.0.0.1:{port}/oob", "OPENAI", {})
                assert len(_Handler.seen) == 0
                checks += 1

                assert "(http:response 200 " not in do_http(False, f"http://127.0.0.1:{port}/v1/reflect", "OPENAI", {})
                checks += 1
            finally:
                httpd.shutdown()
                httpd.server_close()

        # 3. stream-isatty? (pipe vs PTY) + HE / PeTTa / Prime dialects
        mfd, sfd = pty.openpty()
        try:
            pcode = tdp / "pty.metta"
            pcode.write_text(
                '!(import! &self (library system))\n'
                '!(system:write stderr (repr ((system:stream-isatty? stdout) (system:stream-isatty? stderr))))\n',
                encoding="utf-8",
            )
            pr = subprocess.run(
                [str(binary), "--lang", "petta", str(pcode)],
                stdin=subprocess.DEVNULL,
                stdout=sfd,
                stderr=subprocess.PIPE,
                text=True,
                timeout=15.0,
            )
            assert pr.returncode == 0 and pr.stderr.strip() == "(true false)", pr.stderr
            checks += 1
        finally:
            os.close(mfd)
            os.close(sfd)

        for dialect in languages(binary):
            dcode = f"""
!(import! &self (library system))
!(system:dotenv-load {mstr(str(f1))} False True "utf-8" ())
!(system:env-ordinary "ORD" "fb")
!(system:env-state "OPENAI_API_KEY")
!(system:env-seal)
!(system:stream-isatty? stderr)
"""
            rc3, out3, err3 = run_cetta(binary, dcode, lang=dialect)
            assert rc3 == 0 and '"v1"' in out3 and "nonempty" in out3, (dialect, out3, err3)
            checks += 1

    print(f"env_overlay: {checks} checks, 0 failures")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
