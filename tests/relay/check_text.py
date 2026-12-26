"""Named snapshot grants and Relay's JSON value interface."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from select import select
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def run(binary, args, source, expected):
    result = subprocess.run([binary, "--lang", "relay", "--quiet", *args, "-e", source],
                            capture_output=True, text=True, timeout=30, cwd=ROOT)
    if result.returncode or result.stderr or result.stdout.splitlines() != expected:
        raise AssertionError((source, expected, result))


def grants(binary, folder):
    text = "πが好き"
    path = folder / "letter"
    path.write_text(text, encoding="utf-8")
    info = f'[(Document "{hashlib.sha256(text.encode()).hexdigest()}" {len(text.encode())})]'
    granted = ["--relay-text", "letter", path]
    run(binary, [*granted, "--relay-input", "private", path], """
        !(document:info &letter) !(document:info &private)
        !(document:text &private)
        !(document:text "letter")
        !(document:text (quote (NativeHandle "relay-document" 1)))
        !(document:text &letter)
    """, [info, info, "[text-grant-required]", "[text-grant-required]",
          "[text-grant-required]", f'["{text}"]'])
    # Change the path after the first observation. All handles still
    # refer to the granted version; launching a new session sees a new one.
    with subprocess.Popen([binary, "--lang", "relay", "--repl", *granted], cwd=ROOT,
                          text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as p:
        try:
            p.stdin.write("!(document:info &letter)\n")
            p.stdin.flush()
            if not select([p.stdout], [], [], 20)[0] or p.stdout.readline().strip() != info:
                raise AssertionError("incorrect text metadata")
            path.write_text("changed")
            out, err = p.communicate("!(document:text &letter)\n:quit\n", timeout=20)
            if p.returncode or err or out.strip() != f'["{text}"]':
                raise AssertionError((out, err))
        finally:
            if p.poll() is None:
                p.kill()
    run(binary, granted, "!(document:text &letter)", ['["changed"]'])
    path.write_bytes(b"")
    run(binary, granted, "!(document:text &letter)", ['[""]'])
    for invalid in [b"hidden\0tail", b"\x80", b"\xed\xa0\x80", b"\xf0\x90"]:
        path.write_bytes(invalid)
        res = subprocess.run([binary, "--lang", "relay", *granted, "-e", "!(println! bad)"],
                             cwd=ROOT, capture_output=True, timeout=20)
        if res.returncode != 1 or res.stdout or b"cannot snapshot Relay document" not in res.stderr:
            raise AssertionError((invalid, res))


def structured(binary):
    run(binary, [], """
        !(import! &self json)
        !(json:array-items (json:parse "[2,1]"))
        !(json:object-pairs (json:parse "{\\"a\\":1}"))
        !(json:get-all (json:parse "{\\"a\\":2,\\"a\\":3}") "a")
        !(car-atom (json:parse "{bad"))
    """, ["[(2 1)]", '[((JsonPair "a" 1))]', "[(JsonMatchesV1 (2 3))]", "[JsonFailureV1]"])
    for value in [False, None, [1, 2, 1], {"city": "Praha", "α": [True, "β"]}, {"n": -(2**62)}]:
        raw = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
        string = json.dumps(raw, ensure_ascii=False)
        run(binary, [], f"""!(import! &self json)
            !(== (json:parse {string}) (json:parse-reference {string}))
            !(== (json:stringify (json:parse {string})) {string})""", ["[True]", "[True]"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    with tempfile.TemporaryDirectory() as td:
        grants(binary, Path(td))
    if args.json:
        structured(binary)
    print("PASS: text grants, immutable snapshots, UTF-8" + (", JSON values" if args.json else ""))


if __name__ == "__main__":
    main()
