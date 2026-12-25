#!/usr/bin/env python3
"""(library uri) in each dialect: encoding, decoding and form data against Python's
urllib.parse, splitting by the expression of RFC 3986 appendix B, and joining by the
examples of its section 5.4 (strict).

usage: check_uri_v1.py <cetta-binary>
"""
import random
import re
import subprocess
import sys
from urllib.parse import parse_qsl, quote, unquote, urlencode

from engine_features import languages

BASE = "http://a/b/c/d;p?q"
JOINS = {"g:h": "g:h", "g": "http://a/b/c/g", "./g": "http://a/b/c/g", "g/": "http://a/b/c/g/", "/g": "http://a/g", "//g": "http://g",
         "?y": "http://a/b/c/d;p?y", "g?y": "http://a/b/c/g?y", "#s": "http://a/b/c/d;p?q#s", "g#s": "http://a/b/c/g#s", "g?y#s": "http://a/b/c/g?y#s",
         ";x": "http://a/b/c/;x", "g;x": "http://a/b/c/g;x", "g;x?y#s": "http://a/b/c/g;x?y#s", "": "http://a/b/c/d;p?q", ".": "http://a/b/c/",
         "./": "http://a/b/c/", "..": "http://a/b/", "../": "http://a/b/", "../g": "http://a/b/g", "../..": "http://a/", "../../": "http://a/",
         "../../g": "http://a/g", "../../../g": "http://a/g", "../../../../g": "http://a/g", "/./g": "http://a/g", "/../g": "http://a/g",
         "g.": "http://a/b/c/g.", ".g": "http://a/b/c/.g", "g..": "http://a/b/c/g..", "..g": "http://a/b/c/..g", "./../g": "http://a/b/g",
         "./g/.": "http://a/b/c/g/", "g/./h": "http://a/b/c/g/h", "g/../h": "http://a/b/c/h", "g;x=1/./y": "http://a/b/c/g;x=1/y",
         "g;x=1/../y": "http://a/b/c/y", "g?y/./x": "http://a/b/c/g?y/./x", "g?y/../x": "http://a/b/c/g?y/../x", "g#s/./x": "http://a/b/c/g#s/./x",
         "g#s/../x": "http://a/b/c/g#s/../x", "http:g": "http:g"}
PARTS = re.compile(r"^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?", re.S)
POOL = "aZ09-._~ %+&=/?#:@!$'()*,;\\\"é漢😀%41%e9%C3%A9%"


def text(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def data(x):
    return "()" if x is None else text(x) if isinstance(x, str) else "(%s)" % " ".join(map(data, x))


def split(reference):
    m = PARTS.match(reference)
    scheme = m[2] if m[2] is not None and re.fullmatch("[A-Za-z][A-Za-z0-9+.-]*", m[2]) else None
    if m[2] is not None and scheme is None:
        m = re.match(r"^()()(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?", reference, re.S)
    return "(Uri %s)" % " ".join(map(data, (scheme, m[4], m[5], m[7], m[9])))


def cases():
    rnd = random.Random(20261204)
    texts = ["", " ", "a b+c", "é"] + ["".join(rnd.choice(POOL) for _ in range(rnd.randrange(1, 24))) for _ in range(250)]
    texts = [s for s in texts if unquote(s).isprintable()]  # each answer is read as one line
    for s in texts:
        yield "(uri:encode %s)" % text(s), text(quote(s, safe=""))
        yield "(uri:decode %s)" % text(s), text(unquote(s))
        yield "(str:percent-encode %s %s)" % (text(s), text("/:é")), text(quote(s, safe="/:"))
        yield "(uri:split %s)" % text(s), split(s)
        yield "(uri:text (uri:split %s))" % text(s), text(s)
        yield "(uri:parse-form %s)" % text(s), data(parse_qsl(s, keep_blank_values=True))
    for k in range(0, 240, 4):
        pairs = [(texts[k + i], texts[k + i + 1]) for i in range(0, 4, 2)]
        yield "(uri:form %s)" % data(pairs), text(urlencode(pairs))
    for reference, target in JOINS.items():
        yield "(uri:join %s %s)" % (text(BASE), text(reference)), text(target)


def main():
    binary, checks, failures = sys.argv[1], list(cases()), []
    program = "!(import! &self (library uri))\n!(import! &self (library str))\n" + "".join("!(println! (RESULT %s))\n" % call for call, _ in checks)
    dialects = languages(binary)
    for dialect in dialects:
        source = ("(scope:profile lexical-fresh per-call reference)\n" if dialect == "prime" else "") + program
        command = [binary, "--lang", dialect] + (["--profile", "extended"] if dialect == "petta" else [])
        run = subprocess.run(command + ["--quiet", "/dev/stdin"], input=source, capture_output=True, text=True, timeout=600)
        answers = [line[8:-1] for line in run.stdout.split("\n") if line.startswith("(RESULT ")]
        if len(answers) != len(checks):
            raise SystemExit("%s: %d answers of %d: %s" % (dialect, len(answers), len(checks), run.stderr[-800:]))
        failures += ["%s %s: %s, not %s" % (dialect, call, got, want) for (call, want), got in zip(checks, answers) if got != want]
    print("\n".join(failures[:20]))
    print("uri: %d checks, %d failures" % (len(dialects) * len(checks), len(failures)))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
