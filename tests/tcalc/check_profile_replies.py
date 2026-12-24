#!/usr/bin/env python3
"""Compare the ordered payload written in a profile with its emitted proof."""

import argparse
import json
from pathlib import Path
import re
from subprocess import run

from check_authored_judgments import compile_theory
from guest_derivations import execute


def read_tree(text):
    """The data sublanguage contains only a quoted label and ordered children."""
    decoder = json.JSONDecoder()

    def node(rest):
        word, end = decoder.raw_decode(rest)
        assert isinstance(word, str)
        tail = rest[end:].lstrip()
        fields = [json.dumps(word, ensure_ascii=False)]
        if tail.startswith("("):
            tail = tail[1:].lstrip()
            while not tail.startswith(")"):
                child, tail = node(tail)
                fields.append(child)
                if tail.startswith(")"):
                    break
                assert tail.startswith(","), tail[:80]
                tail = tail[1:].lstrip()
            tail = tail[1:].lstrip()
        return "(" + " ".join(fields) + ")", tail

    term, tail = node(text.lstrip())
    assert tail.startswith(";"), tail[:100]
    return term


def cases(modules):
    for source in sorted((modules / "readers").rglob("*.module")):
        text = source.read_text()
        for family, theory in [("Token", "Tokens"), ("Scope", "Scopes")]:
            key = family + "Profile"
            found = re.search(rf"^\s*Return{key}\s*:\s*\(Get{key}\)\s*~>", text, re.M)
            if found:
                yield source, theory, key, read_tree(text[found.end():])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("binary", "modules", "work"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    lib = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"
    data = list(cases(args.modules.resolve()))
    assert len(data) >= 8, "missing lexical or scope profile"
    programs = [args.work.resolve() / f"{s.stem}-{t}.tcalc" for s, t, _, _ in data]
    driver = args.work / "profiles.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(lib))})\n' +
                      "\n".join(compile_theory(s, t, program)
                                for (s, t, _, _), program in zip(data, programs, strict=True)) + "\n")
    output = run([args.binary, "--lang", "petta", driver], capture_output=True,
                 text=True, check=True).stdout.splitlines()
    assert output[0] == "true"
    for (s, t, key, rhs), program, verdict in zip(data, programs, output[1:], strict=True):
        assert verdict == f'(compiled "{t}" 1 0)', (s.name, verdict)
        query = f'(prove "{key}Data" ("Get{key}") ~> {rhs})'
        witness, result = execute(args.binary, program.read_text(), query, 2000000)
        assert result.startswith("(proof proved ") and f'rewrite "Return{key}"' in witness
        replay = query[:-1] + " " + witness + ")"
        checked, = execute(args.binary, program.read_text(), replay, 2000000)
        assert checked.startswith("(proof checked "), checked
        forged = replay.replace(f'rewrite "Return{key}"', 'rewrite "Other"')
        invalid, = execute(args.binary, program.read_text(), forged, 2000000)
        assert invalid.startswith("(proof invalid-witness "), invalid
        print(s.name, t, "agreed and replayed")


if __name__ == "__main__":
    main()
