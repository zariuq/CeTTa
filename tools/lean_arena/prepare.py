"""Print one Arena patch for C support and the native CeTTa checker.

Run against an Arena checkout. Pass either the published CeTTa revision
and its containing branch, or --local for a directory under checkers/.
"""
import argparse
import difflib
import json
from pathlib import Path
import re
import sys


def change(filename, before, after):
    left, right = ("a/" + filename if before else "/dev/null"), "b/" + filename
    return "".join(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                                        left, right, n=3))


def proposal(arena, source):
    path = "schemas/checker.json"
    schema = (arena / path).read_text()
    langs = json.loads(schema)["properties"]["language"]["enum"]
    table = (arena / "lka.py").read_text()
    if "c" not in langs:
        marker = '"aver", "cobol"'
        row = '    "aver": ("Aver", "aver.svg"),\n'
        if schema.count(marker) != 1 or table.count(row) != 1 or '"c": ("C",' in table:
            raise ValueError("review changed Arena language registry")
        if (arena / "templates/static/lang/c.svg").exists():
            raise ValueError("review existing C logo")
        yield change(path, schema, schema.replace(marker, '"aver", "c", "cobol"'))
        yield change("lka.py", table, table.replace(row, row + '    "c": ("C", "c.svg"),\n'))
        yield change("templates/static/lang/c.svg", "", (Path(__file__).with_name("c.svg")).read_text())
    elif '"c": ("C",' not in table:
        raise ValueError("inconsistent language registry")
    path = "checkers/cetta.yaml"
    if (arena / path).exists():
        raise ValueError("CeTTa entry already exists")
    yield change(path, "", """language: c
description: |
  CeTTa checks exported Lean declarations with its native C kernel.
  This entry runs the native route with an open axiom policy. It accepts
  additional assumptions and checks the reserved standard axiom statements.
  The same build also provides staged MeTTa and Transform-based checkers.
""" + source + """build: make -j2 BUILD=core ENABLE_LIB_PROLOG=0 ENABLE_HTTP=0 LEAN_COMPILED=0
run: ./cetta --quiet --lang lean --profile open --engine native "$IN"
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arena", type=Path)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--local", metavar="SUBDIR")
    choice.add_argument("--rev", help="full CeTTa Git revision")
    parser.add_argument("--ref", help="public branch or tag containing --rev")
    args = parser.parse_args()
    if args.local:
        if args.ref or not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_.-]*", args.local):
            parser.error("use one local checker directory name without --ref")
        source = f'dir: {json.dumps(args.local)}\n'
    else:
        if not args.ref or not re.fullmatch(r"[0-9a-f]{40}", args.rev):
            parser.error("give a public --ref and a full --rev")
        source = ('url: https://github.com/zariuq/CeTTa.git\n'
                  f'ref: {json.dumps(args.ref)}\nrev: "{args.rev}"\n')
    sys.stdout.write("".join(proposal(args.arena, source)))


if __name__ == "__main__":
    main()
