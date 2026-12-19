#!/usr/bin/env python3
"""The transform store-effect fixture answers as expected on every route."""

import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PROGRAM = os.path.join(ROOT, "tests", "petta", "transform_store_effects.metta")
EXPECTED = os.path.join(ROOT, "tests", "petta", "transform_store_effects.expected")
ROUTES = ("", "CETTA_PETTA_SEARCH_MACHINE=1",
          "CETTA_PREPARED_PURE_REFERENCE=1",
          "CETTA_OPEN_EQUATIONS_REFERENCE=1",
          "CETTA_OPEN_EQUATIONS_REFERENCE=1 CETTA_PREPARED_PURE_REFERENCE=1")


def check(binary, route):
    env = dict(os.environ)
    env.update(item.split("=", 1) for item in route.split())
    proc = subprocess.run(
        [binary, "--lang", "petta", PROGRAM],
        cwd=ROOT, env=env, capture_output=True, text=True, timeout=120)
    with open(EXPECTED) as stream:
        expected = stream.read()
    if proc.returncode != 0 or proc.stdout != expected:
        raise AssertionError(
            f"answers differ [{route or 'default'}]: {proc.stdout!r}; {proc.stderr!r}")


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: check_transform_store_effect_stats.py CETTA_BINARY")
    for route in ROUTES:
        check(sys.argv[1], route)
        print(f"PASS: transform store effects [{route or 'default'}]")


if __name__ == "__main__":
    main()
