"""Check constructor unification and captured branch bindings across workers."""

import argparse
from pathlib import Path

from test_prepared_held_syntax import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve()
    routes = [
        ("registers", {}),
        ("nodes", {"CETTA_PREPARED_PURE_CODE_REFERENCE": "1"}),
        ("canonical", {"CETTA_PREPARED_PURE_REFERENCE": "1",
                       "CETTA_OPEN_EQUATIONS_REFERENCE": "1"}),
        ("collecting", {"CETTA_GC": "1", "CETTA_GC_BUDGET_MB": "1"}),
    ]
    checks = 0
    for name in ("prepared_constructor_matching", "prepared_constructor_loop", "prepared_constructor_hosts"):
        source = Path("tests/petta") / (name + ".metta")
        expected = source.with_suffix(".expected").read_text().rstrip()
        for profile in (None, "extended"):
            for route, flags in routes:
                actual = run(binary, source, profile, flags)
                assert actual.rstrip() == expected, (name, profile, route, expected, actual)
                checks += 1
    print(f"PASS: constructor matches preserve captures, failure, aliases and effects ({checks} cases)")


if __name__ == "__main__":
    main()
