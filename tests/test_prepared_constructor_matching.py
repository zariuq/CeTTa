"""Check constructor unification and captured branch bindings across workers."""

import argparse
from pathlib import Path

from test_prepared_held_syntax import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--without-prolog", action="store_true",
                        help="the binary has no Prolog bridge, so what the bridge would add stays data")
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
        for profile in (None, "extended"):
            # The extended profile has the bridge's functions as its own.
            answers = source.with_suffix(".expected")
            inert = source.with_suffix(".disabled.expected")
            if args.without_prolog and not profile and inert.exists():
                answers = inert
            expected = answers.read_text().rstrip()
            for route, flags in routes:
                actual = run(binary, source, profile, flags)
                assert actual.rstrip() == expected, (name, profile, route, expected, actual)
                checks += 1
    print(f"PASS: constructor matches preserve captures, failure, aliases and effects ({checks} cases)")


if __name__ == "__main__":
    main()
