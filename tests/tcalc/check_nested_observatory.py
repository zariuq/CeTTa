#!/usr/bin/env python3
"""Check the same nested travel, permissions, and negative controls in both profiles."""

import argparse
from pathlib import Path
import subprocess


def east(n):
    return "(east " * n + "home" + ")" * n


def observations():
    return [
        "(low-allowance ())",
        "(still-home home)",
        "(other-law (1))",
        "(tern-at (high home))",
        "(descend (1))",
        "(again (1))",
        f"(lark-at {east(2)})",
        "(without-permission ())",
        "(with-permission (1))",
        "(spent ())",
        "(ascend (1))",
        "(ascend (1))",
        "(home home)",
        f"(wren-at {east(2)})",
        f"(pending {east(2)})",
        f"(found {east(3)})",
        "(locked ())",
        "(edit (1))",
        "(new-tide (1))",
        f"(wren-now (high {east(2)}))",
        "(home-unchanged home)",
    ]


def expertise():
    first = "(record t1 prism 4 3 (spectrum vega) ())"
    second = f"(record t3 watch 3 2 (watch deneb) {first})"
    return [
        "(first-night (1))",
        f"(balance 3 {first})",
        "(learned ((echo 99) (detail 98) (watch 3) (prism 2)))",
        "(second-night (1))",
        f"(balance 1 {second})",
        "(blocked ())",
        f"(balance 1 {second})",
        "(waiting (t4))",
        "(south (1))",
        "(balance 8 (record t2 detail 98 12 (resolved sirius) ()))",
        "(north-after ((echo 99) (detail 98) (watch 4) (prism 2)))",
        "(south-after ((echo 99) (detail 99) (watch 3) (prism 4)))",
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    source = Path(__file__).resolve().parents[2] / "examples/nested_observatory.metta"
    expected = observations()
    extra = ["!(at-root (city:up &dock lark))", "!(no-second-edit (city:edit &dock wren))"]
    expected.extend(["(at-root ())", "(no-second-edit ())"])
    for n in range(6):
        goal = east(n + 1)
        for k, kind, place in ((n, "pending", east(n)), (n + 1, "found", goal)):
            extra.append(f"!(match &dock (vessel lark $c) (city:search $c {goal} {k}))")
            expected.append(f"({kind} {place})")
    program = source.read_text() + "\n".join(extra) + "\n"
    experts = source.with_name("observatory_experts.metta").read_text()
    experts += "!(north-after (sky:scores &sky north))\n!(south-after (sky:scores &sky south))\n"
    expected += expertise()
    for profile in ("petta", "he"):
        lines = subprocess.run(
            [binary, "--lang", profile, "/dev/stdin"],
            input=program + experts, text=True, capture_output=True, check=True
        ).stdout.splitlines()
        if profile == "he":
            actual = [line[1:-1] for line in lines if line != "[()]"]
        else:
            actual = [line for line in lines if line != "true"]
        if actual != expected:
            raise AssertionError((profile, expected, actual))
        print(f"{profile}: {len(actual)} observations, including six horizon pairs.")


if __name__ == "__main__":
    main()
