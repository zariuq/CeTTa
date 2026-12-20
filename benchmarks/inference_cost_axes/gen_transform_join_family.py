#!/usr/bin/env python3
"""Compare observation modes on a PeTTa join with open stored literals."""

import argparse


def program(pairs, mode, visits):
    lines = ["!(import! &self (library lib_transform))",
             "!(bind! &kb (new-space))", "!(bind! &out (new-space))"]
    for i in range(pairs):
        lines.append(f"!(add-atom &kb (lit {i} (pos (p a{i} b{i})) ()))")
        lines.append(f"!(add-atom &kb (lit {pairs+i} (neg (p a{i} $y)) ((pos (q {i} $y)))))")
    pattern = "(, (lit $a (pos $p) $r1) (lit $b (neg $p) $r2))"
    template = "(new res $a $b $r2)"
    call = f"(transform &kb {pattern} {template})"
    destination = f"(transform &kb {pattern} {template} &out)"
    if mode == "wrap":
        lines.append(f"(= (do-it) {destination})")
    command = {
        "match": f"!(match &kb {pattern} {template})",
        "stream": f"!{call}",
        "collect": f"!(collapse {call})",
        "count": f"!(let $xs (collapse {call}) (size-atom $xs))",
        "dest": f"!{destination}",
        "wrap": "!(do-it)",
    }[mode]
    return "\n".join(lines + [command] * visits) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("match", "stream", "collect", "count", "dest", "wrap"))
    parser.add_argument("--pairs", type=int, default=64)
    parser.add_argument("--visits", type=int, default=1)
    args = parser.parse_args()
    if min(args.pairs, args.visits) < 0:
        parser.error("pairs and visits must be nonnegative")
    print(program(args.pairs, args.mode, args.visits), end="")


if __name__ == "__main__":
    main()
