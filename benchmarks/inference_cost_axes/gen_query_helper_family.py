#!/usr/bin/env python3
"""Generate field tests over a named Space. The return form uses HE syntax."""

import argparse

BODIES = {
    "inline": "> $x 2",
    "helper": "> $x 2",
    "let": "let $y $x (> $y 2)",
    "let-star": "let* (($y $x) ($z 2)) (> $y $z)",
    "nested": "threshold $x",
    "wrapped": "> $x 2",
    "return": "function (return (> $x 2))",
    "split": "let* ((($h $t) (decons-atom (2 7))) ($limit $h)) (> $x $limit)",
    "pattern": "let ($head $tail) (decons-atom (3 4)) (> $x 2)",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shape", choices=BODIES)
    parser.add_argument("--rows", type=int, default=8)
    parser.add_argument("--visits", type=int, default=1)
    parser.add_argument("--unused", type=int, default=0,
                        help="additional declared helpers whose bodies are never entered")
    parser.add_argument("--edits", choices=("row", "unrelated", "wildcard", "equation"),
                        help="alternate insertion and withdrawal between visits")
    args = parser.parse_args()
    if min(args.rows, args.visits, args.unused) < 0:
        parser.error("rows, visits and unused must be nonnegative")
    for i in range(args.unused):
        print(f"(= (extra-{i} $x) (if (> $x 2) True False))")
    print("!(bind! &rows (new-space))")
    for x in range(1, args.rows + 1):
        print(f"!(add-atom &rows (col {x}))")
    guard = "(> $v 2)"
    if args.shape != "inline":
        if args.shape == "nested":
            print("(= (threshold $x) (> $x 2))")
        print(f"(= (eligible $x) ({BODIES[args.shape]}))")
        guard = "(eligible $v)"
        if args.shape == "wrapped":
            guard = f"(== {guard} True)"
    print(f"(= (visit) (match &rows (col $v) (case {guard} ((True (+ $v 1))))))")
    edits = {
        "row": f"&rows (col {args.rows + 3})",
        "unrelated": "&rows (other $x)",
        "wildcard": f"&rows ($relation {args.rows + 3})",
        "equation": "&self (= (visit) -1)",
    }
    for i in range(args.visits):
        if i and args.edits:
            operation = "add-atom" if i % 2 else "remove-atom"
            print(f"!({operation} {edits[args.edits]})")
        print("!(visit)")


if __name__ == "__main__":
    main()
