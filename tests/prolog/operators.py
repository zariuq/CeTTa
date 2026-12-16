"""Check ISO 6.3.4 by enumerating grammar trees for short token sequences.

This works from all possible root operators inward. The native reader
works from left to right with a precedence limit.
"""

from functools import lru_cache
from itertools import islice, product
from pathlib import Path
import subprocess
import sys


def check(exe, operators, limit):
    source = (
        "".join(f":- op({p},{spec},{name}).\n" for name, spec, p in operators)
        + """
        loop :- catch(read(T),error(syntax_error(_),_),T=invalid),
                (T==end_of_file -> halt ; write_canonical(T),nl,loop).
    """
    )
    alphabet = sorted({"a"} | {name for name, _, _ in operators})

    @lru_cache(maxsize=16384)
    def trees(tokens):
        # Each tree has its canonical spelling, priority and lterm status.
        # An operator used alone as an atom cannot be an immediate operand.
        if len(tokens) == 1:
            return [(tokens[0], 0 if tokens[0] == "a" else 1201, True)]
        results = []
        for i, token in enumerate(tokens):
            for name, spec, priority in operators:
                if token != name:
                    continue
                if spec.startswith("f") != (i == 0) or spec.endswith("f") != (i == len(tokens) - 1):
                    continue
                args = []
                if i:
                    args.append(
                        [
                            s
                            for s, p, left in trees(tokens[:i])
                            if p < priority or (p == priority and spec[0] == "y" and left)
                        ]
                    )
                if i + 1 < len(tokens):
                    args.append(
                        [
                            s
                            for s, p, _ in trees(tokens[i + 1 :])
                            if p < priority or (p == priority and spec[-1] == "y")
                        ]
                    )
                for children in product(*args):
                    term = f"{name}({','.join(children)})"
                    results.append((term, priority, spec[-1] != "y"))
        return results

    valid = total = 0
    for length in range(1, limit + 1):
        inputs = product(alphabet, repeat=length)
        while chunk := list(islice(inputs, 8192)):
            data = "".join(" ".join(seq) + " .\n" for seq in chunk)
            result = subprocess.run(
                [
                    exe,
                    "--lang",
                    "prolog",
                    "--profile",
                    "iso-strict",
                    "--query",
                    "loop.",
                    "-e",
                    source,
                ],
                input=data,
                text=True,
                capture_output=True,
                timeout=30,
                check=True,
            )
            replies = result.stdout.splitlines()
            if result.stderr or len(replies) != len(chunk):
                raise AssertionError((result.stderr, len(replies), len(chunk)))
            for seq, reply in zip(chunk, replies):
                expected = {s for s, _, _ in trees(seq)}
                if (expected or {"invalid"}) != {reply}:
                    raise AssertionError((operators, seq, expected, reply))
                valid += bool(expected)
                total += 1
    trees.cache_clear()
    return valid, total


exe = Path(sys.argv[1]).resolve()
specs = ["fx", "fy", "xfx", "xfy", "yfx", "xf", "yf"]
panels = [
    check(exe, list(zip(specs, specs, priorities)), 5)
    for priorities in [
        [400] * 7,
        [300, 100, 200, 300, 200, 100, 300],
        [100, 200, 300, 100, 200, 300, 100],
    ]
]
panels.append(
    check(
        exe,
        [
            ("p", "fy", 200),
            ("p", "yfx", 500),
            ("m", "fx", 200),
            ("m", "xfy", 200),
            ("t", "fy", 400),
            ("t", "yf", 300),
            ("b", "xf", 400),
        ],
        6,
    )
)
accepted, total = map(sum, zip(*panels))
print(f"PASS: {accepted} operator trees, {total - accepted} syntax errors")
