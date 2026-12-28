"""A pure binding followed by a use must agree with direct substitution.

Check a single observation at a time. In particular a variable whose value
is () has a value, distinct from an absent binding or an empty result.
"""
import os
from pathlib import Path
import subprocess
import sys


def cases():
    bindings = [
        ("(let (cs $raw) (cs ()) BODY)", "()"),
        ("(let $raw () BODY)", "()"),
        ("(let* ((($h $t) (decons-atom (2 7))) ($raw $h)) BODY)", "2"),
        ("(let ($raw $t) (decons-atom (2 7)) BODY)", "2"),
        ("(let $raw 2 BODY)", "2"),
    ]
    uses = ["$raw", "(saved $raw)", "(f $raw)", "(let $p (f $raw) (v $p))",
            "(let (cs $p) (f $raw) (v $p))", "(let $p $raw (> 3 $p))",
            "(if (f $raw) ok bad)", "(let $p (f $raw) $p)"]
    functions = ["(= (f $v) (cs $v))", "(= (f $v) (== $v ()))", "(= (f $v) (> 3 $v))",
                 "(: f (-> Atom Bool)) (= (f $v) (=alpha $v ()))"]
    for fn in functions:
        for binding, value in bindings:
            for use in uses:
                if fn != functions[0] and "(f" not in use:
                    continue
                for template in ("! BODY", "(= (g) BODY) !(g)"):
                    prefix = fn + " " if "(f" in use else ""
                    direct = use.replace("$raw", value)
                    yield (prefix + template.replace("BODY", direct),
                           prefix + template.replace("BODY", binding.replace("BODY", use)))


def main(binary):
    bad = []
    count = 0
    for shared, reference in [("0", "1"), ("1", "0")]:
        env = dict(os.environ, CETTA_HE_SHARED_EXECUTION=shared, CETTA_OPEN_EQUATIONS_REFERENCE=reference)

        def evaluate(source):
            result = subprocess.run([binary, "--lang", "he", "-e", source], env=env,
                                    capture_output=True, timeout=30, check=True)
            return result.stdout, result.stderr

        for direct, program in cases():
            expected = evaluate(direct)
            actual = evaluate(program)
            if actual != expected:
                bad.append((shared, program, expected, actual))
            count += 1
    if bad:
        for shared, expr, expected, actual in bad[:6]:
            print(f"shared {shared}  {expr}\nexpected {expected!r}, got {actual!r}", file=sys.stderr)
        raise SystemExit(f"FAIL: {len(bad)} of {count} pure binding observations disagreed")
    print(f"PASS: {count} pure bindings agree with independent substitution in HE")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
