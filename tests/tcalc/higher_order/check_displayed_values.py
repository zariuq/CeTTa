#!/usr/bin/env python3
"""Visible values preserve occurrence-wise binder names while machine proofs stay canonical."""

import subprocess
import sys


COMMON = """(step one)
(native-binder lam)
(result-sort x "T")
(result-sort "Abs" "T")
(congruence "Abs" 0 (Arrow "T" "T") (body "T"))
(result-sort "Pair" "T")
(congruence "Pair" 0 "T")
(congruence "Pair" 1 "T")
(result-sort "Swapped" "T")
(congruence "Swapped" 0 "T")
(congruence "Swapped" 1 "T")
(result-sort "Wrap" "T")
(congruence "Wrap" 0 "T")
(result-sort "Done" "T")
(congruence "Done" 0 "T")
(congruence "Done" 1 "T")
(result-sort "Fun" "T")
(congruence "Fun" 0 (Arrow "T" "T") (body "T"))
(result-sort "App" "T")
(congruence "App" 0 "T")
(congruence "App" 1 "T")
(result-sort "Box" "T")
(congruence "Box" 0 "T")
(result-sort "Noise" "T")
(congruence "Noise" 0 "T")
(rewrite "Sentinel" (at "T" ("Noise" ("Abs" (z. z))) ~> ("Noise" ("Abs" (z. z)))))
"""

REWRITES = COMMON + """(rewrite "Swap" (at "T" ("Wrap" ("Pair" $a $b)) ~> ("Pair" $b $a)))
(rewrite "Beta" (at "T" ("App" ("Fun" (u. (@apply $f u))) $v) ~> (@apply $f $v)))
"""

STEP_PREMISE = REWRITES + """(rewrite "Lift" (at "T" ("Box" $e) ~> $r (when (step "T" $e $r))))
"""

JUDGMENTS = COMMON + """(mode swap (in $p) (out $q) (sorts "T" "T"))
(mode swap-fresh (in $p) (out $q) (sorts "T" "T"))
(mode eval (in $e) (out $r) (sorts "T" "T"))
(infer Swap --- (swap ("Pair" $a $b) ("Pair" $b $a)))
(infer SwapFresh --- (swap-fresh ("Pair" $a $b) ("Swapped" $b $a)))
(infer Eval --- (eval ("App" ("Fun" (u. (@apply $f u))) $v) (@apply $f $v)))
(admit EmitSwap (read (go-swap $p)) (swap $p $q) --- (Out $q))
(admit EmitEval (read (go-eval $e)) (eval $e $r) --- (Out $r))
"""

REL_PREMISE = JUDGMENTS + """(rewrite "ViaSwap" (at "T" ("Wrap" $p) ~> $q (when (relation "swap" (sorts "T" "T") $p $q))))
(rewrite "ViaFresh" (at "T" ("Box" $p) ~> $q (when (relation "swap-fresh" (sorts "T" "T") $p $q))))
(rewrite "ViaEval" (at "T" ("Wrap" $e) ~> $r (when (relation "eval" (sorts "T" "T") $e $r))))
"""

CASES = [
    (
        "swap",
        '("Wrap" ("Pair" ("Abs" (a. a)) ("Abs" (b. b))))',
        '("Pair" ("Abs" (b. b)) ("Abs" (a. a)))',
        '("Wrap" ("Pair" ("Abs" (lam ^0)) ("Abs" (lam ^0))))',
        '("Pair" ("Abs" (lam ^0)) ("Abs" (lam ^0)))',
        "Swap",
        "swap",
        '("Pair" ("Abs" (a. a)) ("Abs" (b. b)))',
        '("Pair" ("Abs" (lam ^0)) ("Abs" (lam ^0)))',
        "go-swap",
    ),
    (
        "beta",
        '("App" ("Fun" (u. ("Done" u ("Abs" (w. w))))) ("Abs" (q. q)))',
        '("Done" ("Abs" (q. q)) ("Abs" (w. w)))',
        '("App" ("Fun" (lam ("Done" ^0 ("Abs" (lam ^0))))) ("Abs" (lam ^0)))',
        '("Done" ("Abs" (lam ^0)) ("Abs" (lam ^0)))',
        "Beta",
        "eval",
        '("App" ("Fun" (u. ("Done" u ("Abs" (w. w))))) ("Abs" (q. q)))',
        '("App" ("Fun" (lam ("Done" ^0 ("Abs" (lam ^0))))) ("Abs" (lam ^0)))',
        "go-eval",
    ),
    (
        "capture",
        '("App" ("Fun" (s. ("Abs" (x. ("Pair" x s))))) x)',
        '("Abs" (x_1. ("Pair" x_1 x)))',
        '("App" ("Fun" (lam ("Abs" (lam ("Pair" ^0 ^1))))) x)',
        '("Abs" (lam ("Pair" ^0 x)))',
        "Beta",
        "eval",
        '("App" ("Fun" (s. ("Abs" (x. ("Pair" x s))))) x)',
        '("App" ("Fun" (lam ("Abs" (lam ("Pair" ^0 ^1))))) x)',
        "go-eval",
    ),
]


def run_lines(binary, program):
    proc = subprocess.run([binary, "--lang", "tcalc", "/dev/stdin"], input=program,
                          text=True, capture_output=True)
    if proc.returncode != 0:
        raise AssertionError(f"cetta exited {proc.returncode}:\n{proc.stderr}\n{proc.stdout}")
    return proc.stdout.splitlines()


def line_with(lines, prefix):
    matches = [line for line in lines if line.startswith(prefix)]
    if len(matches) != 1:
        raise AssertionError(f"expected 1 line starting with {prefix!r}, got {matches!r} in:\n" + "\n".join(lines))
    return matches[0]


def main(binary):
    total = 0
    failures = []

    def expect(name, actual, expected):
        nonlocal total
        total += 1
        if actual != expected:
            failures.append((name, expected, actual))

    for tag, src, dst, canon_src, canon_dst, rw, jmode, j_in, canon_j_in, cmd in CASES:
        # 1. Baseline direct state and canonical-value.
        out = run_lines(binary, REWRITES + src + "\n")
        expect(f"state-direct/{tag}", line_with(out, "(outcome "), f"(outcome {dst})")

        out = run_lines(binary, REWRITES + f'(canonical "T" {src})\n')
        expect(f"canonical-value/{tag}", line_with(out, "(canonical-value "), f"(canonical-value {src})")

        # 2. Prove witness stays canonical; successor displays VALUE while keeping canonical witness.
        expected_witness = f'(witness (rewrite "{rw}" (at) {canon_dst}))'
        out = run_lines(binary, REWRITES + f'(prove "T" {src} ~> {dst})\n')
        witness = line_with(out, "(witness ")
        expect(f"prove-witness-canonical/{tag}", witness, expected_witness)
        expect(f"prove-status/{tag}", line_with(out, "(proof ").startswith("(proof proved "), True)

        out = run_lines(binary, REWRITES + f'(successors "T" {src})\n')
        expect(f"successor/{tag}", line_with(out, "(successor "), f"(successor {dst} {expected_witness})")

        # 3. 6-arg read-proof displays SRC and TGT while keeping canonical witness and checked status.
        out = run_lines(binary, REWRITES + f'(read-proof "T" {src} ~> {dst} {witness})\n')
        expect(f"read-proof-6arg/{tag}", line_with(out, "(proof-reading "),
               f"(proof-reading {src} {dst} {expected_witness})")
        expect(f"read-proof-6arg-status/{tag}", line_with(out, "(proof ").startswith("(proof checked "), True)

        # 4. Derivations (edge CLAIM) and 2-arg (read-proof CLAIM) stay canonical and replay checked.
        expected_claim = f'(prove "T" {canon_src} ~> {canon_dst} {expected_witness})'
        out = run_lines(binary, REWRITES + f'(derivations "T" {src})\n')
        edge = line_with(out, "(edge ")
        expect(f"derivations-edge-canonical/{tag}", edge, f"(edge {expected_claim})")
        claim = edge.removeprefix("(edge ")[:-1]
        out = run_lines(binary, REWRITES + f"(read-proof {claim})\n")
        expect(f"read-proof-2arg-canonical/{tag}", line_with(out, "(proof-reading "), f"(proof-reading {expected_claim})")
        expect(f"read-proof-2arg-status/{tag}", line_with(out, "(proof ").startswith("(proof checked "), True)

        # 5. State via (step ...) premise.
        out = run_lines(binary, STEP_PREMISE + f'("Box" {src})\n')
        expect(f"state-via-step/{tag}", line_with(out, "(outcome "), f"(outcome {dst})")

        # 6. State via (relation ...) premise (same head and fresh head for swap).
        out = run_lines(binary, REL_PREMISE + f'("Wrap" {j_in})\n')
        expect(f"state-via-relation/{tag}", line_with(out, "(outcome "), f"(outcome {dst})")
        if tag == "swap":
            out = run_lines(binary, REL_PREMISE + f'("Box" {j_in})\n')
            expect("state-via-relation/swap-fresh", line_with(out, "(outcome "),
                   '(outcome ("Swapped" ("Abs" (b. b)) ("Abs" (a. a))))')
            out = run_lines(binary, REL_PREMISE + f'(successors "T" ("Wrap" {j_in}))\n')
            succ = line_with(out, "(successor ")
            head, deriv_part = succ.split(" (derivation ", 1)
            expect("cond-successor/swap", head, f"(successor {dst}")
            expect("cond-successor-deriv-canonical/swap", f"(arguments {canon_dst})" in deriv_part, True)

        # 7. Judgments: query/derive (answer ...), canonical derivation/evidence/replay, and fire (published ...).
        expected_answer = f"(answer {jmode} (arguments {dst}) (evidence 1))"
        out = run_lines(binary, JUDGMENTS + f"(query {jmode} {j_in})\n")
        expect(f"query-answer/{tag}", line_with(out, "(answer "), expected_answer)
        expect(f"query-evidence-canonical/{tag}", line_with(out, "(evidence "), f"(evidence 1 {rw if jmode == 'swap' else 'Eval'} (parents))")

        out = run_lines(binary, JUDGMENTS + f"(derive {jmode} {j_in})\n")
        expect(f"derive-answer/{tag}", line_with(out, "(answer "), expected_answer)
        deriv = line_with(out, "(derivation ")
        expect(f"derive-derivation-canonical/{tag}", f"(arguments {canon_j_in}) (arguments {canon_dst})" in deriv, True)

        out = run_lines(binary, JUDGMENTS + f"(read-judgment {deriv})\n")
        expect(f"read-judgment-canonical/{tag}", line_with(out, "(judgment-proof "),
               f"(judgment-proof checked ({jmode} (arguments {canon_j_in}) (arguments {canon_dst})))")

        out = run_lines(binary, JUDGMENTS + f"(fire {cmd} {j_in})\n")
        expect(f"fire-published/{tag}", line_with(out, "(published "), f"(published (Out {dst}))")
        expect(f"fire-answer/{tag}", line_with(out, "(answer "),
               f"(answer {cmd} (arguments (Out {dst})) (evidence 2))")

    if failures:
        for name, expected, actual in failures:
            print(f"FAIL {name}:\n  expected: {expected}\n  actual:   {actual}", file=sys.stderr)
        print(f"FAILED {len(failures)}/{total} displayed-value checks ({total - len(failures)} passed).",
              file=sys.stderr)
        sys.exit(1)
    print(f"Displayed binder names and canonical proof replay passed ({total}/{total}).")


if __name__ == "__main__":
    main(sys.argv[1])
