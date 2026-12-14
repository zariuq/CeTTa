#!/usr/bin/env python3
"""Caller-specific binder display across shared proofs, steps, collections, and scopes."""

import re
import sys

from check_displayed_values import COMMON, JUDGMENTS, REWRITES, line_with, run_lines

JOIN = '(result-sort "Join" "T")\n(congruence "Join" 0 "T")\n(congruence "Join" 1 "T")\n'
BASE = COMMON + JOIN
UNWRAP = BASE + '(rewrite "Unwrap" (at "T" ("Wrap" $p) ~> $p))\n'
SWAP_J = '(mode swap (in $p) (out $q) (sorts "T" "T"))\n(infer Swap --- (swap ("Pair" $a $b) ("Pair" $b $a)))\n'

P_AB = '("Pair" ("Abs" (a. a)) ("Abs" (b. b)))'
P_BA = '("Pair" ("Abs" (b. b)) ("Abs" (a. a)))'
P_CD = '("Pair" ("Abs" (c. c)) ("Abs" (d. d)))'
P_DC = '("Pair" ("Abs" (d. d)) ("Abs" (c. c)))'
P_EF = '("Pair" ("Abs" (e. e)) ("Abs" (f. f)))'
P_FE = '("Pair" ("Abs" (f. f)) ("Abs" (e. e)))'
P_GH = '("Pair" ("Abs" (g. g)) ("Abs" (h. h)))'
P_HG = '("Pair" ("Abs" (h. h)) ("Abs" (g. g)))'
P_CAN = '("Pair" ("Abs" (lam ^0)) ("Abs" (lam ^0)))'

NAME = r"([A-Za-z_][A-Za-z0-9_]*)"


def under_pair_pattern(first, second, group=1):
    return (
        rf'\("Abs" \({NAME}\. \("Pair" '
        rf'\("Abs" \({second}\. \("Pair" \{group} {second}\)\)\) '
        rf'\("Abs" \({first}\. \("Pair" \{group} {first}\)\)\)\)\)\)'
    )


def main(binary):
    total = 0
    failures = []

    def expect(name, actual, expected):
        nonlocal total
        total += 1
        if actual != expected:
            failures.append((name, expected, actual))

    def expect_match(name, actual, pattern, forbidden_groups=()):
        nonlocal total
        total += 1
        m = re.fullmatch(pattern, actual)
        if not m or any(m.group(i) in bad for i, bad in forbidden_groups):
            failures.append((name, f"match {pattern}", actual))

    def check_replay(name, program, deriv, expected_claim):
        out = run_lines(binary, program + f"(read-judgment {deriv})\n")
        expect(f"{name}/replay", out, [f"(judgment-proof checked {expected_claim})"])

    # 1. step + step on two alpha-equivalent occurrences with distinct labels.
    prog = REWRITES + JOIN + (
        '(rewrite "JoinStep" (at "T" ("Join" $e1 $e2) ~> ("Done" $r1 $r2)\n'
        '  (when (step "T" $e1 $r1) (step "T" $e2 $r2))))\n'
    )
    src = f'("Join" ("Wrap" {P_AB}) ("Wrap" {P_CD}))'
    dst = f'("Done" {P_BA} {P_DC})'
    out = run_lines(binary, prog + src + "\n")
    expect("step+step/state", line_with(out, "(outcome "), f"(outcome {dst})")
    out = run_lines(binary, prog + f'(successors "T" {src})\n')
    succ = line_with(out, "(successor ")
    head, witness = succ.split(" (witness ", 1)
    expect("step+step/successor", head, f"(successor {dst}")
    witness = "(witness " + witness[:-1]
    out = run_lines(binary, prog + f'(read-proof "T" {src} ~> {dst} {witness})\n')
    expect("step+step/replay-status", line_with(out, "(proof ").startswith("(proof checked "), True)
    expect("step+step/replay-reading", line_with(out, "(proof-reading "),
           f"(proof-reading {src} {dst} {witness})")

    # 2. Composed step -> relation called twice on distinct labels.
    prog = UNWRAP + SWAP_J + (
        '(rewrite "StepRel2" (at "T" ("Join" $e1 $e2) ~> ("Done" $r1 $r2)\n'
        '  (when (step "T" $e1 $m1) (relation "swap" (sorts "T" "T") $m1 $r1)\n'
        '        (step "T" $e2 $m2) (relation "swap" (sorts "T" "T") $m2 $r2))))\n'
    )
    out = run_lines(binary, prog + src + "\n")
    expect("step+rel/state", line_with(out, "(outcome "), f"(outcome {dst})")
    out = run_lines(binary, prog + f'(successors "T" {src})\n')
    succ = line_with(out, "(successor ")
    head, deriv_part = succ.split(" (derivation ", 1)
    expect("step+rel/successor", head, f"(successor {dst}")
    expect("step+rel/shared-parents", "(parents 1 1)" in deriv_part, True)
    expect("step+rel/canonical-deriv", f'("Done" {P_CAN} {P_CAN})' in deriv_part, True)

    # 3. Computed (observe ~>) step judgment composed with swap (single and paired).
    prog = UNWRAP + SWAP_J + (
        '(mode obsStep (in $x) (out $y) (sorts "T" "T") (observe ~>))\n'
        '(mode pipe (in $e) (out $r) (sorts "T" "T"))\n'
        '(mode pipe2 (in $e1 $e2) (out $r) (sorts "T" "T" "T"))\n'
        '(infer Pipe (obsStep $e $mid) (swap $mid $r) --- (pipe $e $r))\n'
        '(infer Pipe2 (pipe $e1 $r1) (pipe $e2 $r2) --- (pipe2 $e1 $e2 ("Done" $r1 $r2)))\n'
    )
    obs_proof = f'(prove "T" ("Wrap" {P_CAN}) ~> {P_CAN} (witness (rewrite "Unwrap" (at) {P_CAN})))'
    out = run_lines(binary, prog + f'(query pipe ("Wrap" {P_AB}))\n')
    expect("observe-step/single-full", out, [
        f"(answer pipe (arguments {P_BA}) (evidence 3))",
        f"(evidence 1 obsStep (parents) (proof {obs_proof}))",
        "(evidence 2 Swap (parents))",
        "(evidence 3 Pipe (parents 1 2))",
        "(queried pipe answered)",
    ])
    out = run_lines(binary, prog + f'(derive pipe2 ("Wrap" {P_AB}) ("Wrap" {P_CD}))\n')
    expect("observe-step/pair-answer", line_with(out, "(answer "), f"(answer pipe2 (arguments {dst}) (evidence 4))")
    expect("observe-step/pair-sharing", "(evidence 4 Pipe2 (parents 3 3))" in out, True)
    check_replay("observe-step/pair", prog, line_with(out, "(derivation "),
                 f'(pipe2 (arguments ("Wrap" {P_CAN}) ("Wrap" {P_CAN})) (arguments ("Done" {P_CAN} {P_CAN})))')

    # 4. each -> premise -> each (middle premise must not be skipped by second each).
    prog = BASE + '(signature (carrier args Many))\n' + SWAP_J + (
        '(mode between (in $xs $y $zs) (out $r))\n'
        '(infer Between (each $m $xs (swap $m $t1) :carrier Many) (swap $y $r)\n'
        '               (each $n $zs (swap $n $t2) :carrier Many) --- (between $xs $y $zs $r))\n'
    )
    out = run_lines(binary, prog + f"(query between (Many {P_AB}) {P_CD} (Many {P_EF}))\n")
    expect("each-premise-each/full", out, [
        f"(answer between (arguments {P_DC}) (evidence 2))",
        "(evidence 1 Swap (parents))",
        "(evidence 2 Between (parents 1 1 1))",
        "(queried between answered)",
    ])
    out = run_lines(binary, prog + f"(derive between (Many {P_AB}) {P_CD} (Many {P_EF}))\n")
    check_replay("each-premise-each", prog, line_with(out, "(derivation "),
                 f"(between (arguments (Many {P_CAN}) {P_CAN} (Many {P_CAN})) (arguments {P_CAN}))")

    # 5. Collection member read (read $m :in $xs :carrier Many) + swap.
    prog = BASE + '(signature (carrier args Many))\n' + SWAP_J + (
        '(mode pick (in $xs) (out $r))\n'
        '(infer Pick (read $m :in $xs :carrier Many) (swap $m $r) --- (pick $xs $r))\n'
    )
    out = run_lines(binary, prog + f"(query pick (Many {P_AB}))\n")
    expect("member-read/full", out, [
        f"(answer pick (arguments {P_BA}) (evidence 2))",
        "(evidence 1 Swap (parents))",
        f"(evidence 2 Pick (parents 1) (member-read 0 0 (Many {P_CAN}) {P_CAN}))",
        "(queried pick answered)",
    ])
    out = run_lines(binary, prog + f"(derive pick (Many {P_AB}))\n")
    check_replay("member-read", prog, line_with(out, "(derivation "),
                 f"(pick (arguments (Many {P_CAN})) (arguments {P_CAN}))")

    # 6. Store read ((read ("Wrap" $p))) + swap.
    prog = BASE + SWAP_J + (
        '(mode fromStore (in) (out $q) (sorts "T"))\n'
        '(infer ReadSwap (read ("Wrap" $p)) (swap $p $q) --- (fromStore $q))\n'
        f'("Wrap" {P_AB})\n'
    )
    out = run_lines(binary, prog + "(query fromStore)\n")
    expect("store-read/full", out, [
        f"(answer fromStore (arguments {P_BA}) (evidence 2))",
        "(evidence 1 Swap (parents))",
        "(evidence 2 ReadSwap (parents 1))",
        "(queried fromStore answered)",
    ])
    out = run_lines(binary, prog + "(derive fromStore)\n")
    check_replay("store-read", prog, line_with(out, "(derivation "),
                 f"(fromStore arguments (arguments {P_CAN}))")

    # 7. Assumed answer via with (single and paired shared proof).
    prog = BASE + (
        '(mode hold (in $k) (out $v) (sorts "T" "T"))\n'
        '(family hold hold)\n'
        '(mode echo (in $p) (out $q) (sorts "T" "T"))\n'
        '(mode pairEcho (in $p1 $p2) (out $r) (sorts "T" "T" "T"))\n'
        '(infer Echo (fresh ($x "T") (with (hold $x $p) (hold $x $q))) --- (echo $p $q))\n'
        '(infer PairEcho (echo $p1 $q1) (echo $p2 $q2) --- (pairEcho $p1 $p2 ("Done" $q1 $q2)))\n'
    )
    out = run_lines(binary, prog + f"(query echo {P_AB})\n")
    expect("assumed/single-full", out, [
        f"(answer echo (arguments {P_AB}) (evidence 2))",
        "(evidence 1 assumption (parents))",
        "(evidence 2 Echo (parents 1))",
        "(queried echo answered)",
    ])
    out = run_lines(binary, prog + f"(derive pairEcho {P_AB} {P_CD})\n")
    expect("assumed/pair-answer", line_with(out, "(answer "),
           f'(answer pairEcho (arguments ("Done" {P_AB} {P_CD})) (evidence 3))')
    expect("assumed/pair-sharing", "(evidence 3 PairEcho (parents 2 2))" in out, True)
    check_replay("assumed/pair", prog, line_with(out, "(derivation "),
                 f'(pairEcho (arguments {P_CAN} {P_CAN}) (arguments ("Done" {P_CAN} {P_CAN})))')

    # 8. fresh + underSwap called twice (outer lambda may use rule/source/fresh label; inner b,a & d,c required).
    under_base = BASE + SWAP_J + (
        '(mode ok (in $x) (sorts "T"))\n'
        '(family ok ok)\n'
        '(mode underSwap (in $f) (out $g) (sorts "T" "T"))\n'
        '(infer UnderSwap (fresh ($x "T") (with (ok $x) (swap (@apply $f $x) (@apply $g $x))))\n'
        '  --- (underSwap ("Abs" (u. (@apply $f u))) ("Abs" (u. (@apply $g u)))))\n'
    )
    prog = under_base + (
        '(mode underSwap2 (in $f1 $f2) (out $r) (sorts "T" "T" "T"))\n'
        '(infer UnderSwap2 (underSwap $f1 $g1) (underSwap $f2 $g2) --- (underSwap2 $f1 $f2 ("Done" $g1 $g2)))\n'
    )
    f_ab = '("Abs" (k. ("Pair" ("Abs" (a. ("Pair" k a))) ("Abs" (b. ("Pair" k b))))))'
    f_cd = '("Abs" (m. ("Pair" ("Abs" (c. ("Pair" m c))) ("Abs" (d. ("Pair" m d))))))'
    f_can = '("Abs" (lam ("Pair" ("Abs" (lam ("Pair" ^1 ^0))) ("Abs" (lam ("Pair" ^1 ^0))))))'
    out = run_lines(binary, prog + f"(derive underSwap2 {f_ab} {f_cd})\n")
    expect_match(
        "fresh-underSwap/pair-answer",
        line_with(out, "(answer "),
        rf'\(answer underSwap2 \(arguments \("Done" {under_pair_pattern("a", "b", 1)} {under_pair_pattern("c", "d", 2)}\)\) \(evidence 3\)\)',
        forbidden_groups=((1, {"a", "b"}), (2, {"c", "d"})),
    )
    expect("fresh-underSwap/sharing", "(evidence 3 UnderSwap2 (parents 2 2))" in out, True)
    check_replay("fresh-underSwap", prog, line_with(out, "(derivation "),
                 f'(underSwap2 (arguments {f_can} {f_can}) (arguments ("Done" {f_can} {f_can})))')

    # 9. fresh + underSwap mixed with pure inference shared Swap proof in one rule.
    prog = under_base + (
        '(mode mixed (in $f1 $p1 $f2 $p2) (out $r) (sorts "T" "T" "T" "T" "T"))\n'
        '(infer Mixed (underSwap $f1 $g1) (swap $p1 $q1) (underSwap $f2 $g2) (swap $p2 $q2)\n'
        '  --- (mixed $f1 $p1 $f2 $p2 ("Done" ("Pair" $g1 $q1) ("Pair" $g2 $q2))))\n'
    )
    out = run_lines(binary, prog + f"(derive mixed {f_ab} {P_EF} {f_cd} {P_GH})\n")
    expect_match(
        "mixed-underSwap-and-pure/answer",
        line_with(out, "(answer "),
        (rf'\(answer mixed \(arguments \("Done" '
         rf'\("Pair" {under_pair_pattern("a", "b", 1)} {re.escape(P_FE)}\) '
         rf'\("Pair" {under_pair_pattern("c", "d", 2)} {re.escape(P_HG)}\)\)\) \(evidence 4\)\)'),
        forbidden_groups=((1, {"a", "b"}), (2, {"c", "d"})),
    )
    expect("mixed-underSwap-and-pure/sharing", "(evidence 4 Mixed (parents 2 3 2 3))" in out, True)
    check_replay("mixed-underSwap-and-pure", prog, line_with(out, "(derivation "),
                 f'(mixed (arguments {f_can} {P_CAN} {f_can} {P_CAN}) '
                 f'(arguments ("Done" ("Pair" {f_can} {P_CAN}) ("Pair" {f_can} {P_CAN}))))')

    # 10. Pure inference shared Swap proof called twice (baseline guardrail).
    prog = JUDGMENTS + JOIN + (
        '(mode both (in $p1 $p2) (out $r) (sorts "T" "T" "T"))\n'
        '(infer Both (swap $p1 $q1) (swap $p2 $q2) --- (both $p1 $p2 ("Done" $q1 $q2)))\n'
    )
    out = run_lines(binary, prog + f"(query both {P_AB} {P_CD})\n")
    expect("pure-shared-swap/full", out, [
        f"(answer both (arguments {dst}) (evidence 2))",
        "(evidence 1 Swap (parents))",
        "(evidence 2 Both (parents 1 1))",
        "(queried both answered)",
    ])
    out = run_lines(binary, prog + f"(derive both {P_AB} {P_CD})\n")
    check_replay("pure-shared-swap", prog, line_with(out, "(derivation "),
                 f'(both (arguments {P_CAN} {P_CAN}) (arguments ("Done" {P_CAN} {P_CAN})))')

    # 11. Pure inference shared Beta proof called twice (distinct labels + capture-avoiding x_1 vs y).
    prog = JUDGMENTS + JOIN + (
        '(mode eval2 (in $e1 $e2) (out $r) (sorts "T" "T" "T"))\n'
        '(infer Eval2 (eval $e1 $r1) (eval $e2 $r2) --- (eval2 $e1 $e2 ("Done" $r1 $r2)))\n'
    )
    b1 = '("App" ("Fun" (u. ("Done" u ("Abs" (w. w))))) ("Abs" (q. q)))'
    b2 = '("App" ("Fun" (v. ("Done" v ("Abs" (r. r))))) ("Abs" (s. s)))'
    out = run_lines(binary, prog + f"(query eval2 {b1} {b2})\n")
    expect("pure-shared-beta/full", out, [
        '(answer eval2 (arguments ("Done" ("Done" ("Abs" (q. q)) ("Abs" (w. w))) ("Done" ("Abs" (s. s)) ("Abs" (r. r))))) (evidence 2))',
        "(evidence 1 Eval (parents))",
        "(evidence 2 Eval2 (parents 1 1))",
        "(queried eval2 answered)",
    ])
    c1 = '("App" ("Fun" (s. ("Abs" (x. ("Pair" x s))))) x)'
    c2 = '("App" ("Fun" (t. ("Abs" (y. ("Pair" y t))))) x)'
    c_can = '("App" ("Fun" (lam ("Abs" (lam ("Pair" ^0 ^1))))) x)'
    r_can = '("Abs" (lam ("Pair" ^0 x)))'
    out = run_lines(binary, prog + f"(derive eval2 {c1} {c2})\n")
    expect("pure-shared-capture/answer", line_with(out, "(answer "),
           '(answer eval2 (arguments ("Done" ("Abs" (x_1. ("Pair" x_1 x))) ("Abs" (y. ("Pair" y x))))) (evidence 2))')
    expect("pure-shared-capture/sharing", "(evidence 2 Eval2 (parents 1 1))" in out, True)
    check_replay("pure-shared-capture", prog, line_with(out, "(derivation "),
                 f'(eval2 (arguments {c_can} {c_can}) (arguments ("Done" {r_can} {r_can})))')

    if failures:
        for name, expected, actual in failures:
            print(f"FAIL {name}:\n  expected: {expected}\n  actual:   {actual}", file=sys.stderr)
        print(f"FAILED {len(failures)}/{total} displayed-call checks ({total - len(failures)} passed).",
              file=sys.stderr)
        sys.exit(1)
    print(f"Caller-specific binder display and shared proof replay passed ({total}/{total}).")


if __name__ == "__main__":
    main(sys.argv[1])
