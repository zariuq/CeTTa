"""Verify examples/relay/revealed_input.metta: retained conditional HO match, continuations, aliasing & controls."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/revealed_input.metta"


def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def contains(expr, target):
    if expr == target:
        return True
    return isinstance(expr, tuple) and any(contains(part, target) for part in expr)


def page_bag(page):
    check(isinstance(page, tuple) and len(page) == 3 and page[0] == S("Page")
          and isinstance(page[1], tuple) and page[2] == S("complete"), f"expected complete Page, got {page!r}")
    return Counter(page[1])


def verify_surface_contract():
    header_text, summary_text = example_parts()
    header_forms = parse_sexprs(header_text, source=f"{EXAMPLE}:header")
    summary_forms = parse_sexprs(summary_text, source=f"{EXAMPLE}:summary")

    # 1. Exact 5 HO indexed step facts (including alpha-variant duplicate Leaf/Send facts).
    exp_steps = parse_sexprs("""
      (step 1 (fn t (Leaf t))   (Send 10))
      (step 1 (fn u (Leaf u))   (Send 10))
      (step 1 (fn t (Node t t)) (Split 3))
      (step 2 (fn t (Leaf t))   (Split 7))
      (step 2 (fn t Empty)      (Abort))
    """)
    steps = [f for f in header_forms if isinstance(f, tuple) and f[:1] == (S("step"),)]
    check(steps == exp_steps, f"step facts mismatch: {steps}")

    # 2. Check HO context constructors and route-step / route-strict bodies.
    eqs = {}
    for f in header_forms:
        if isinstance(f, tuple) and len(f) == 3 and f[0] == S("=") and isinstance(f[1], tuple) and isinstance(f[1][0], S):
            name = f[1][0].text
            check(name not in eqs, f"duplicate equation {name}")
            eqs[name] = f[2]
    for mk in ("mk-leaf-l", "mk-leaf-r", "mk-node", "mk-empty", "mk-other"):
        check(mk in eqs and contains(eqs[mk], S("unify")) and contains(eqs[mk], S("ctx")), f"bad HO builder {mk}")

    ho_match, = parse_sexprs("(match &self (step $idx (fn t (ctx $F t t)) $cmd) (Row $idx (ctx $F left right) $cmd))")
    check("route-step" in eqs and contains(eqs["route-step"], ho_match)
          and contains(eqs["route-step"], S("Empty")) and contains(eqs["route-step"], S("Fallback")),
          "route-step must perform diagonal HO match with Empty Fallback arm")
    check("route-strict" in eqs and contains(eqs["route-strict"], ho_match)
          and not contains(eqs["route-strict"], S("Empty")) and not contains(eqs["route-strict"], S("Fallback")),
          "route-strict must perform same diagonal HO match without Empty Fallback arm")
    for h in ("reveal-staged", "reveal-partial"):
        check(h in eqs and contains(eqs[h], S("search")) and contains(eqs[h], S("work:refine")), f"bad helper {h}")

    check(len(summary_forms) == 10 and all(x == S("!") for x in summary_forms[::2]),
          f"expected five directives, got {len(summary_forms)} tokens")
    cont_f, alias_f, up_f = summary_forms[1], summary_forms[3], summary_forms[5]
    check(cont_f[0] == S("Continuations") and alias_f[0] == S("Aliasing") and up_f[0] == S("Upfront"),
          "unexpected summary heads")
    check(contains(cont_f, S("reveal-staged")) and contains(cont_f, S("reveal-partial"))
          and contains(cont_f, S("route-strict")) and not contains(cont_f, S("if")),
          "Continuations must directly call reveal-staged, reveal-partial, and route-strict")

    alias_entries = {e[0].text: e[1] for e in alias_f[1:] if isinstance(e, tuple) and len(e) == 2 and isinstance(e[0], S)}
    dist_call, = parse_sexprs("(search (route-step $idx $F $arg))")
    alias_call, = parse_sexprs("(search (route-step $k $F $k))")
    check(set(alias_entries) == {"DistinctFOnly", "AliasedFOnly"}
          and contains(alias_entries["DistinctFOnly"], dist_call)
          and contains(alias_entries["DistinctFOnly"], S("work:obligations"))
          and contains(alias_entries["AliasedFOnly"], alias_call)
          and not contains(alias_f, S("if")),
          "Aliasing must contrast distinct (route-step $idx $F $arg) vs aliased (route-step $k $F $k)")

    check(contains(up_f, S("route-step")) and contains(up_f, S("route-strict"))
          and contains(up_f, S("answers:values")) and not contains(up_f, S("work:refine")),
          "Upfront must evaluate pure route-step/route-strict without work:refine")


def verify_example(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 5, f"expected 5 summary rows, got {len(rows)}: {rows}")
    cont_row, alias_row, upfront_row, observation, early = rows
    expected, = parse_sexprs("""(Early
      (Survey (Now 3) (At 2 1) ((Stable False) (Changes (Now True) (At 2 False)) (Changes (Now 3) (At 2 1))))
      (Survey (Now 1) (At 2 0) ((Changes (Now False) (At 2 True)) (Stable False) (Changes (Now 1) (At 2 0))))
      (Survey (Now 2) (At 1 2) ((Stable False) (Stable True) (Stable 2)))
      Inconsistent)""")
    check(early == expected, early)
    expected, = parse_sexprs("""(Observation
       (AtMatch (After (Page () waiting) (Refined 0 0 1) (Page () complete)))
       (AtResult (After (Page () waiting) (Refined 0 0 1) (Page ((Fallback 2 (Node left right))) complete)))
       (Known (Fallback 2 (Node left right))))""")
    check(observation == expected, observation)

    wait = (S("Page"), (), S("waiting"))
    d_l = (S("Deliver"), 1, (S("Leaf"), S("left")), 15)
    d_r = (S("Deliver"), 1, (S("Leaf"), S("right")), 15)
    f_n = (S("Fork"), 1, (S("Node"), S("left"), S("right")), 15)
    f_2 = (S("Fork"), 2, (S("Leaf"), S("left")), 35)
    h_2 = (S("Halted"), 2, S("Empty"))
    fb_1 = (S("Fallback"), 1, S("Empty"))

    check(cont_row == (
        S("Continuations"),
        (S("DupLeafLeft"),  (S("Staged"), wait, (S("Refined"), 3, 0, 2), wait, (S("Refined"), 0, 2, 1), wait, (S("Refined"), 2, 0, 0), (S("Page"), (d_l, d_l), S("complete")))),
        (S("DupLeafRight"), (S("Staged"), wait, (S("Refined"), 3, 0, 2), wait, (S("Refined"), 0, 2, 1), wait, (S("Refined"), 2, 0, 0), (S("Page"), (d_r, d_r), S("complete")))),
        (S("NodeSplit"),    (S("Staged"), wait, (S("Refined"), 1, 0, 4), wait, (S("Refined"), 0, 1, 0), wait, (S("Refined"), 1, 0, 0), (S("Page"), (f_n,), S("complete")))),
        (S("Idx2Split"),    (S("Staged"), wait, (S("Refined"), 3, 0, 2), wait, (S("Refined"), 0, 1, 2), wait, (S("Refined"), 1, 0, 0), (S("Page"), (f_2,), S("complete")))),
        (S("Idx2Abort"),    (S("Partial"), wait, (S("Refined"), 1, 0, 4), (S("Page"), (h_2,), S("complete")))),
        (S("NonmatchFB"),   (S("Partial"), wait, (S("Refined"), 0, 0, 5), (S("Page"), (fb_1,), S("complete")))),
        (S("MatchStrict"),  (S("StrictMatch"), wait, (S("Refined"), 2, 0, 3), (S("Page"), (d_l, d_l), S("complete")))),
        (S("NonmatchStrict"), (S("Strict"), wait, (S("Refined"), 0, 0, 5), (S("Page"), (), S("complete")))),
    ), f"unexpected Continuations row: {cont_row}")

    check(alias_row[0] == S("Aliasing") and len(alias_row) == 3, f"bad Aliasing row: {alias_row}")
    d_tag, d_val = alias_row[1]
    a_tag, a_val = alias_row[2]
    check(d_tag == S("DistinctFOnly") and a_tag == S("AliasedFOnly"), alias_row)
    exp_obls = Counter([
        (S("Obl"), S("+"), 10, S("Deliver"), (1, (S("Leaf"), S("left")))),
        (S("Obl"), S("+"), 10, S("Deliver"), (1, (S("Leaf"), S("left")))),
        (S("Obl"), S("*"), 7, S("Fork"), (2, (S("Leaf"), S("left")))),
    ])
    check(len(d_val) == 6 and d_val[:3] == (S("Distinct"), (S("Refined"), 3, 0, 2), wait)
          and Counter(d_val[3]) == exp_obls and d_val[4] == (S("Refined"), 3, 0, 0)
          and page_bag(d_val[5]) == Counter([d_l, d_l, f_2]), f"unexpected DistinctFOnly: {d_val}")

    a_d = (S("Deliver"), 1, (S("Leaf"), S("left")), 11)
    a_f = (S("Fork"), 2, (S("Leaf"), S("left")), 14)
    check(a_val[:2] == (S("Aliased"), (S("Refined"), 3, 0, 2))
          and page_bag(a_val[2]) == Counter([a_d, a_d, a_f]), f"unexpected AliasedFOnly: {a_val}")

    # Verify exact multiset agreement between retained+refined rows and pure up-front execution.
    check(upfront_row[0] == S("Upfront") and len(upfront_row) == 10, f"bad Upfront row: {upfront_row}")
    up = dict(upfront_row[1:])
    check(Counter(up[S("DupLeafLeft")]) == Counter([d_l, d_l]), up[S("DupLeafLeft")])
    check(Counter(up[S("DupLeafRight")]) == Counter([d_r, d_r]), up[S("DupLeafRight")])
    check(Counter(up[S("NodeSplit")]) == Counter([f_n]), up[S("NodeSplit")])
    check(Counter(up[S("Idx2Split")]) == Counter([f_2]), up[S("Idx2Split")])
    check(Counter(up[S("Idx2Abort")]) == Counter([h_2]), up[S("Idx2Abort")])
    check(Counter(up[S("NonmatchFB")]) == Counter([fb_1]), up[S("NonmatchFB")])
    check(Counter(up[S("MatchStrict")]) == Counter([d_l, d_l]), up[S("MatchStrict")])
    check(up[S("NonmatchStrict")] == (), up[S("NonmatchStrict")])
    check(page_bag(up[S("AliasedFOnly")]) == page_bag(a_val[2]), (up[S("AliasedFOnly")], a_val[2]))


def verify_exhaustive_and_controls(binary):
    header = example_parts()[0]
    wait = (S("Page"), (), S("waiting"))
    empty_done = (S("Page"), (), S("complete"))
    ctors = [
        ("mk-leaf-l", (S("Leaf"), S("left"))),
        ("mk-leaf-r", (S("Leaf"), S("right"))),
        ("mk-node",   (S("Node"), S("left"), S("right"))),
        ("mk-empty",  S("Empty")),
        ("mk-other",  (S("Other"), S("left"), S("right"))),
    ]

    # 1. Exhaustive 2 x 5 matrix: check exact receipts, partial-input completion vs waiting,
    #    arg-first queueing, joint refinement, upfront route-step, AND upfront route-strict!
    queries = []
    specs = []
    for idx, (mk, obs) in product((1, 2), ctors):
        if idx == 1 and mk in ("mk-leaf-l", "mk-leaf-r"):
            bag, needs_arg, strict_bag = Counter([(S("Deliver"), 1, obs, 15)] * 2), 2, Counter([(S("Deliver"), 1, obs, 15)] * 2)
        elif idx == 1 and mk == "mk-node":
            bag, needs_arg, strict_bag = Counter([(S("Fork"), 1, obs, 15)]), 1, Counter([(S("Fork"), 1, obs, 15)])
        elif idx == 2 and mk in ("mk-leaf-l", "mk-leaf-r"):
            bag, needs_arg, strict_bag = Counter([(S("Fork"), 2, obs, 35)]), 1, Counter([(S("Fork"), 2, obs, 35)])
        elif idx == 2 and mk == "mk-empty":
            bag, needs_arg, strict_bag = Counter([(S("Halted"), 2, obs)]), 0, Counter([(S("Halted"), 2, obs)])
        else:
            bag, needs_arg, strict_bag = Counter([(S("Fallback"), idx, obs)]), 0, Counter()
        specs.append(((idx, mk), bag, needs_arg, strict_bag))
        queries.append(f"""!(let* (($p ({mk}))
          ($h1 (search (route-step $idx $F $arg))) ($_1 (take $h1 10))
          ($_a (work:refine $h1 (quote (($idx {idx}))))) ($_b (take $h1 10))
          ($_c (work:refine $h1 (quote (($F $p))))) ($p1a (take $h1 10))
          ($rd (work:refine $h1 (quote (($arg 5))))) ($p1b (take $h1 10))
          ($h2 (search (route-step $idx $F $arg))) ($_2 (take $h2 10))
          ($re (work:refine $h2 (quote (($arg 5))))) ($wf (take $h2 10))
          ($_g (work:refine $h2 (quote (($idx {idx}) ($F $p))))) ($p2 (take $h2 10))
          ($h3 (search (route-step $idx $F $arg))) ($_3 (take $h3 10))
          ($_h (work:refine $h3 (quote (($idx {idx}) ($F $p) ($arg 5))))) ($p3 (take $h3 10))
          ($up (answers:values (collapse (route-step {idx} $p 5))))
          ($su (answers:values (collapse (route-strict {idx} $p 5)))))
        (Row $p1a $rd $p1b $re $wf $p2 $p3 $up $su))""")

    out_rows = [parse_row(r) for r in run(binary, header + "\n" + "\n".join(queries))]
    check(len(out_rows) == len(specs), f"expected {len(specs)} matrix rows, got {len(out_rows)}")
    for ((idx, mk), exp_bag, needs_arg, exp_strict), row in zip(specs, out_rows):
        check(isinstance(row, tuple) and len(row) == 10 and row[0] == S("Row"), f"bad matrix row: {row}")
        p1a, rd, p1b, re_rec, wf, p2, p3, up, su = row[1:]
        check(re_rec == (S("Refined"), 0, 5, 0) and wf == wait, f"bad arg-first queue for ({idx}, {mk}): {re_rec} {wf}")
        if needs_arg:
            check(p1a == wait and rd == (S("Refined"), needs_arg, 0, 0),
                  f"({idx}, {mk}) must wait for $arg: p1a={p1a} rd={rd}")
            staged_bag = page_bag(p1b)
        else:
            check(rd == S("not-waiting") and p1b == empty_done,
                  f"({idx}, {mk}) must complete without $arg: p1a={p1a} rd={rd} p1b={p1b}")
            staged_bag = page_bag(p1a)
        check(staged_bag == page_bag(p2) == page_bag(p3) == Counter(up) == exp_bag,
              f"route-step mismatch for ({idx}, {mk}): staged={staged_bag} p2={p2} p3={p3} up={up} exp={exp_bag}")
        check(Counter(su) == exp_strict, f"route-strict mismatch for ({idx}, {mk}): got={su} exp={exp_strict}")

    # 2. Operational controls: invalid/duplicate/outside-scope atomicity, aliased open-$k nonmatch &
    #    other aliased constructors, plus unrelated vs conflicting revalidation.
    controls = header + """
!(let* (($p (mk-empty)) ($po (mk-other)) ($pn (mk-node))
        ($h1 (search (route-step $idx $F $arg))) ($_1 (take $h1 10))
        ($inv1 (work:refine $h1 (quote ())))
        ($inv2 (work:refine $h1 (quote (($idx $open)))))
        ($dup (work:refine $h1 (quote (($idx 2) ($idx 1)))))
        ($out (work:refine $h1 (quote (($idx 2) ($unknown 9)))))
        ($ok1 (work:refine $h1 (quote (($idx 2) ($F $p)))))
        ($w1 (take $h1 10))
        ($ha (search (route-step $k $F $k))) ($_a (take $ha 10))
        ($ra (work:refine $ha (quote (($F $po))))) ($wa (take $ha 10))
        ($has (search (route-strict $k $F $k))) ($_as (take $has 10))
        ($ras (work:refine $has (quote (($F $po))))) ($was (take $has 10))
        ($he (search (route-step $k $F $k))) ($_e (take $he 10))
        ($re (work:refine $he (quote (($F $p))))) ($we (take $he 10))
        ($hn (search (route-step $k $F $k))) ($_n (take $hn 10))
        ($rn (work:refine $hn (quote (($F $pn))))) ($wn (take $hn 10))
        ($h2 (search (route-step $idx $F $arg))) ($_2 (take $h2 10))
        ($_add1 (add-atom &self (note unrelated)))
        ($pre2 (work:refine $h2 (quote (($idx 2) ($F $p)))))
        ($val2 (work:revalidate $h2))
        ($ok2 (work:refine $h2 (quote (($idx 2) ($F $p)))))
        ($w2 (take $h2 10))
        ($h3 (search (route-step $idx $F $arg))) ($_3 (take $h3 10))
        ($_add2 (add-atom &self (step 3 (fn t (Leaf t)) (Send 99))))
        ($pre3 (work:refine $h3 (quote (($idx 2) ($F $p)))))
        ($val3 (work:revalidate $h3)))
   (Controls $inv1 $inv2 $dup $out $ok1 $w1 $ra $wa $ras $was $re $we $rn $wn $pre2 $val2 $ok2 $w2 $pre3 $val3))
"""
    ctrl_rows = [parse_row(r) for r in run(binary, controls)]
    check(len(ctrl_rows) == 1 and len(ctrl_rows[0]) == 21 and ctrl_rows[0][0] == S("Controls"), f"bad Controls: {ctrl_rows}")
    c = ctrl_rows[0]
    halted = (S("Page"), ((S("Halted"), 2, S("Empty")),), S("complete"))
    fork_a = (S("Page"), ((S("Fork"), 1, (S("Node"), S("left"), S("right")), 3),), S("complete"))
    check(c[1:7] == (S("invalid-input"), S("invalid-input"), S("duplicate-input"), S("outside-scope"),
                     (S("Refined"), 1, 0, 4), halted), f"atomicity controls failed: {c[1:7]}")
    # Aliased open-$k nonmatch preserves open $k in Fallback, empty under route-strict.
    check(c[7] == (S("Refined"), 0, 0, 5), f"bad AliasedOtherFB receipt: {c[7]}")
    wa = c[8]
    check(isinstance(wa, tuple) and len(wa) == 3 and wa[0] == S("Page") and wa[2] == S("complete")
          and len(wa[1]) == 1 and wa[1][0][0] == S("Fallback")
          and isinstance(wa[1][0][1], S) and wa[1][0][1].text.startswith("$k#")
          and wa[1][0][2] == (S("Other"), S("left"), S("right")), f"bad AliasedOtherFB page: {wa}")
    check(c[9:15] == ((S("Refined"), 0, 0, 5), empty_done, (S("Refined"), 1, 0, 4), halted,
                      (S("Refined"), 1, 0, 4), fork_a), f"aliased controls failed: {c[9:15]}")
    check(c[15:21] == (S("invalidated"), S("revalidated"), (S("Refined"), 1, 0, 4), halted,
                       S("invalidated"), S("invalidated")), f"revalidation controls failed: {c[15:21]}")


def run_bench(binary, runs):
    hdr = example_parts()[0]
    base_ins, _, _ = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", hdr + "\n!(Ok)\n"], runs, ["[(Ok)]"])
    exp_list = ["[((Deliver 1 (Leaf left) 15) (Deliver 1 (Leaf left) 15))]"]
    exp_page = ["[(Page ((Deliver 1 (Leaf left) 15) (Deliver 1 (Leaf left) 15)) complete)]"]
    cases = [
        ("upfront_collapse", "!(let $p (mk-leaf-l) (answers:values (collapse (route-step 1 $p 5))))", exp_list),
        ("upfront_search",   "!(let $p (mk-leaf-l) (take (search (route-step 1 $p 5)) 10))", exp_page),
        ("retained_joint",
         "!(let* (($p (mk-leaf-l)) ($h (search (route-step $idx $F $arg))) ($_ (take $h 10)) "
         "($_r (work:refine $h (quote (($idx 1) ($F $p) ($arg 5)))))) (take $h 10))", exp_page),
        ("retained_staged",
         "!(let* (($p (mk-leaf-l)) ($h (search (route-step $idx $F $arg))) ($_0 (take $h 10)) "
         "($_1 (work:refine $h (quote (($F $p))))) ($_2 (take $h 10)) "
         "($_3 (work:refine $h (quote (($idx 1))))) ($_4 (take $h 10)) "
         "($_5 (work:refine $h (quote (($arg 5)))))) (take $h 10))", exp_page),
    ]
    print(f"\n=== UPFRONT VS RETAINED+REFINE (median of {runs} runs; header={base_ins/1e6:.2f}M) ===")
    print(f"  {'case':18s} {'delta(M)':>9s} {'proc_RSS(MiB)':>14s} {'proc_sec':>9s}")
    for label, expr, expected in cases:
        ins, rss, dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", hdr + "\n" + expr + "\n"], runs, expected)
        print(f"  {label:18s} {(ins-base_ins)/1e6:+9.2f} {rss/1024:14.1f} {dt:9.3f}")

    ex_lines = run(binary, EXAMPLE)
    ins, rss, dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"  revealed_input.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
          f"{ins/1e6:.2f}M ins | {rss/1024:.1f} MiB RSS | {dt:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    verify_surface_contract()
    verify_example(binary)
    verify_exhaustive_and_controls(binary)
    print("PASS: revealed_input example, 10x4 refinement/strict matrix, aliasing, obligations, fallback & controls")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
