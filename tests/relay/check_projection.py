"""Projection of named, scoped application proofs. No discovery on Project."""
import argparse
from pathlib import Path

from check_course_groups import MIXED
from check_family_courses import TREE
from check_portfolio import BASE, DESKS, sequence, ticket
from check_principles import exact
from transport_support import ROOT, S, check, measure_cmd, parse_row, run


PROGRAM = ROOT / "examples/relay/without_the_middle.metta"


def reachable(proof):
    """Independently follow all citations, including inline operands and contexts."""
    tag, terms, *steps = proof
    check(tag == S("derivation") and terms[0] == S("terms"), proof[:1])
    visited, cells = set(), set()

    def term(t, end):
        if isinstance(t, int):
            check(0 < t < end, (t, end))
            if t in cells:
                return
            cells.add(t)
            entry = terms[t]
            if isinstance(entry, tuple):
                term(entry, t)
        elif t[0] == S("app"):
            for i in t[2:]:
                term(i, end)
        elif t[0] == S("lam"):
            term(t[1], end)
        else:
            check(t[0] in (S("bound"), S("name")), t)

    pending = [len(steps)]
    while pending:
        i = pending.pop()
        if i in visited:
            continue
        visited.add(i)
        step = steps[i - 1]
        _, _, x, y, ctx = step[1]
        term(x, len(terms))
        term(y, len(terms))
        for fact in ctx[1:]:
            for t in fact[-2:]:
                term(t, len(terms))
        if step[0] == S("inference"):
            for p in step[4][1:]:
                check(0 < p < i, (p, i))
                pending.append(p)
        else:
            check(step[0] == S("assumption"), step)
    check(visited == set(range(1, len(steps) + 1)), ("unused inference", visited))
    check(cells == set(range(1, len(terms))), ("unused term", cells))


def selections(binary):
    # Reorder and repeat clients while retaining only the requested judgments.
    clients = [ticket(n, "good") for n in (0, 3, 1, 2)]
    source = BASE + """
(= (probe $visit $qs)
  (let* (((Portfolio $_n $current $read) (App $visit (At &m $qs)))
         ((Projected $count $packet) (App $read (Project 1200000)))
         ((Cover $id (Courses $claims) ((Reviewed $key (Courses $kept) (Using $names $order $proof)))) $packet)
         ((Portfolio $_work $again $_more) (interface:open-portfolio &m $qs $packet 1200000)))
     (Result $count (== $current $again) $claims $kept $proof)))
"""
    all_clients = sequence(q for q, _, _ in clients)
    source += f"!(bind! &read (let (Portfolio $_i $all $visit) (interface:portfolio &m (quote {all_clients}) 1200000) $visit))\n"
    expected = []
    for mask in range(1, 16):
        kept = [v for i, v in enumerate(clients) if mask & (1 << i)]
        wanted = kept[::-1] + kept[:1]
        qs = sequence(q for q, _, _ in wanted)
        source += f"!(probe &read (quote {qs}))\n"
        expected.append((wanted, kept))
    lines = run(binary, source)
    check(len(lines) == len(expected), (len(lines), lines[-1:][0][:120] if lines else "no answers"))
    for line, (wanted, kept) in zip(lines, expected, strict=True):
        tag, count, ok, claims, rows, proof = parse_row(line)
        check((tag, count, ok) == (S("Result"), int(len(kept) < 4), S("True")), line[:120])
        for actual, group in [(claims, wanted), (rows, kept)]:
            check(actual == parse_row("[" + sequence(c for _, c, _ in group) + "]"), actual)
        reachable(proof)


def controls(binary):
    exact(binary, PROGRAM,
          "(RemovedMiddle (Original (Proof 80 (Terms 195))) (ProjectedBlocks 1 (Proof 64 (Terms 138))) "
          "(Numbers ((succ (succ zero)) zero zero)) (Replayed True))")
    exact(binary, DESKS + """
!(bind! &visible (quote (
      (Ask (Ref fare) (zero (Refl zero)))
      (Ask (Ref ticket) (zero (Refl zero))))))
(= (widths (Cover $id $ask $pieces))
   (map-atom $pieces (Reviewed $k (Courses $claims) $p) (size-atom $claims)))
!(let* (((Portfolio $_i $all $visit) (interface:portfolio &old &orders 1200000))
        ((Portfolio $cost $current $subset) (App $visit (At &old &visible)))
        ($wide (App $subset Archive))
        ((Portfolio $mode $_new $imported) (interface:open-portfolio &old &visible $wide 1200000)))
  (Controls (App $subset (Project 0)) (App $imported (Project 1200000)) (widths $wide)))
""", "(Controls (Pending budget) (Outside local-proof) (2 1))")
    exact(binary, TREE + MIXED.replace("&qs", "&calls") + """
!(let* (((Portfolio $i $all $visit) (interface:portfolio &m &calls 6000000))
        ($few (map-atom (quote (2 4)) $n (index-atom &calls $n)))
        ((Portfolio $mode $v $part) (App $visit (At &m $few)))
        ($keep (map-atom (quote (0 1 2 3 4)) $n (index-atom &calls $n)))
        ((Portfolio $mode2 $v2 $second) (App $visit (At &m $keep))))
   (Controls $i (App $part (Project 6000000))
        (car-atom (App $part (Extract 6000000))) (case (App $second (Project 6000000)) (((Projected $k $p) $k) ($bad $bad)))))
""", "(Controls (Proofs 0 6) (Rejected interface) Extracted 1)")


def benchmark(binary):
    # Both routes build the original group, select a sublist and
    # open at the receiver. Compare the entire current reading.
    rows = (("tickets", BASE + """
!(bind! &calls (quote ((Ask (Ref ticket) (zero (Refl zero)))
    (Ask (Ref ticket) ((succ zero) (Refl (succ zero))))
    (Ask (Ref ticket) ((succ (succ zero)) (Refl (succ (succ zero))))))))

!(bind! &visible (quote ((Ask (Ref ticket) (zero (Refl zero)))
      (Ask (Ref ticket) ((succ (succ zero)) (Refl (succ (succ zero))))))))
"""), ("trees", TREE + MIXED.replace("&qs", "&calls") + """
!(bind! &visible (map-atom (quote (1 3)) $i (index-atom &calls $i)))
"""))
    for name, prefix in rows:
        driver = prefix + """
(= (facts $how)
   (let* (((Portfolio $_i $all $visit) (interface:portfolio &m &calls 6000000))
          ((Portfolio $cost $current $subset) (App $visit (At &m &visible)))
          (($kind $n $packet) (App $subset ($how 6000000)))
          ((Portfolio $cost2 $copy $again) (interface:open-portfolio &m &visible $packet 6000000)))
      (Cut $kind $n (== $copy $current))))
"""
        for mode, want in (("Extract", "(Cut Extracted (Proofs 0 2) True)"),
                           ("Project", "(Cut Projected 1 True)")):
            source = driver + f"!(facts {mode})"
            exact(binary, source, want)
            ins, rss, sec = measure_cmd(
                [str(binary), "--quiet", "--lang", "relay", "-e", source], 3, [f"[{want}]"])
            print(f"{name} {mode} {ins} {rss} {sec:.4f}", flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    options = parser.parse_args()
    target = options.binary.resolve(strict=True)
    selections(target)
    controls(target)
    if options.bench:
        benchmark(target)
    print("PASS: all 15 projections, ordered repeats, premise and operand closures, scoped replay and refusals")
