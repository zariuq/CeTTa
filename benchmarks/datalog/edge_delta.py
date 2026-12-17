#!/usr/bin/env python3
"""Compare individual and simultaneous withdrawals from a DAG."""

import argparse
from collections import Counter, defaultdict, deque
import json
from pathlib import Path
import re
import statistics
import subprocess
import time

from closure import fixture, paths


def repair_paths(old, now):
    """Cover every lost edge by a nonempty path in the final snapshot.

    Success in both directions certifies reuse of the entire reachability
    relation. Each witness belongs to the graph in which it was found.
    """
    lost = old - now
    if not lost:
        return {}
    out = defaultdict(list)
    for x, y in sorted(now):
        out[x].append(y)
    proofs = {}
    for u, v in sorted(lost):
        parent = {u: None}
        todo = deque([u])
        while todo:
            x = todo.popleft()
            if v in out[x]:
                path = [v, x]
                while path[-1] != u:
                    path.append(parent[path[-1]])
                proofs[u, v] = list(reversed(path))
                break
            for y in out[x]:
                if y not in parent:
                    parent[y] = x
                    todo.append(y)
        else:
            return None
    return proofs


def factor(edges, edge):
    """Prefix and suffix path counts, including the two length-zero paths.

    The input is a set of edges in topological vertex numbering. An edit
    changes a path exactly when that path used the selected edge.
    """
    if edge not in edges or any(a >= b for a, b in edges):
        raise ValueError("expected an existing edge in topological order")
    u, v = edge
    left, right = Counter({u: 1}), Counter({v: 1})
    ordered = sorted(edges)
    for a, b in reversed(ordered):
        if left[b]:
            left[a] += left[b]
    for a, b in ordered:
        if right[a]:
            right[b] += right[a]
    return left, right


def all_contributions(edges, *, batch=None):
    """Assess individual deletions, or partition a batch by first removed edge.

    Empty prefixes and suffixes count once. In batch mode a prefix cannot
    use any removed edge. Suffixes remain unrestricted in either mode.
    """
    if any(x >= y for x, y in edges):
        raise ValueError("the vertex order must be topological")
    if batch is not None and not batch <= edges:
        raise ValueError("the batch must consist of existing edges")
    ordered = sorted(edges)
    prefixes, suffixes = Counter(), Counter()
    for x, y in reversed(ordered):
        suffixes[x] += 1 + suffixes[y]
    charges = {}
    for x, y in ordered:
        if batch is None or (x, y) in batch:
            charges[x, y] = (1 + prefixes[x]) * (1 + suffixes[y])
        if batch is None or (x, y) not in batch:
            prefixes[y] += 1 + prefixes[x]
    return charges


def batch_plan(edges, removed):
    """Run both traversals in MeTTa using only the graph and its edit mask."""
    ordered = sorted(edges)
    rows = "".join(f"(step {a} {b} {int((a, b) in removed)})\n" for a, b in ordered)
    rows += "".join(f"(back {b} {a})\n" for a, b in reversed(ordered))
    return rows + """!(bind! &weights (new-space))
(= (ways $side $x)
   (let $terms (collapse (match &weights (part $side $x $from $value) $value))
        (foldl-atom $terms 1 $s $w (+ $s $w))))
(= (send $side $x $y $total)
   (let $ways (ways $side $x)
        (let $_ (add-atom &weights (part $side $y $x $ways)) $total)))
(= (account $x $y $remove $total)
   (if (== $remove 1)
       (let $amount (* (ways left $x) (ways right $y))
          (let $_ (add-atom &weights (charge $x $y $amount)) (+ $total $amount)))
       (send left $x $y $total)))
!(let* (($reverse (collapse (match &self (back $x $y) (edge $x $y))))
        ($initial (foldl-atom $reverse 0 $n $entry
                    (let (edge $x $y) $entry (send right $x $y $n))))
        ($forward (collapse (match &self (step $u $v $d) (edit $u $v $d)))))
   (foldl-atom $forward $initial $m $entry
      (let (edit $u $v $d) $entry (account $u $v $d $m))))
!(collapse (match &weights (charge $x $y $amount) (lost $x $y $amount)))
"""


def check_batch(args, edges, counts, hidden, individual, programs):
    """Remove every redundant edge at once and check against a fresh closure."""
    kept = edges - hidden
    repairs = repair_paths(edges, kept)
    remaining = paths(("edge", x, y) for x, y in kept)
    if repairs is None or remaining.keys() != counts.keys():
        raise AssertionError("a replacement path did not survive the batch")
    charges = all_contributions(edges, batch=hidden)
    total = sum(charges.values())
    separate = sum(individual[e] for e in hidden)
    changed = sum(counts[e] != remaining[e] for e in counts)
    if total != sum(counts.values()) - sum(remaining.values()):
        raise AssertionError("first-withdrawal partition differs from the full recount")
    if (len(hidden), changed, total) != (141, 112082, 93926469864904064053) or separate <= total:
        raise AssertionError("published simultaneous withdrawal changed")
    programs["batch"] = batch_plan(edges, hidden)
    report = dict(removed=len(hidden), retained_pairs=len(remaining), changed_pairs=changed,
                  paths_lost=total, sum_of_individual_losses=separate)
    if args.cetta:
        actual, elapsed = execute(args, programs["batch"])
        rows = " ".join(f"(lost {a} {b} {n})" for (a, b), n in charges.items())
        expected = [str(total), f"({rows})"]
        if args.lang != "petta":
            expected = ["[()]"] + [f"[{line}]" for line in expected]
        if actual.splitlines() != expected:
            raise AssertionError(("batch total or ordered contributions", actual[:180]))
        report["process_seconds"] = elapsed
    return report


def recount_deletions(edges):
    """Reference. Start over from the remaining adjacency list after each edit."""
    ordered = sorted(edges)
    def count(skip):
        totals = {}
        for edge in ordered:
            if edge != skip:
                x, y = edge
                totals[y] = totals.get(y, 0) + 1 + totals.get(x, 0)
        return sum(totals.values())

    baseline = count(None)
    return {edge: baseline - count(edge) for edge in ordered}


def analyze(edges, edge):
    start = time.perf_counter()
    left, right = factor(edges, edge)
    elapsed = time.perf_counter() - start
    # Independent reference, recomputed from scratch on each snapshot.
    original = paths(("edge", a, b) for a, b in edges)
    remaining = paths(("edge", a, b) for a, b in edges - {edge})
    changes = {key: n - remaining.get(key, 0) for key, n in original.items()
               if n != remaining.get(key, 0)}
    if {(a, b): x * y for a, x in left.items() for b, y in right.items()} != changes:
        raise AssertionError("incorrect change to path counts")
    return left, right, changes, elapsed


def plans(left, right):
    rows = "".join(f"({role} {vertex} {weight})\n"
                   for role, part in (("origin", left), ("target", right))
                   for vertex, weight in sorted(part.items()))
    join = "(, (origin $x $a) (target $y $b))"
    return {
        "cells": rows + f"!(collapse (match &self {join} (changed $x $y (* $a $b))))\n",
        "expanded": rows + f"""!(let $terms (collapse (match &self {join} (* $a $b)))
    (foldl-atom $terms 0 $n $x (+ $n $x)))
""",
        "factored": rows + """!(let* (($left (collapse (match &self (origin $x $a) $a)))
        ($right (collapse (match &self (target $y $b) $b))))
    (* (foldl-atom $left 0 $m $i (+ $m $i))
       (foldl-atom $right 0 $n $j (+ $n $j))))
""",
    }


def live_cut(edges, edge):
    """Every path from u to v lies inside [u,v] in topological order."""
    u, v = edge
    local = {(x, y) for x, y in edges if u <= x < y <= v}
    facts = "".join(f"!(add-atom &slice (link {x} {y}))\n" for x, y in sorted(local))
    source = f"""!(import! &self (library lib_transform))
!(bind! &slice (new-space))
{facts}(= (routes) ((rule hop (read (link $x $y)) (make (reach $x $y)))
             (rule via (read (reach $x $y) (link $y $z)) (make (reach $x $z)))))
(= (walk $x $y)
  (if (== $x $y) True (match &slice (link $x $z) (walk $z $y))))
(= (read-cut $v)
   (at-cut (collapse (match &slice (reach {u} {v}) True))
           (size-atom (collapse (walk {u} {v})))
           (view:why $v (reach {u} {v}))
           (view:why $v (link {u} {v}))))
!(let* (($v (view:open &slice (routes)))
        ($before (read-cut $v))
        ((removed $a) (view:retract $v (link {u} {v})))
        ($after (read-cut $v))
        ((added $b) (view:assert $v (link {u} {v})))
        ($again (read-cut $v)))
   (history $before $after $again))
"""
    def alternatives(snapshot):
        counts = paths(("edge", x, y) for x, y in snapshot)
        n = counts.get(edge, 0)
        why = [f"(derived via ((reach {u} {x}) (link {x} {v})))"
               for x, y in snapshot if y == v and (u, x) in counts]
        if edge in snapshot:
            why.append(f"(derived hop ((link {u} {v})))")
        if not n:
            why.append("()")
        base = "(base)" if edge in snapshot else "()"
        present = "(true)" if n else "()"
        valid = [f"(at-cut {present} {n} {w} {base})" for w in why]
        return "(?:" + "|".join(map(re.escape, valid)) + ")", n

    before, initial = alternatives(local)
    after, reduced = alternatives(local - {edge})
    expected = rf"\(history {before} {after} {before}\)"
    return source, expected, [initial, reduced, initial]


def execute(args, source):
    lang = ["he", "--profile", "he-dtt"] if args.lang == "he-dtt" else [args.lang]
    start = time.perf_counter()
    result = subprocess.run([args.cetta.resolve(), "--lang", *lang, "/dev/stdin"],
                            text=True, input=source, capture_output=True,
                            timeout=args.timeout, check=True)
    return result.stdout.strip(), time.perf_counter() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path)
    parser.add_argument("--lang", choices=["petta", "he", "he-dtt"], default="petta")
    parser.add_argument("--edge", type=int, nargs=2, default=(115, 128))
    parser.add_argument("--scan", action="store_true",
                        help="check every single deletion and the batch of all redundant edges")
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--timeout", type=float)
    parser.add_argument("--emit", type=Path)
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("at least one trial is required")
    edges = {(a, b) for _, a, b in fixture("tc", "published")}
    edge = tuple(args.edge)
    left, right, changes, setup = analyze(edges, edge)
    reduced = edges - {edge}
    repair = repair_paths(edges, reduced)
    if repair_paths(reduced, edges) is None:
        raise AssertionError("deletion introduced a new edge")
    programs = plans(left, right)
    total = sum(changes.values())
    report = dict(edge=args.edge, origins=len(left), targets=len(right),
                  changed_pairs=len(changes), paths_lost=total, factor_seconds=setup)
    report["alternate_path"] = None if repair is None else repair[edge]
    if args.scan:
        start = time.perf_counter()
        losses = all_contributions(edges)
        sweep_seconds = time.perf_counter() - start
        start = time.perf_counter()
        direct = recount_deletions(edges)
        recount_seconds = time.perf_counter() - start
        if losses != direct or losses[tuple(args.edge)] != total:
            raise AssertionError("incorrect single-edge contribution")
        # In a DAG a second path between the endpoints can replace that
        # edge in every path. Conversely the endpoints lose reachability
        # if the direct edge was their only path.
        counts = paths(("edge", x, y) for x, y in edges)
        hidden = [e for e in losses if counts[e] > 1]
        if (edge in hidden) != (repair is not None):
            raise AssertionError("repair witness disagrees with path multiplicity")
        report["batch"] = check_batch(args, edges, counts, set(hidden), losses, programs)
        top = max(hidden, key=losses.get)
        if top != tuple(args.edge):
            _, _, lost, _ = analyze(edges, top)
            if losses[top] != sum(lost.values()):
                raise AssertionError("maximum contribution differs from pairwise reference")
        report.update(single_deletions=len(losses), unchanged_reachability=len(hidden),
                      largest_hidden_edge=top, largest_hidden_loss=losses[top],
                      sweep_seconds=sweep_seconds, recount_seconds=recount_seconds)
    if args.lang == "petta":
        live, expected_history, path_counts = live_cut(edges, tuple(args.edge))
        if (path_counts[1] > 0) != (repair is not None):
            raise AssertionError("slice disagrees with the full graph")
        if args.cetta:
            result = subprocess.run([args.cetta.resolve(), "--lang", "petta", "--profile",
                                     "extended", "/dev/stdin"], text=True, input=live,
                                    capture_output=True, timeout=args.timeout, check=True)
            if ("(Error " in result.stdout or not result.stdout.strip() or
                    not re.fullmatch(expected_history, result.stdout.strip().splitlines()[-1])):
                raise AssertionError(("live view", result.stdout[-500:]))
            report.update(live_path_counts=path_counts)
        if args.emit:
            programs["live"] = live
    if args.emit:
        args.emit.mkdir(parents=True, exist_ok=True)
        for name, source in programs.items():
            (args.emit / (name + ".metta")).write_text(source)
    if args.cetta:
        actual, _ = execute(args, programs["cells"])
        rows = re.findall(r"\(changed (\d+) (\d+) (\d+)\)", actual)
        if (len(rows) != len(changes) or "(Error " in actual or
                {(int(a), int(b)): int(n) for a, b, n in rows} != changes):
            raise AssertionError("incorrect MeTTa projection")
        samples = {"expanded": [], "factored": []}
        expected = str(total) if args.lang == "petta" else f"[{total}]"
        for i in range(args.trials):
            for name in (samples if i % 2 == 0 else reversed(samples)):
                got, elapsed = execute(args, programs[name])
                if got != expected:
                    raise AssertionError((name, got[:120], expected))
                samples[name].append(elapsed)
        report.update(lang=args.lang, process_seconds={
            name: statistics.median(times) for name, times in samples.items()})
    print(json.dumps(report))


if __name__ == "__main__":
    main()
