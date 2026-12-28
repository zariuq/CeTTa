"""An independent finite membership observer.

At depth 0 the only observation is 0. Higher observations are bitsets
of lower observations. A direct scan over a finite stage, grouped by
the projection, supplies the reference fibres without using the
product formula, ranks, or any of Relay's row identifiers.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import product
import random
import re
from pathlib import Path
import subprocess

from check_ambient import compare, source, term


ROOT = Path(__file__).resolve().parents[2]
IMPORT = "!(import! &self relay (reverse))\n!(import! &self graph)\n!(import! &self set)\n"


def support(n):
    while n:
        low = n & -n
        yield low.bit_length() - 1
        n -= low


def encode(children):
    return sum(1 << x for x in set(children))


@lru_cache(maxsize=256)
def forget(n, value):
    """Forget the last observation of an (n+1)-deep report."""
    return encode(forget(n-1, x) for x in support(value)) if n else 0


def observation(graph, d):
    root, rows = graph

    @lru_cache(None)
    def visit(i, k):
        return encode(visit(j, k-1) for j in rows[i]) if k else 0

    return visit(root, d)


def representative(value):
    rows = []

    def node(code):
        kids = [node(x) for x in support(code)]
        rows.append(kids)
        return len(rows) - 1

    return node(value), rows


def parse(text):
    stack = [[]]
    for token in re.findall(r"[()]|[^()\s]+", text):
        if token == "(":
            stack.append([])
        elif token == ")":
            top = stack.pop()
            stack[-1].append(tuple(top))
        else:
            stack[-1].append(int(token) if token.isdecimal() else token)
    (answer,), = stack
    return answer


def decode(view, depth):
    tag, d, tables = view
    assert tag == "Shadow" and d == depth and len(tables) <= d, view
    expected = 1
    for table in tables:
        assert len(table) == expected and expected, view
        assert tuple(sorted(set(table), key=lambda r: (len(r), r))) == table, view
        assert all(tuple(sorted(set(row))) == row for row in table), view
        children = {i for row in table for i in row}
        expected = len(children)
        assert children == set(range(expected)), view
    assert expected <= int(len(tables) == d), view
    values = [0]
    for table in reversed(tables):
        values = [encode(values[i] for i in row) for row in table]
    return values[0]


def run(binary, program):
    result = subprocess.run([binary, "--lang", "relay", "--quiet", "-e", IMPORT + program],
                            cwd=ROOT, capture_output=True, text=True, timeout=120)
    if result.returncode or result.stderr:
        raise AssertionError((result.returncode, result.stderr[:400]))
    for line in result.stdout.splitlines():
        if not (line.startswith("[") and line.endswith("]")):
            raise AssertionError(line[:500])
        yield parse(line[1:-1])


def observations(binary):
    rng = random.Random(379)
    graphs = []
    for mask in range(16):
        rows = [[j for j in range(2) if mask & (1 << (i*2+j))] for i in range(2)]
        graphs.extend([(0, rows), (1, rows)])
    for _ in range(32):
        n = rng.randrange(1, 8)
        graphs.append((rng.randrange(n), [rng.choices(range(n), k=rng.randrange(5)) for _ in range(n)]))
    rows = []
    for root, table in graphs:
        size = len(table)
        # Reverse names, reverse ports, repeat every port and add an unreachable cycle.
        copy = size-1-root, [[size-1-j for j in reversed(row*2)] for row in reversed(table)] + [[size]]
        rows.append(f"""!(let* (($p (set:interpret {source((root, table))} aczel))
                    ($q (set:interpret {source(copy)} aczel))
                    ($v (set:observe $p 4)))
          (View $v (== $v (set:observe $q 4))
             (map-atom (range-atom 0 5) $d
               (let $s (set:observe $p (Depth $d))
                 (At $s (== $s (set:project $v $d)) (set:isolated $s) (set:children $s))))))""")
    for offset in range(0, len(rows), 8):
        batch = rows[offset:offset+8]
        result = list(run(binary, "\n".join(batch)))
        assert len(result) == len(batch), result
        for g, (_, v, equal, stages) in zip(graphs[offset:], result):
            assert equal == "True" and len(stages) == 5
            assert decode(v, 4) == observation(g, 4)
            frontier = {g[0]}
            for d, (_, stage, same, isolated, children) in enumerate(stages):
                ref = observation(g, d)
                assert decode(stage, d) == ref and same == "True", (g, stage)
                assert isolated == str(not frontier)
                if d:
                    assert sorted(decode(c, d-1) for c in children) == list(support(ref))
                else:
                    assert children == ("Unresolved", "horizon", 0)
                frontier = {j for i in frontier for j in g[1][i]}
    return len(graphs) * 5


def fibres(binary, exhaustive):
    checked = 0
    size = 1
    for d in range(4):
        groups = defaultdict(list)
        for t in range(1 << size):
            groups[forget(d, t)].append(t)
        assert len(groups) == size
        for v, options in groups.items():
            n = len(options)
            picture = source(representative(v))
            prefix = f"!(bind! &v (set:observe {picture} {d}))\n"
            summary, = run(binary, prefix + f"""!(Ways (set:extension-count &v {n})
                   (set:extension-count &v {n-1}) (set:extension &v {n}) (set:futures &v))""")
            assert summary[:4] == ("Ways", ("Exact", n), ("MoreThan", n-1), ("Exhausted", n)), (v, summary)
            label, *proposals = summary[-1]
            assert label == ("Determined" if n == 1 else "Alternatives")
            assert len(set(proposals)) == min(2, n)
            assert all(decode(w, d+1) in options for w in proposals)
            ranks = range(n) if exhaustive or n <= 128 else sorted({0, 1, n//2, n-2, n-1})
            found = set()
            for off in range(0, len(ranks), 32):
                job = "\n".join(f"!(set:extension &v {i})" for i in ranks[off:off+32])
                for shadow in run(binary, prefix + job):
                    found.add(decode(shadow, d+1))
            assert len(found) == len(ranks) and found <= set(options), (v, len(found), n)
            checked += len(ranks)
        size = 1 << size
    return checked


def boundaries(binary):
    rows = list(run(binary, """
!(map-atom (quote ((Shadow 0 ((()))) (Shadow 1 ()) (Shadow 1 (((0 1))))
                    (Shadow 2 (((0)) (() (0)))) (Shadow 1 (((0 0))))
                    (Shadow 2 (((0 1)) ((0) ()))) (Shadow 1 (((0.0)))) (Shadow bad ())))
            $v (set:shadow? $v))
!(set:extension (Shadow 0 ()) -1)
!(set:extension-count (Shadow 0 ()) 0)
!(set:extension-count (Shadow 1 ()) 4)
!(set:probe-view (Shadow 1 ((()))) (Shadow 1 (((0)))))
!(bind! &v (set:observe (set:interpret (Picture 0 ((0))) aczel) 4))
!(bind! &last (set:extension &v (- (integer:shift-left 1 127) 2)))
!(set:shadow? &last)
!(== (set:project &last 4) &v)
!(set:extension &v (- (integer:shift-left 1 127) 1))
"""))
    assert rows == [("False",)*8, ("Invalid", "rank"), ("MoreThan", 0), ("Invalid", "shadow"),
                    ("Unresolved", "horizons", (1, 1)), "True", "True", ("Exhausted", (1 << 127) - 1)], rows


def self_worlds(binary):
    # A finite prefix can refute self-membership, but no finite prefix
    # requires it. Check the pictures by an independent bisimulation.
    trials = [(d, v) for d, n in enumerate((1, 2, 4, 16)) for v in range(n)]
    tests = ["!(import! &self set)"]
    for d, value in trials:
        g = source(representative(value))
        tests.append(f"!(set:self-worlds (set:observe {g} {d}))")
    count = 0
    for (d, value), answer in zip(trials, run(binary, "\n".join(tests)), strict=True):
        possible = not d or forget(d-1, value) in support(value)
        if not possible:
            assert answer == ("Excluded", d), answer
        else:
            assert answer[0] == "Undecided" and len(answer) == 3, answer
            for (tag, (kind, root, table)), wanted in zip(answer[1:], (False, True)):
                assert kind == "Picture" and tag == ("Present" if wanted else "Absent")
                graph = root, table
                assert observation(graph, d) == value, answer
                assert compare(graph, graph)[1] == wanted, answer
        count += 1
    return count


MONITOR = """!(import! &self relay (reverse))
!(import! &self graph)
!(import! &self set)
(= (populate $rows $ids)
   (let* (($g (new-space))
          ($type (graph:sort $g Point))
          ($role (graph:role $g Point next Point bag))
          ($nodes (map-atom $ids $i (graph:node $g $i Point local)))
          ($links (map-atom $ids $j
                   (let $row (index-atom $rows $j)
                     (map-atom (set:indices $row) $k
                       (graph:attach $g $j next $k (index-atom $row $k)))))))
      $g))
(= (check-change $p $q $steps)
   (let* (($a (populate $p (set:indices $p)))
          ($b (populate $q (reverse (set:indices $q)))))
      (map-atom $steps $d
         (let* (($watch (set:monitor $a Point next $d))
                ($small (set:prepare-monitor $a Point next $d reduced)))
            (($watch $b) ($small $b))))))
"""


def revision(binary):
    # Test all two-vertex replacements including simultaneous changes,
    # against recomputation from scratch at every root in the new frame.
    tables = [[[j for j in range(2) if mask & (1 << (i*2+j))] for i in range(2)]
              for mask in range(16)]
    edits = list(product(tables, tables))
    rng = random.Random(52917)
    for _ in range(32):
        n = rng.randrange(1, 6)
        pair = tuple([rng.choices(range(n), k=rng.randrange(4)) for i in range(n)] for _ in range(2))
        edits.append(pair)
    for start in range(0, len(edits), 16):
        batch = edits[start:start+16]
        lines = [f"!(check-change {term(a)} {term(b)} (0 1 2 3))" for a, b in batch]
        for (a, b), status in zip(batch, run(binary, MONITOR + "\n".join(lines)), strict=True):
            for d, report in zip(range(4), status, strict=True):
                keep = all(observation((i, a), d) == observation((i, b), d) for i in range(len(a)))
                want = ("Retained" if keep else "Changed", d)
                assert report == (want, want), (a, b, d, report)
    return 4 * len(edits)


def aligned(binary):
    # Candidate vertices can merge or disappear under a correspondence.
    # Compare answers chosen by the mapping, not by source address.
    rng = random.Random(351716)
    trials = []
    for _ in range(64):
        m, n = rng.randrange(1, 6), rng.randrange(1, 6)
        a = [rng.choices(range(m), k=rng.randrange(4)) for i in range(m)]
        b = [rng.choices(range(n), k=rng.randrange(4)) for i in range(n)]
        names = rng.choices(range(m), k=n)
        trials.append((a, b, names))
    check = """
(= (check-aligned $p $q $pairs)
   (let* (($a (populate $p (set:indices $p)))
          ($b (populate $q (reverse (set:indices $q)))))
      (map-atom (0 1 2 3) $d
         (let* (($watch (set:monitor $a Point next $d))
                ($small (set:prepare-monitor $a Point next $d reduced)))
            (($watch (Along $b $pairs)) ($small (Along $b $pairs)))))))
"""
    for start in range(0, len(trials), 8):
        batch = trials[start:start+8]
        lines = []
        for a, b, names in batch:
            mapping = term([["From", i, old] for i, old in enumerate(names)])
            lines.append(f"!(check-aligned {term(a)} {term(b)} {mapping})")
        for (a, b, names), status in zip(batch, run(binary, MONITOR + check + "\n".join(lines)), strict=True):
            for d, report in zip(range(4), status, strict=True):
                keep = all(observation((k, a), d) == observation((i, b), d)
                           for i, k in enumerate(names))
                want = ("Retained" if keep else "Changed", d)
                assert report == (want, want), (a, b, names, d, report)
    return 4 * len(trials)


def selections(binary):
    # Independent greatest bisimulation by deleting unmatched pairs.
    # This never assigns a number or a preferred name to a class.
    def bisim(rows):
        rel = set(product(range(len(rows)), repeat=2))
        while True:
            new = {(a, b) for a, b in rel
                   if all(any((x, y) in rel for y in rows[b]) for x in rows[a])
                   and all(any((x, y) in rel for x in rows[a]) for y in rows[b])}
            if new == rel:
                return rel
            rel = new

    def choose(rel, order, size):
        chosen, missing = [], []
        for i in range(size):
            first = next((j for j in order if (i, j) in rel), None)
            if first is None:
                missing.append(("Missing", i))
            else:
                chosen.append(("For", i, first))
        return ("Uncovered", tuple(missing)) if missing else ("Selected", tuple(chosen))

    def pairs(change):
        return tuple(("Pair", i, j) for i, j in sorted(change) if i < j)

    def expected(before, after, order):
        old, new = bisim(before), bisim(after)
        first = choose(old, order, len(before))
        if first[0] == "Uncovered":
            return first
        last = choose(new, order, len(after))
        if old == new:
            return ("Review", first[1], ("Compatible", last))
        return ("Review", first[1], ("ChangedClasses", ("Merged", pairs(new - old)),
                                    ("Split", pairs(old - new)), last))

    inspect = """
(= (review $before $after $order)
   (let* (($a (populate $before (set:indices $before)))
          ($b (populate $after (reverse (set:indices $after)))))
     (case (set:selection $a Point next $order)
       (((Selection $pairs $ask) (Review $pairs ($ask $b)))
        ($bad $bad)))))
"""
    tables = [[[j for j in range(2) if mask & (1 << (i*2+j))] for i in range(2)]
              for mask in range(16)]
    edits = list(product(tables, tables, [[0], [1, 0, 1]]))
    rng = random.Random(2873)
    for n in range(3, 7):
        for k in range(24):
            before, after = ([[rng.randrange(n) for _ in range(rng.randrange(4))] for _ in range(n)]
                             for _ in range(2))
            edits.append((before, after, rng.sample(range(n), n if k % 2 else n - 1)))
    for start in range(0, len(edits), 24):
        batch = edits[start:start+24]
        requests = [f"!(review {term(a)} {term(b)} {term(c)})" for a, b, c in batch]
        for edit, reply in zip(batch, run(binary, MONITOR + inspect + "\n".join(requests)), strict=True):
            want = expected(*edit)
            if reply != want:
                raise AssertionError((edit, want, reply))

    choices = (("For", "box", "box"), ("For", "red", "red"), ("For", "blue", "red"))
    changed = (("Pair", "box", "red"), ("Pair", "box", "blue"))
    keep = ("Compatible", ("Selected", choices))
    absent = ("Uncovered", (("Missing", "box"),))
    merged = ("Selected", tuple(("For", k, "red") for k in ("box", "red", "blue")))
    example = (ROOT / "examples/relay/observations/choosing_over_time.metta").read_text()
    actual = list(run(binary, example))
    want = [1] * 6 + [choices, absent, 1, 1, keep,
            ("ChangedClasses", ("Merged", changed), ("Split", ()), merged), 1,
            ("ChangedClasses", ("Merged", ()), ("Split", changed), absent), keep,
            ("Unresolved", "open", "selection"), ("Invalid", "candidates"), 1,
            ("Rebuild", "vertices")]
    if actual != want:
        raise AssertionError((want, actual))
    return len(edits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    worlds = self_worlds(binary)
    print(f"PASS: {selections(binary)} class selections across edits and the live example", flush=True)
    edits = revision(binary) + aligned(binary)
    print(f"PASS: {worlds} self-membership questions and {edits} all-roots edits", flush=True)
    boundaries(binary)
    views = observations(binary)
    print(f"PASS: {views} finite views, projections, child sets and isolation", flush=True)
    count = fibres(binary, args.exhaustive)
    print(f"PASS: all fibre sizes through depth four and {count} ranked reports", flush=True)


if __name__ == "__main__":
    main()
