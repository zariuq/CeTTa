"""Cross-check finite observation, occurrence search and GSLT proof transport."""
from collections import Counter
from itertools import product
from pathlib import Path
import argparse

from check_ambient import accessible, source
from check_views import decode, observation, parse
from conformance import Relay


def graphs():
    # Exhaust both roots of every two-node relation. Include parallel
    # edges, disconnected cycles and a shared nontrivial subtree.
    for mask, root in product(range(16), range(2)):
        yield root, [[j for j in range(2) if mask & (1 << (i*2+j))] for i in range(2)]
    yield 0, [[1, 1, 2], [1], []]
    yield 1, [[], [2, 0, 0], [0]]
    yield 0, [[1, 2], [3], [3], [3]]
    yield 0, [[1, 2], [3], [3], []]


def check_views(r, graph):
    root, rows = graph
    p = source(graph)
    setup = f"""!(import! &self relay_set_queries)
!(bind! &s (set:interpret {p} aczel))
!(bind! &t (set:across &s compact))
"""
    slots = [f"(Occurrence {root} member {k} {j})" for k, j in enumerate(rows[root])]
    foundation = (p.replace("Picture", "Material foundation") if accessible(graph)
                  else "(Outside foundation cyclic)")
    r.check(setup + """
!(set:across &t aczel)
!(set:across &s foundation)
!(sort-atom (answers:values (reify (let (Witness $slot $value) (set:each &s) $slot))))
""", "()", "()", "()", p.replace("Picture", "Material aczel"), foundation,
            "(" + " ".join(slots) + ")")


    # A finite predicate that detects a live tip after d levels.
    # Construct expected truth by walking paths, independently of Relay.
    levels = range(4)
    program = setup + "\n".join(f"""
!(Inspect (set:views &s {d})
   (set:image-at &t {d+1} (fn v (set:project v {d})))
   (set:image-at &s {d} (fn v (set:fill (Shadow 1 (((0)))) v)))
   (set:some-at &t {d} (fn v (not (set:isolated v))))
   (set:all-at &s {d} (fn v (not (set:isolated v))))
   (sort-atom (answers:values (reify
      (let (Witness (Occurrence $i member $k $j) $x)
         (set:witnesses &s (set:observe &t {d})) $k)))))""" for d in levels)
    run = r.execute(program, "--quiet")
    if run.returncode or run.stderr:
        raise AssertionError((graph, run.stderr))
    live = set(range(len(rows)))
    for d, line in zip(levels, run.stdout.splitlines(), strict=True):
        assert line.startswith("[(Inspect ") and line.endswith(")]"), line
        _, direct, mapped, filled, some, every, hits = parse(line[1:-1])
        support = {observation((j, rows), d) for j in rows[root]}
        for tag, answers in (direct, mapped):
            assert tag == "Views" and Counter(decode(v, d) for v in answers) == Counter(support), (
                graph, d, tag, answers, support)
        assert filled[0] == "Views"
        assert Counter(decode(v, d+1) for v in filled[1]) == Counter(1 << x for x in support)
        assert hits == tuple(k for k, j in enumerate(rows[root])
                             if observation((j, rows), d) == observation(graph, d)), (graph, d, hits)
        children = set(rows[root])
        assert (some, every) == (str(bool(children & live)), str(children <= live)), (graph, d, line)
        live = {i for i, row in enumerate(rows) if live.intersection(row)}
        r.count += 6


def controls(r):
    r.check("""!(import! &self relay_set_queries)
!(bind! &s (set:interpret (Picture 0 ((0))) aczel))
!(set:across &s foundation)
!(set:across (Material foundation 0 ((0))) aczel)
!(set:across (Material aczel 0 ((1))) compact)
!(set:across &s (quote $m))
!(set:across (set:observe &s 2) aczel)
!(set:views (set:observe &s 1) 1)
!(set:views &s -1)
!(set:some-at &s 1 (fn v (fail)))
!(set:all-at &s 1 (fn v (amb True True)))
!(set:some-at &s 1 (fn v maybe))
!(set:image-at &s 1 (fn v True))
!(set:carry Equal &s &s (No (Separated 0 ())) compact)
!(set:carry Member &s &s (set:explain (Member &s &s)) foundation)
!(let* (($z (set:empty)) ($e (set:explain (Member &s $z)))
        ((Carried $op $x $y $cert) (set:carry Member &s $z $e compact)))
    (Pair (set:check $op $x $y $cert) (set:answer $cert)))
""", "()", "()", "(Outside foundation cyclic)", "(Outside foundation cyclic)",
            "(Invalid picture)", "(Unresolved open route)", "(Unresolved horizon 2)",
            "(Unresolved horizon 1)", "(Invalid depth)", "(Unresolved answers ())",
            "(Unresolved answers (True True))", "(Invalid result)", "(Invalid result)",
            "(Rejected source)", "(Outside foundation cyclic)", "(Pair True False)")


def edges(r):
    demo = Path(__file__).resolve().parents[2] / "examples/relay/transport_queries.metta"
    views = "(Views ((Shadow 1 ((()))) (Shadow 1 (((0))))))"
    r.check(demo.read_text(), "()", "()", "()", "(Outside foundation cyclic)",
            ["(Occurrence 0 member 0 1)", "(Occurrence 0 member 1 1)"],
            "()", "True", "False", views, views, "()", "()", "True", "()", "()",
            "(SameConclusion True SameProof False)", "(Checked Aczel)", "()",
            "(Checked Aczel)", "(Rejected article)", "(Rejected article)", "()",
            ["(Occurrence 0 member 0 1)", "(Occurrence 0 member 1 2)"],
            "(Occurrence 0 member 0 1)", "(Unresolved horizon 2)")
    r.check("""!(import! &self relay_set_edges)
!(bind! &s (set:interpret (Picture 1 ((1) (0))) aczel))
!(bind! &q (set:edge-claim &s 0))
!(theory:check Aczel &q 60000)
!(theory:check Aczel &q 0)
!(set:edge-claim &s 1)
!(set:edge-claim &s (quote $i))
!(set:edge-claim (set:across &s compact) 0)
!(let (proves $f (In $a $b)) &q (theory:check Aczel (proves $f (In $b $a)) 60000))
""", "()", "()", "()", "(Checked Aczel)", "(Pending budget)", "(Outside slot)",
            "(Unresolved open edge)", "(Outside reading)", "(NotDerived Aczel)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    r = Relay(parser.parse_args().binary)
    cases = list(graphs())
    for graph in cases:
        check_views(r, graph)
    controls(r)
    edges(r)
    print(f"PASS: {len(cases)} graphs; {r.count} Relay query transport observations")


if __name__ == "__main__":
    main()
