"""Projection onto a terminal singleton uses the ordinary state expansion.

Check reachability, back edges, sharing, exhausted and interrupted searches,
and the ability to select head labels having no connection to proofs.
"""
import argparse
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from guest_derivations import display, forms
from transform_program import ROOT


def observe(binary, path, program, options, *, invalid=False):
    path.write_text(program)
    p = subprocess.run([binary, "--lang", "tcalc", "--profile", options, path],
                       cwd=ROOT, text=True, capture_output=True, timeout=20)
    if invalid:
        assert p.returncode and "error" in (p.stderr + p.stdout).lower(), (options, p)
        return
    assert not p.returncode and not p.stderr, (options, p)
    first, *rows, summary = forms(p.stdout)
    assert first[0] == "interpretation" and summary[0] == "explored", p.stdout[:300]
    return rows, dict(summary[1:])


def check_choices(binary, path):
    """The cut has two edges, three members and one self-loop."""
    graph = ("(step one) (start) "
             "(transform loop (take (start)) (make (start))) "
             "(transform left (take (start)) (make (answer good))) "
             "(transform right (take (start)) (make (answer good))) ")
    terms = [("extensions", ("0", '"loop"', "0"), ("1", '"left"', "1"), ("1", '"right"', "2"))]
    win = [("selected", ("answer", "good")), ("checked", "steps")]
    for visits in (0, 1, 3):
        prefix = '(steps ' + visits * '(0 "loop" 0) '
        actual, summary = observe(binary, path, graph + prefix + ')', 'first=answer,extend=steps')
        assert actual == terms and summary["finished"] == "true", (actual, summary)
        assert (summary["cycle"] == "true") == bool(visits)
        for last in ('(1 "left" 1)', '(1 "right" 2)', '(1 "right")'):
            for operation in ("extend", "replay"):
                actual, _ = observe(binary, path, graph + prefix + last + ')', f'first=answer,{operation}=steps')
                assert actual == win, (actual, last, operation)
    for wrong in ('(1 "left" 2)', '(0 "left" 1)', '(1 "wrong")', '(1 "right" -1)',
                  '(1 "right" 3)', '(1 "right" x)', '(1 "right" 2 0)', '(1 "right" 2) (0 "loop" 0)'):
        invalid, _ = observe(binary, path, graph + '(steps ' + wrong + ')', 'first=answer,extend=steps')
        assert invalid == [("invalid", "steps")], (wrong, invalid)
    terminal, summary = observe(binary, path, '(step one) (stopped) (steps)', 'first=answer,extend=steps')
    assert terminal == [("extensions",)] and summary["finished"] == "true", (terminal, summary)
    paused, summary = observe(binary, path, graph + '(steps (0 "loop"))', 'first=answer,extend=steps,budget=1')
    assert not paused and summary["finished"] == "false", (paused, summary)
    collecting = graph.replace('(step one)', '(step one) (space set)')
    kept, _ = observe(binary, path, collecting + '(steps)', 'first=answer,extend=steps')
    assert kept == [("extensions", ("0", '"left"', "1"), ("0", '"right"', "2"))], kept


def run(binary, path):
    check_choices(binary, path)
    start = "(step one)\n(p 0)\n"
    edges = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 1), (2, 3), (3, 0)]
    count = 0
    for flags in product((False, True), repeat=len(edges)):
        graph = [edge for edge, yes in zip(edges, flags) if yes]
        program = start + "".join(f"(transform e{i} (take (p {x})) (make (p {y})))\n"
                                  for i, (x, y) in enumerate(graph))
        program += '(transform win (take (p 3)) (make (chosen (x. x))))\n'
        # Compute reachable vertices and cyclicity independently.
        links = set(graph)
        for k in range(4):
            links |= {(u, v) for u, y in links for x, v in links if y == x == k}
        live = {0} | {v for u, v in links if u == 0}
        cycle = any((v, v) in links for v in live)
        rows, log = observe(binary, path, program, "budget=50000")
        success = ("outcome", ("chosen", ("x.", "x"))) in rows
        assert success == (3 in live), (graph, rows)
        assert log["finished"] == "true" and (log["cycle"] == "true") == cycle
        for label in ("chosen", "unused"):
            displayed, details = observe(binary, path, program, "budget=50000,outcomes=" + label)
            expected = [r for r in rows if any(isinstance(a, tuple) and a and a[0] == label for a in r[1:])]
            assert displayed == expected and int(details.pop("other-outcomes")) == len(rows) - len(expected)
            assert details == log, (graph, details, log)
            selected, info = observe(binary, path, program, "first=" + label)
            hit = label == "chosen" and 3 in live
            if hit:
                assert selected == [("selected", ("chosen", ("x.", "x")))], (graph, selected)
                assert int(info["states"]) <= int(log["states"])
            else:
                assert not selected and info["states"] == log["states"], (graph, info)
                assert info["cycle"] == log["cycle"], (graph, info, log)
            assert (info["finished"] == "true") != hit
        # Independently find the distance to the first successful vertex.
        dist = {0: 0}
        for v in range(3):
            old = dict(dist)
            for a, b in graph:
                if a in old:
                    dist[b] = min(dist.get(b, 10), old[a]+1)
        fair, info = observe(binary, path, program, "shortest=chosen,record=steps")
        if 3 in live:
            assert fair[0] == ("selected", ("chosen", ("x.", "x"))) and fair[1][0] == "steps", fair
            assert len(fair[1]) - 1 == dist[3]+1, (dist, fair)
            replay, _ = observe(binary, path, program + display(fair[1]), "first=chosen,replay=steps")
            assert replay == [fair[0], ("checked", "steps")], (graph, replay, fair)
        else:
            assert not fair and info["finished"] == "true" and (info["cycle"] == "true") == cycle
        # Recording the first singleton in a complete search cannot
        # change which other outcomes exist, or claim a missing answer.
        combined, final = observe(binary, path, program, "outcomes=chosen,record=steps")
        tags = [r for r in combined if r[0] == "steps"]
        visible = [r for r in combined if r[0] == "outcome"]
        assert final["finished"] == "true" and final["states"] == log["states"]
        assert visible == [r for r in rows if r[1][0] == "chosen"]
        assert int(final["other-outcomes"]) == len(rows) - len(visible)
        assert tags == ([fair[1]] if success else []), (graph, tags, fair)
        count += 1

    # Growth of both the search stack and the visited table. An atom with the
    # right label on an intermediate step, or next to a second atom, is no hit.
    for n in (16, 512):
        program = start + "".join(f"(transform e{i} (take (p {i})) (make (p {i+1})))\n" for i in range(n))
        selected, info = observe(binary, path, program, "first=p")
        assert selected == [("selected", ("p", str(n)))] and int(info["states"]) == n + 1
        assert observe(binary, path, program, "first=p,budget=1")[1]["finished"] == "false"
        assert not observe(binary, path, program + "(other)\n", "first=p")[0]
    # The first branch is outside pattern unification. The undecided
    # constraint cannot make the state terminal or justify a negative.
    # A distinct firing can still be checked without it.
    open_match = ('(step one) (native-binder lam) (begin) '
                  '(transform flexible (take (begin)) '
                  '(tell (= (x. (@apply $f x (@apply $g x))) (x. (A x)))) (make (answer other)))')
    sibling = '(transform good (take (begin)) (make (answer kept)))'
    for mode in ("first=answer", "shortest=answer", "outcomes=answer"):
        rows, log = observe(binary, path, open_match, mode)
        assert not rows and log["finished"] == "false" and log.get("other-outcomes", "0") == "0"
        rows, log = observe(binary, path, open_match + sibling, mode)
        category = "outcome" if mode.startswith("outcomes") else "selected"
        assert rows == [(category, ("answer", "kept"))] and log["finished"] == "false", rows
    # A collective step cannot treat an unresolved sibling as absent.
    rows, log = observe(binary, path, (open_match+sibling).replace("(step one)", "(step unique)"), "first=answer")
    assert not rows and log["finished"] == "false"
    rows, _ = observe(binary, path, open_match + sibling, "shortest=answer,record=steps")
    replay, _ = observe(binary, path, open_match + sibling + display(rows[1]), "first=answer,replay=steps")
    assert replay == [rows[0], ("checked", "steps")]
    for source in (open_match, open_match + sibling):
        bad, _ = observe(binary, path, source + '(steps (0 "missing"))', "first=answer,replay=steps")
        assert bad == [("invalid", "steps")], bad
        malformed, _ = observe(binary, path, source + '(steps (-1 "flexible"))', "first=answer,replay=steps")
        assert malformed == [("invalid", "steps")], malformed
        undecided, status = observe(binary, path, source + '(steps (0 "flexible"))', "first=answer,replay=steps")
        assert not undecided and status["finished"] == "false", (undecided, status)
    # A terminal with a free output is also insufficient as a result.
    incomplete_answer = ('(step one) (start) (transform pending (take (start)) (make (answer $x))) '
                         '(transform definite (take (start)) (make (answer kept)))')
    rows, _ = observe(binary, path, incomplete_answer, "first=answer")
    assert rows == [("selected", ("answer", "kept"))]

    # A report projection preserves an entire matching state, including
    # ambiguous and open data. A continuation does not count as a reply.
    for data, visible in [
        ("(answer $m)", True), ("(answer)", True), ("answer", True),
        ("(answer a b)", True), ("(answer 1) (answer 1)", True),
        ("(answer valid) (unrelated)", True), ("(nested (answer yes))", False),
        ('("answer" 7)', False), ("(answers 7)", False),
    ]:
        program = "(step one)\n" + data
        rows, log = observe(binary, path, program, "budget=50000")
        displayed, details = observe(binary, path, program, "budget=50000,outcomes=answer")
        assert displayed == (rows if visible else []), (data, displayed, rows)
        assert int(details.pop("other-outcomes")) == int(not visible) and details == log
    incomplete = start + '(transform again (take (p $x)) (make (p (s $x))))'
    assert observe(binary, path, incomplete, "outcomes=p,budget=2")[1]["finished"] == "false"
    # An infinite first branch must not starve a finite proof. A failed
    # depth-first attempt exhausts its budget without deciding absence.
    branch = incomplete + '\n(transform other (take (p 0)) (make (chosen z)))'
    ordinary, info = observe(binary, path, branch, "first=chosen,budget=60")
    assert not ordinary and info["finished"] == "false"
    fair, info = observe(binary, path, branch, "shortest=chosen,budget=60,record=steps")
    assert fair[0] == ("selected", ("chosen", "z")) and len(fair[1]) == 2, fair
    short, info = observe(binary, path, branch, "shortest=chosen,budget=1,record=steps")
    assert not short and info["finished"] == "false"
    # Several different answers are all printed; the first shortest
    # ground singleton alone carries a word of choices.
    siblings = start + ('(transform a (take (p 0)) (make (chosen z))) '
                        '(transform b (take (p 0)) (make (chosen a))) '
                        '(transform c (take (p 0)) (make (chosen $x))) '
                        '(transform d (take (p 0)) (make (chosen b) noise))')
    combined, info = observe(binary, path, siblings, "outcomes=chosen,record=steps")
    assert len(combined) == 5 and combined[-1] == ("steps", ("0", '"a"')), combined
    assert info["finished"] == "true" and info["other-outcomes"] == "0"
    replay, _ = observe(binary, path, siblings + display(combined[-1]), "first=chosen,replay=steps")
    assert replay == [("selected", ("chosen", "z")), ("checked", "steps")], replay
    # Two distinct rule instances can yield one state. Either citation
    # for that state is sound. A third enabled rule reaches another state.
    peers = start + ('(transform a (take (p 0)) (make (chosen z))) '
                     '(transform b (take (p 0)) (make (chosen z))) '
                     '(transform c (take (p 0)) (make (chosen other)))')
    for label in ('a', 'b', 'c', 'missing'):
        read, _ = observe(binary, path, peers + f'(steps (0 "{label}"))', 'first=chosen,replay=steps')
        assert read == (replay if label in ('a', 'b') else [('invalid', 'steps')]), (label, read)
    no_trace, info = observe(binary, path, "(step one) (chosen $a)", "outcomes=chosen,record=steps")
    assert len(no_trace) == 1 and no_trace[0][0] == "outcome" and info["finished"] == "true"
    for bad in ("outcomes=chosen,replay=steps", "shortest=", "shortest=x,first=y", "first=y,shortest=x", "shortest=x,outcomes=y",
                "outcomes=x,shortest=y", "shortest=x,shortest=y", "shortest=bad head",
                "outcomes=", "outcomes=a,outcomes=b", "outcomes=a,observe=final", "outcomes=a,first=b",
                "first=", "first=x,first=y", "first=x,observe=run",
                "first=x,schedule=rotating", "first=bad head"):
        observe(binary, path, start, bad, invalid=True)
    print(f"PASS: {count} directed graphs, growth, low budget, non-singletons and argument checks")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    with TemporaryDirectory() as work:
        run(cli.parse_args().binary.resolve(), Path(work) / "goal.tcalc")
