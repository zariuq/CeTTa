"""Inductive bounds on infinite graphs and mutations breaking closure."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from independent import finite, forms


def records(command, source, rows):
    data = "".join(f"{query} | {subject} | {depth}\n" for query, subject, depth in rows)
    run = subprocess.run([*command, "--batch", source, "threads=3"], input=data,
                         capture_output=True, text=True, timeout=90)
    assert run.returncode == 0, (source, run.stderr)
    results = [json.loads(line) for line in run.stdout.splitlines()]
    assert len(rows) == len(results)
    return results


def natural(n, value="Base"):
    return value if not n else f"(Next {natural(n-1, value)})"


def syntax(n, value='"Base"'):
    return value if not n else f'"Next"({syntax(n-1, value)})'


def counters(command, folder):
    """Fold only the infinite tail above the last exceptional transition."""
    queries = [
        "(reach Final)", "(reach Final Other)",
        "(mu X (or (is Final) (dia X)))",
        "(nu X (and (isNot Final) (box X)))",
        "(mu X (or (is Other) (atLeast 2 X)))",
        "(nu X (and (isNot Other) (allButFewer 2 X)))",
        "(nu X (mu Y (or (and (is Final) (dia X)) (dia Y))))",
        "(mu X (nu Y (and (or (isNot Final) (box X)) (box Y))))",
        "(nu X (and (isNot Final) (not (dia (not X)))))",
    ]
    formulas = [forms(query)[0] for query in queries]
    source = folder / "Actions.module"
    tail, checks, certificates = 7, 0, 0
    for stride in (1, 2):
        for stop in range(5):
            for jump in (False, True):
                rules = [
                    f'"Move" . n:N |- "Tick"(n) ~> "Tick"({syntax(stride, "n")});',
                    f'Finish : "Tick"({syntax(stop)}) ~> "Final";',
                    'Again : "Final" ~> "Final";',
                ]
                edges = {i: {min(tail, i + stride)} for i in range(tail+1)}
                edges[stop].add("Final")
                edges["Final"] = {"Final"}
                if jump:
                    rules.append('Reset : "Tick"(' + syntax(tail-1) + ') ~> "Tick"("Base");')
                    edges[tail-1].add(0)
                source.write_text('Module Actions { Theory Flow() { Types { N; State; } Terms { '
                                  '"Base" . |- : N; "Next" . n:N |- : N; "Tick" . n:N |- : State; '
                                  '"Final" . |- : State; "Other" . |- : State; } Rewrites { '
                                  + " ".join(rules) + ' } } theory Flow() }')
                rows = [(query, f"(Tick {natural(n)})", 0) for n in range(tail+1) for query in queries]
                results = records(command, source, rows)
                for pos, result in enumerate(results):
                    n, query = divmod(pos, len(queries))
                    want = finite(edges, formulas[query], n)
                    if result["answer"] != "suspended":
                        assert (result["answer"] == "established") == want, (
                            stride, stop, jump, n, rows[pos], result, want)
                    if "inductive_prefix" in result:
                        proof = result["inductive_prefix"]
                        assert proof["rules"]["Move"] == "preserves"
                        assert proof["rules"]["Finish"] == "disjoint"
                        assert n > (tail-1 if jump else stop)
                        certificates += 1
                    if n > (tail-1 if jump else stop):
                        assert "inductive_prefix" in result, (stride, stop, jump, n, rows[pos], result)
                    checks += 1
    print(f"{checks} counter queries checked against finite tail models, {certificates} prefix proofs")


def controls(command, folder):
    root = Path("tests/tcalc/modules")
    source = folder / "Change.module"
    spinner = (root / "oslf/Spinner.module").read_text()
    recurrence = "(nu X (mu Y (or (and (is Loop) (dia X)) (dia Y))))"
    source.write_text(spinner.replace("Rewrites {", 'Rewrites { Wake : "Grow"("S"("S"("Z"))) ~> "Loop";'))
    early, late = records(command, source, [(recurrence, "(Grow Z)", n) for n in (1, 6)])
    assert early["answer"] == "suspended" and late["answer"] == "established"
    assert "inductive_prefix" not in early

    def change(terms, rules, query, subject, want):
        source.write_text('Module Change { Theory Flow() { Types { T; } Terms { '
                          '"A" . |- : T; "B" . |- : T; "Final" . |- : T; ' +
                          terms + ' } Rewrites { ' + rules + ' } } theory Flow() }')
        early, late = records(command, source, [(query, subject, n) for n in (0, 4)])
        assert early["answer"] == "suspended" and "inductive_prefix" not in early, early
        assert late["answer"] == want, late

    change('"Wrap" . z:T |- : T;', 'Start : "A" ~> "B"; Stop : "Wrap"("B") ~> "Final"; '
           'Inside : if x ~> y then "Wrap"(x) ~> "Wrap"(y);',
           "(reach Final)", "(Wrap A)", "established")
    change('"Pair" . x:T, y:T |- : T;', 'Swap : "Pair"(x,y) ~> "Pair"(y,x); '
           'Stop : "Pair"("B","A") ~> "Final";', "(reach Final)", "(Pair A B)", "established")
    change('"Pair" . x:T, y:T |- : T;', 'Copy : "Pair"(x,y) ~> "Pair"(y,y); '
           'Stop : "Pair"(x,x) ~> "Final";', "(reach Final)", "(Pair A B)", "established")
    early, late = records(command, root / "gslt/FullLambda.module",
                          [("(reach Ok)", "(App (Lam (lam (bvar 0))) Ok)", n) for n in (0, 2)])
    assert early["answer"] == "suspended" and late["answer"] == "established"
    previous, actual = records(command, root / "oslf/Spinner.module",
                               [("(mu X (before (is Loop)))", "(Grow Z)", n) for n in (0, 1)])
    assert "inductive_prefix" not in previous and actual["answer"] == "established"
    wrapped, actual = records(command, root / "oslf/Courier.module",
                              [("(mu X (dia (in h (Fwd A (fvar h)) any) (is (Send (Next A) Nil))))",
                                "Nil", n) for n in (0, 1)])
    assert "inductive_prefix" not in wrapped and actual["answer"] == "established"
    print("Escapes, active children, swaps, repeated inputs, scope, contexts and predecessors passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    command = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    with TemporaryDirectory() as work:
        counters(command, Path(work))
        controls(command, Path(work))


if __name__ == "__main__":
    main()
