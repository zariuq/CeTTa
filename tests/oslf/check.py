"""Native OSLF checks independent of a MeTTa evaluator or a Lean installation."""
import argparse
import itertools
import json
from pathlib import Path
import subprocess
import tempfile


def run(*words, stdin=None, ok=True):
    result = subprocess.run(words, text=True, input=stdin, capture_output=True, timeout=90)
    assert result.returncode == (0 if ok else 2), (words, result.returncode, result.stderr)
    return result.stdout if ok else result.stderr


def graph_checks(binary, folder):
    """Compare nested fixed points against independent finite set iteration."""
    states = {"A", "B", "C"}
    pairs = list(itertools.product(sorted(states), repeat=2))
    total = 0
    for mask in [0, 1, 2, 5, 6, 12, 14, 33, 66, 70, 73, 84, 98, 231, 443, 511]:
        edges = [(x, y) for i, (x, y) in enumerate(pairs) if mask & (1 << i)]
        terms = " ".join(f'"{x}" . |- : S;' for x in sorted(states))
        rules = " ".join(f'R{i} : "{x}" ~> "{y}";' for i, (x, y) in enumerate(edges))
        source = folder / "Network.module"
        source.write_text(f"Module Network {{ Theory G() {{ Types {{ S; }} Terms {{ {terms} }} "
                          f"Rewrites {{ {rules} }} }} theory G() }}")

        def dia(s):
            return {x for x, y in edges if y in s}

        def box(s):
            return states - dia(states - s)

        def fix(s, step):
            while (new := step(s)) != s:
                s = new
            return s
        queries = {
            "(mu X (or (is B) (dia X)))": fix(set(), lambda s: {"B"} | dia(s)),
            "(nu X (dia X))": fix(states, dia),
            "(mu X (box X))": fix(set(), box),
            "(nu X (mu Y (or (and (is B) (dia X)) (dia Y))))":
                fix(states, lambda s: fix(set(), lambda z: ({"B"} & dia(s)) | dia(z))),
            "(nu X (and (mu Y (or (is B) (dia Y))) (box X)))":
                fix(states, lambda s: fix(set(), lambda z: {"B"} | dia(z)) & box(s)),
            "(before (is C))": {y for x, y in edges if x == "C"},
            "(alwaysBefore (is A))": states - {y for x, y in edges if x != "A"},
            "(atLeast 2 top)": {s for s in states if sum(x == s for x, y in edges) >= 2},
        }
        rows = [(q, x, x in answer) for q, answer in queries.items() for x in sorted(states)]
        data = "".join(f"{q} | {x} | 16\n" for q, x, _ in rows)
        out = run(*binary, "--batch", source, stdin=data).splitlines()
        assert len(rows) == len(out)
        for (q, x, yes), result in zip(rows, out):
            assert json.loads(result)["answer"] == ("established" if yes else "refuted"), (edges, x, q, result)
        total += len(rows)
    print(f"{total} finite graph verdicts agree with set iteration")


def protocol_checks(binary, cesta, folder):
    source = Path("cesta/protocols/CallOnce.module")
    perform = "(built Call_perform top)"
    once = f"(mu Y (or {perform} (dia Y)))"
    twice = f"(mu X (or (and {perform} (dia {once})) (dia X)))"
    for mutated in (False, True):
        # Both plans pass Cesta's local permissions. One requests permission
        # again after the effect and may call it a second time.
        if mutated:
            original = source.read_text()
            source = folder / "Twice.module"
            source.write_text(original.replace("(Call perform (Return answered)",
                "(Call perform (Call permit (Call perform (Return answered) (Return resource_failure)) "
                "(Return resource_failure))"))
            assert source.read_text() != original
        plan = folder / "flow.plan"
        plan.write_text(run(cesta, "protocol", "plan", source, "Protocols"))
        module = folder / "Flow.module"
        module.write_text(run(*binary, "--protocol", plan))
        assert json.loads(run(*binary, module, once, "Start", "16"))["answer"] == "established"
        result = json.loads(run(*binary, module, twice, "Start", "16"))
        assert result["answer"] == ("established" if mutated else "refuted"), result
    print("Cesta plans distinguish a single effect from a second permitted call")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("oslf", type=Path)
    parser.add_argument("cesta", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    binary = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    root = Path("tests/tcalc/modules")
    coins = root / "oslf/Coins.module"
    lam = root / "gslt/FullLambda.module"
    levels = root / "oslf/Levels.module"
    spinner = root / "oslf/Spinner.module"

    def ask(file, query, term, *settings):
        return [json.loads(row) for row in run(*binary, file, query, term, *settings).splitlines()]

    image = json.loads(run(*binary, "--ntt", coins))
    assert [(r["source"], r["target"]) for r in image["rules"]] == [("Coin", "Side")] * 3
    assert image["rules"][-1]["holes"] == [{"path": [0], "sort": "Side"}]
    assert image["transform"] == run(*binary, "--transform", coins)
    assert image["coverage"]["adequacy_claimed"] is False
    scoped = Path("tests/oslf/ScopedOutput.module")
    for k, wanted in [(1, "established"), (0, "refuted")]:
        target = f"(Lam (lam (Lam (lam (bvar {k})))))"
        result = ask(scoped, f"(dia (is {target}))", "(Lam (lam (f (bvar 0))))", "4")[0]
        assert result["answer"] == wanted and "(lam ^1)" in result["observations"][0]["edges"][0]
    assert ask(coins, "(dia (is T))", "(Show T)")[0]["answer"] == "established"
    assert ask(coins, "(box (is H))", "Toss")[0]["answer"] == "refuted"
    assert ask(coins, "(before top)", "Z")[0]["answer"] == "refuted"
    assert ask(coins, "(atLeast 2 top)", "Toss")[0]["answer"] == "established"
    assert ask(coins, "(someOf Coin (box bot))", "Toss")[0]["answer"] == "refuted"
    assert ask(coins, "(everyOf Coin (dia top))", "Toss")[0]["answer"] == "established"
    assert ask(coins, "(box bot)", "Toss", "1", "work=5")[0]["answer"] == "suspended"
    assert ask(coins, "(dia top)", "Toss", "1", "work=5")[0]["answer"] == "suspended"
    partial = ask(coins, "(dia top)", "Toss", "1", "work=19")[0]
    assert partial["answer"] == "established" and not partial["observations"][0]["complete"]
    assert len(partial["observations"][0]["edges"]) == 1
    for q, p in [("top", "(Show Z)"), ("top", "(bvar 0)"), ("(dia (rule Bogus) top)", "H"),
                 ("(mu X (not X))", "Toss"), ("(mu X Y)", "Toss"), ("(and top)", "H")]:
        assert "refused" in run(*binary, coins, q, p, ok=False)
    reach = "(mu X (or (is High) (dia X)))"
    resumed = ask(levels, reach, "Low", "0", "1", "2")
    assert [r["answer"] for r in resumed] == ["suspended", "suspended", "established"]
    assert resumed[-1] == ask(levels, reach, "Low", "2")[0]
    assert ask(levels, "(box bot)", "High")[0]["answer"] == "established"
    assert ask(levels, "(alwaysBefore bot)", "High")[0]["answer"] == "refuted"
    assert ask(spinner, "(nu X (dia X))", "Loop")[0]["answer"] == "established"
    [total] = ask(spinner, "(nu X (dia X))", "(Grow Z)")
    assert total["answer"] == "established" and total["serial_sort"] == "State"
    recurrence = "(nu X (mu Y (or (and (is Loop) (dia X)) (dia Y))))"
    [escaping] = ask(spinner, recurrence, "(Grow Z)", "3")
    assert escaping["answer"] == "refuted"
    assert escaping["inductive_prefix"]["pattern"] == ["Grow", None]
    assert escaping["inductive_prefix"]["rules"]["Growth"] == "preserves"
    assert ask(spinner, recurrence, "Loop", "3")[0]["answer"] == "established"
    triple = "(Lam (lam (App (App (bvar 0) (bvar 0)) (bvar 0))))"
    [growing] = ask(lam, "(nu X (dia X))", f"(App {triple} {triple})")
    assert growing["answer"] == "established" and "reactive_embedding" in growing
    assert ask(lam, "(dia (under LamBody (rule Beta)) (is (Lam (lam (bvar 0)))))",
               "(Lam (lam (App (Lam (lam (bvar 0))) (bvar 0))))")[0]["answer"] == "established"
    assert ask(lam, "(dia (in h (App (fvar h) Ok) any) (is Ok))", "(Lam (lam (bvar 0)))")[0]["answer"] == "established"
    rho = root / "gslt/ImportingRho.module"
    allocation = root / "gslt/RhoWithNew.module"
    comm = "(bag (PInput (NQuote PZero) (lam PZero)) (POutput (NQuote PZero) PZero))"
    assert ask(rho, "(dia (is PZero))", comm)[0]["answer"] == "established"
    assert ask(allocation, "(dia top)", f"(Config World0 {comm})")[0]["answer"] == "established"
    fresh = "(Config World0 (PNew (lam PZero)))"
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        folder = Path(directory)
        # RhoWithNew declares a supplier. Only the same rules without it leave freshness open.
        (folder / "Rho.module").write_text((allocation.parent / "Rho.module").read_text())
        bare = folder / allocation.name
        bare.write_text("\n".join(line for line in allocation.read_text().splitlines() if "Strategy Supply" not in line))
        for q, result in [("(dia top)", "established"), ("(box bot)", "refuted")]:
            assert ask(allocation, q, fresh)[0]["answer"] == result
            [unresolved] = ask(bare, q, fresh)
            assert unresolved["answer"] == "suspended" and not unresolved["observations"][0]["complete"]
        base = folder / "base"
        base.mkdir()
        (base / "Leaf.module").write_text(levels.read_text())
        (base / "Mid.module").write_text('import "Leaf.module" as l\n'
                                        'Module Middle { Theory T() { l.Levels() } theory T() }')
        outer = folder / "Outer.module"
        outer.write_text('/- nested relative imports -/\nimport "base/Mid.module" as m\n'
                         'Module Outer { theory m.T() }')
        assert ask(outer, reach, "Low")[0]["answer"] == "established"
        (base / "Leaf.module").write_text('import "../Outer.module" as o\n' + levels.read_text())
        assert "cyclic" in run(*binary, "--ntt", outer, ok=False)
        vocabulary = folder / "Predicates.module"
        vocabulary.write_text(run(*binary, "--ntt-module", coins))
        signature = {r["head"]: r for r in json.loads(run(*binary, "--ntt", vocabulary))["constructors"]}
        assert signature["dia:Reveal"]["arguments"][0]["sort"] == "PredSide"
        assert signature["dia:Reveal"]["result"] == "PredCoin"
        assert signature["alwaysBefore:Reveal"]["result"] == "PredSide"
        assert signature["nu:Coin"]["arguments"][0]["binds"] == "PredCoin"
        if args.host:
            proof = folder / "check.tcalc"
            [report] = ask(coins, "(dia top)", "Toss")
            for edge in report["observations"][0]["edges"]:
                assert edge.startswith("(edge (prove ") and edge.endswith(")")
                claim = edge[6:-1]
                program = image["transform"] + f"(check-proof {claim})\n"
                proof.write_text(program)
                assert run(binary[0], "--lang", "tcalc", proof).startswith("(proof checked ")
                wrong = claim.replace("TossH", "TossT") if "TossH" in claim else claim.replace("TossT", "TossH")
                proof.write_text(image["transform"] + f"(check-proof {wrong})\n")
                assert run(binary[0], "--lang", "tcalc", proof).startswith("(proof invalid-witness ")
        changed = folder / "Coins.module"
        changed.write_text(coins.read_text().replace('TossT : "Toss" ~> "T"', 'TossT : "Toss" ~> "H"'))
        duplicate = ask(changed, "(atLeast 2 top)", "Toss")[0]
        assert duplicate["answer"] == "refuted" and len(duplicate["observations"][0]["edges"]) == 2, duplicate
        assert ask(changed, "(dia (rule TossT) (is H))", "Toss")[0]["answer"] == "established"
        changed.write_text(coins.read_text().replace('"Reveal" . s:Side |- "Show"(s) ~> s;', ''))
        assert ask(changed, "(everyOf Coin (dia top))", "Toss")[0]["answer"] == "refuted"
        assert ask(changed, "(someOf Coin (box bot))", "Toss")[0]["answer"] == "established"
        changed.write_text(coins.read_text().replace('"Reveal" . s:Side', '"Reveal" . s:Nat'))
        assert "inconsistently sorted" in run(*binary, "--ntt", changed, ok=False)
        changed.write_text(lam.read_text().replace('~> [argument/#0]body', '~> "Err"'))
        assert ask(changed, "(nu X (and (isNot Err) (box X)))", "(App (Lam (lam Ok)) Ok)")[0]["answer"] == "refuted"
        graph_checks(binary, folder)
        protocol_checks(binary, args.cesta.resolve(), folder)
    print("native OSLF admission, coverage, mutations, binders and budgets passed")


if __name__ == "__main__":
    main()
