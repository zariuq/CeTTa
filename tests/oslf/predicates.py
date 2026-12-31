"""Run closed terms of each generated predicate language as questions."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import tempfile

from readings import BASE, PUBLIC, get, send
from spatial import bag, vote
from structural import run


def queries(cmd, module, rows, folder, *options):
    source = folder / "NativeTypes.module"
    source.write_text(run(cmd, "--ntt-module", module))

    # Type-check the predicate terms independently as subjects of the
    # published .module, including the two different kinds of binders.
    terms = "".join(f"(typed {sort}) | {q} | 0\n" for q, _, sort, _ in rows)
    checks = run(cmd, "--batch", source, data=terms)
    assert len(checks.splitlines()) == len(rows)
    assert all(json.loads(r)["answer"] == "established" for r in checks.splitlines()), checks[:500]
    data = "".join(f"{q} | {s} | 4\n" for q, s, _, _ in rows)
    parallel = run(cmd, "--batch", module, "threads=4", *options, data=data)
    assert parallel == run(cmd, "--batch", module, *options, data=data)
    answers = [json.loads(row) for row in parallel.splitlines()]
    assert len(answers) == len(rows)
    for (q, term, sort, holds), info in zip(rows, answers):
        assert info["predicate_sort"] == sort
        assert info["answer"] == ("established" if holds else "refuted"), (module, q, term, info)
        if "(lam " in q:
            assert info["input"]["formula"].strip() == q
            assert info["input"]["subject"].strip() == term
    return answers


def coins(cmd, folder):
    module = Path("tests/tcalc/modules/oslf/Coins.module")
    rows = [
        ("(dia:TossT built:T)", "Toss", "PredCoin", True),
        ("(box:TossH built:T)", "Toss", "PredCoin", False),
        ("(before:TossT built:Toss)", "T", "PredSide", True),
        ("(alwaysBefore:TossT everyBuilt:Toss)", "T", "PredSide", False),
        ("(dia:Reveal built:T)", "(Show T)", "PredCoin", True),
        ("(nu:Side (lam X (bvar 0)))", "H", "PredSide", True),
        ("(mu:Side (lam X (bvar 0)))", "H", "PredSide", False),
    ]
    answers = queries(cmd, module, rows, folder)
    assert "TossT" in answers[0]["observations"][0]["edges"][0]
    assert any(o["direction"] == "backward" for o in answers[2]["observations"])
    for q, term in [("(dia:TossT top:Coin)", "Toss"), ("(before:TossH top:Side)", "H"),
                    ("(mu:Coin (lam X (bvar 1)))", "Toss"), ("(or:Side top:Coin bot:Side)", "T"),
                    ("(built:Show top:Coin)", "Toss"), ("(dia:TossT top:Side)", "H"),
                    ("(nu:Coin (lam x (not (bvar 0))))", "Toss")]:
        assert "at byte" in run(cmd, module, q, term, ok=False)
    print("Generated modalities respect both endpoints, direction, labels, positivity and subject sort")


def binders(cmd, folder):
    lam = Path("tests/tcalc/modules/gslt/FullLambda.module")
    reaches_outer = ("(built:Lam (lam outer (mu:Term (lam X (or:Term (bound:Term (bvar 1)) "
                     "(built:Lam (lam inner (bvar 1))))))))")
    excludes_outer = ("(everyBuilt:Lam (lam outer (nu:Term (lam X (and:Term (notBound:Term (bvar 1)) "
                      "(everyBuilt:Lam (lam inner (bvar 1))))))))")
    rows = []
    for depth in range(1, 10):
        for index in range(depth):
            subject = f"(bvar {index})"
            for j in range(depth):
                subject = f"(Lam (lam name{j} {subject}))"
            rows.append((reaches_outer, subject, "PredTerm", index+1 == depth))
            rows.append((excludes_outer, subject, "PredTerm", index+1 != depth))
    queries(cmd, lam, rows, folder)
    for q in ["(bound:Term (bvar 0))", "(built:Lam (lam x (bvar 0)))",
              "(nu:Term (lam X (bound:Term (bvar 0))))",
              "(built:Lam (lam x (mu:Term (lam P (bound:Term (bvar 0))))))"]:
        assert "at byte" in run(cmd, lam, q, "Ok", ok=False)
    typed_input = ("(built:PInput top:Name (lam outer (built:PInput top:Name "
                   "(lam inner (built:PDrop (bound:Name (bvar 1)))))))")
    communicating = bag(get(PUBLIC, "(PDrop (bvar 0))"), send(PUBLIC))
    rho_rows = [
        (typed_input, get(PUBLIC, get(PUBLIC, "(PDrop (bvar 1))")), "PredProc", True),
        (typed_input, get(PUBLIC, get(PUBLIC, "(PDrop (bvar 0))")), "PredProc", False),
        ("(dia:Comm empty:PPar)", communicating, "PredProc", True),
        ("(split:PPar nonEmpty:PPar nonEmpty:PPar)", communicating, "PredProc", True),
        ("(everySplit:PPar empty:PPar empty:PPar)", communicating, "PredProc", False),
        ("(single:PPar empty:PPar)", "PZero", "PredProc", True),
    ]
    queries(cmd, BASE, rho_rows, folder, "reflect=Comm")
    assert json.loads(run(cmd, BASE, rho_rows[2][0], communicating))["answer"] == "refuted"
    print(f"{len(rows)} recursive scope tests, nested receivers and reflective delivery passed")


def spatial(cmd, folder):
    module = Path("tests/oslf/Collections.module")
    rows = [
        ("(split:Unique (single:Unique built:A) (single:Unique built:A))", "(set A)", "PredRegistry", True),
        ("(split:Bag (single:Bag built:A) (single:Bag built:A))", "(bag A)", "PredStock", False),
        ("(split:Queue (single:Queue built:A) (single:Queue built:B))", "(vec B A)", "PredStream", False),
        ("(built:Seen (single:Seen built:A))", "(Seen (set A))", "PredSnapshot", True),
        ("(built:Seen (single:Saved built:A))", "(Seen (set A))", "PredSnapshot", True),
        ("(built:Pending (single:Pending built:B))", "(Pending (bag A))", "PredSnapshot", False),
        ("(single:Seen built:A)", "(set A)", "PredSetOfItem", True),
    ]
    queries(cmd, module, rows, folder)
    assert "at byte" in run(cmd, module, "(built:Seen empty:Pending)", "(Seen (set))", ok=False)
    conflicting = folder / "Conflict.module"
    conflicting.write_text(module.read_text().replace("Types {", "Types { SetOfItem;"))
    q, subject, _, yes = rows[-1]
    queries(cmd, conflicting, [(q, subject, "PredWrappedSetOfItem", yes)], folder)
    print("Wrapped and bare predicate sorts resolve their own collection algebras")


def judgments(cmd, folder):
    module = Path("tests/gslt/Claims.module")
    nested = ("(holds:Expr (lam a (judges:equal (value:Abs (lam x (lam y (value:Pair a x)))) "
              "(value:Abs (lam u (lam v (value:Pair value:One u)))))))")
    token = '(holds:Expr (lam e (judges:equal e (value:Token "a|b" -4 (vec value:One value:Two)))))'
    number = '(holds:Index (lam i (judges:equal (value:Token "k" i (vec)) (value:Token "k" -4 (vec)))))'
    text = '(holds:Text (lam w (judges:equal (value:Token w 0 (vec)) (value:Token "abc" 0 (vec)))))'
    rows = [
        (nested, "One", "PredExpr", True),
        (nested.replace("value:One u", "value:One v"), "One", "PredExpr", False),
        (nested, "Two", "PredExpr", False),
        ("(holds:Expr (lam a (judges:self (lam x x))))", "One", "PredExpr", True),
        ("(holds:Expr (lam a (judges:self (lam x a))))", "One", "PredExpr", False),
        ("(holds:Expr (lam s (judges:two s s)))", "(Pair Two One)", "PredExpr", True),
        ("(holds:Expr (lam s (judges:two s value:One)))", "Two", "PredExpr", False),
        ("(holds:Expr (lam e (judges:contains (bag e e value:Two))))", "One", "PredExpr", True),
        ("(holds:Expr (lam e (judges:contains (bag e value:Two))))", "One", "PredExpr", False),
        ("(holds:BagOfExpr (lam b (judges:contains b)))", "(bag One Two One)", "PredBagOfExpr", True),
        (token, '(Token "a|b" -4 (vec One Two))', "PredExpr", True),
        (token, '(Token "a|b" -4 (vec Two One))', "PredExpr", False),
        (number, "-004", "PredIndex", True),
        (text, '"abc"', "PredText", True),
    ]
    answers = queries(cmd, module, rows + [(q.replace("holds:", "notHolds:"), s, t, not yes)
                                          for q, s, t, yes in rows], folder)
    for left, right in zip(answers, answers[len(rows):]):
        assert left["judgment_observations"] == right["judgment_observations"]
    assert "^1" in answers[0]["judgment_observations"][0]["goal"]
    for bad in ["(holds:Expr (lam x (judges:equal x top:Expr)))",
                "(holds:Index (lam i (judges:two i i)))",
                "(holds:Expr (lam x (judges:equal x (bvar 1))))",
                "(holds:Expr (lam x (judges:self x)))",
                "(mu:Expr (lam p (notHolds:Expr (lam x (judges:two p x)))))"]:
        assert "at byte" in run(cmd, module, bad, "One", ok=False)

    # One claim can be a question about programs or about their types.
    relay = Path("langdef/relay/Dependent.module")
    has_nat = "(holds:Term (lam e (judges:has e value:Nat)))"
    identity = "(Lam Nat (lam a a))"
    pairs = [
        (has_nat, "Zero", "(judges (has ? Nat))", True),
        (has_nat.replace("value:Nat", "value:Bool"), "Zero", "(judges (has ? Bool))", False),
        ("(holds:Term (lam a (judges:has value:Zero a)))", "Nat", "(judges (has Zero ?))", True),
        ("(holds:Term (lam e (judges:has e (value:Pi value:Nat (lam k value:Nat)))))",
         identity, "(judges (has ? (Pi Nat (lam k Nat))))", True),
        ("(holds:Term (lam e (judges:openAt value:Here e value:Nat (lam a a))))",
         identity, "(judges (openAt Here ? Nat (lam a a)))", True),
    ]
    typed = queries(cmd, relay, [(q, s, "PredTerm", yes) for q, s, _, yes in pairs], folder)
    direct = "".join(f"{p} | {s} | 4\n" for _, s, p, _ in pairs)
    for row, raw in zip(typed, run(cmd, "--batch", relay, data=direct).splitlines(), strict=True):
        assert row["judgment_observations"] == json.loads(raw)["judgment_observations"]
    for q in (has_nat, has_nat.replace("holds:", "notHolds:")):
        record = json.loads(run(cmd, relay, q, "Zero", "work=2"))
        assert record["answer"] == "suspended" and "judgment-search" in record["limits"]
    print("Sorted judgment predicates preserve nested binders, mixed ports, proof reports and incomplete search")


def ballots(cmd, folder, carrier, op):
    def quorum(value, dual=False):
        single, built, split = (("everySingle", "everyBuilt", "everySplit") if dual else
                                ("single", "built", "split"))
        join = "and" if dual else "or"
        clauses = []
        for pair in combinations(("Ann", "Ben", "Cid"), 2):
            q = ("bot" if dual else "top") + ":" + carrier
            for name in pair:
                cast = f"({built}:Vote {built}:{name} {built}:{value})"
                q = f"({split}:{op} ({single}:{op} {cast}) {q})"
            clauses.append(q)
        x, y, z = clauses
        return f"({join}:{carrier} {x} ({join}:{carrier} {y} {z}))"

    yes, no = quorum("Yes"), quorum("No")
    both = f"(and:{carrier} {yes} {no})"
    lost = f"(and:{carrier} {yes} (dia:Change {quorum('Yes', True)}))"
    a, b, c = map(vote, ["Ann", "Ben", "Cid"])
    x, y = vote("Ben", "No"), vote("Cid", "No")
    cases = [(yes, bag(a, c), True), (yes, bag(a, x), False), (yes, bag(a, x, c), True),
             (both, bag(a, x, c), False), (both, bag(a, b, x, y), True), (lost, bag(a, c), True),
             (yes, bag(a, a), False)]
    module = "tests/oslf/" + ("Votes" if carrier == "Space" else "Ballots") + ".module"
    queries(cmd, module, [(q, s, "Pred" + carrier, bit) for q, s, bit in cases], folder)
    print(f"Generated {carrier} predicates distinguish quorums, two copies and a change of vote")


def collection_arguments(cmd, folder):
    module = "tests/gslt/BatchScopes.module"
    current = "(Read (bag Ann Bob Ann) Bob)"
    rows = [
        ("(built:Reply (lam x (bound:BagOfPerson x)))", "(Reply (lam b b))", "PredBallot", True),
        ("(built:Reply (lam x (bound:BagOfPerson x)))", "(Reply (lam b (bag)))", "PredBallot", False),
        ("(holds:Ballot (lam x (judges:copy (lam v v))))", current, "PredBallot", True),
        ("(holds:Ballot (lam x (judges:copy (lam v (bag)))))", current, "PredBallot", False),
        ("(dia:Accept (built:Count nonEmpty:BagOfPerson built:Bob))", current, "PredBallot", True),
    ]
    queries(cmd, module, rows, folder)
    # This theory has an unrelated authored sort called VecOfPerson.
    rows = [
        ("(built:Fill (lam x (bound:BagOfWrappedVecOfPerson x)) "
         "(single:BagOfWrappedVecOfPerson (single:WrappedVecOfPerson built:Ann)))",
         f"(Fill (lam v v) (bag (vec {person})))", "PredBallot", person == "Ann")
        for person in ("Ann", "Bob")
    ]
    queries(cmd, module + "#Routes", rows, folder)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    command = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        folder = Path(directory)
        coins(command, folder)
        binders(command, folder)
        collection_arguments(command, folder)
        spatial(command, folder)
        judgments(command, folder)
        ballots(command, folder, "Box", "Box")
        ballots(command, folder, "Space", "Par")


if __name__ == "__main__":
    main()
