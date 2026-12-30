"""Small languages whose answers are worked out by hand."""
import argparse
import json
from pathlib import Path

from proof import ask
from structural import run

SOURCE = "tests/oslf/SmallLanguages.module"
IDLE = " ".join("(Idle " + "(S " * n + "Z" + ")" * n + ")" for n in range(14))
YES, NO, OPEN = "established", "refuted", "suspended"

ANSWERS = [
    # A question about the state holds at every spelling of it.
    *[(theory, q, t, want) for theory in ("Written", "Quoted") for q, t, want in (
        ("(judges (good ?))", "A", YES), ("(judges (good ?))", "C", YES), ("(judges (good ?))", "B", NO),
        ("(judges (bad ?))", "A", YES), ("(dia (judges (good ?)))", "B", YES),
        ("(dia (is Yes))", "(Test A)", YES), ("(dia (is No))", "(Test A)", YES), ("(dia (is No))", "(Test B)", YES),
        ("(dia (is Yes))", "(Test B)", NO))],
    # Without the law A is only bad.
    ("Apart", "(judges (good ?))", "A", NO), ("Apart", "(judges (bad ?))", "A", YES),
    ("Apart", "(judges (bad ?))", "C", NO), ("Apart", "(dia (is Yes))", "(Test A)", NO),
    ("Below", "(built Lam (body (dia top)))", "(Lam (lam x (F x)))", YES),
    ("Below", "(built Lam (body (box bot)))", "(Lam (lam x (F x)))", NO),
    ("Below", "(built Lam (body (dia top)))", "(Lam (lam x (G x)))", NO),
    ("Catch", "(built Lam (body (dia (in h (Lam (lam y (Same (fvar h) y))) (rule Under)) "
              "(built Lam (body (is (A)))))))", "(Lam (lam x x))", NO),
    ("Before", "(before top)", "(G A)", YES), ("Before", "(before top)", "(G B)", NO),
    ("Before", "(before top)", "A", NO),
    ("Compared", "(dia (is Yes))", "(Same A C)", YES), ("Compared", "(dia (is Yes))", "(Same A B)", NO),
    ("Compared", "(dia (is No))", "(Pair A B)", YES), ("Compared", "(dia (is No))", "(Pair B B)", NO),
    # A is equal to C, and these two differ as they are written.
    ("Compared", "(dia (is No))", "(Pair A A)", YES),
    ("Supplied", "(is (Pair C B))", "A", YES),
    ("Members", "(dia (is Done))", "(Two (Bag (bag B)) (Bag (bag C)))", YES),
    ("Members", "(dia (is Done))", "(Two (Bag (bag B)) (Bag (bag A C)))", NO),
    ("Around", "(dia (is Done))", "(Open (lam a (Two (Bag (bag B)) (Bag (bag C)))))", YES),
    ("Soup", "(dia top)", f"(bag A B {IDLE})", YES),
    ("Unit", "(dia top)", "(bag A B)", YES),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    cmd = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    for theory, question, subject, want in ANSWERS:
        ask(cmd, f"{SOURCE}#{theory}", question, subject, want, rounds=5)
    # Both orders of the conditions give the same program, up to the order of its lines.
    programs = [run(cmd, "--transform", f"{SOURCE}#{theory}") for theory in ("Fresh", "FreshTurned")]
    assert [p.count("(fresh ") for p in programs] == [2, 2], programs
    for theory in ("BothSides", "BothSidesDeclared"):
        ask(cmd, f"{SOURCE}#{theory}", "(dia (is Yes))", "(Test A)", OPEN)
    # A Strategy block says how to search. The questions are about the theory without it.
    lean = "langdef/lean/LeanComputation.module#Observations"
    ask(cmd, lean, "(judges (type ? (lean:sort (lean:succ lean:zero))))", "(lean:sort lean:zero)", YES, rounds=3)
    # The size of a term counts as work, so thirty doublings end with an answer.
    record = json.loads(run(cmd, f"{SOURCE}#Doubling", "(nu X (dia X))", "(F A)", "30", "work=1000"))
    assert record["answer"] in (YES, OPEN), record
    print(f"{len(ANSWERS) + 5} answers in small languages agree with the ones worked out by hand")


if __name__ == "__main__":
    main()
