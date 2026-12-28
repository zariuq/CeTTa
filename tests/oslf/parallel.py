"""Look for arrival-order leaks in independent queries and diagnostics."""
from pathlib import Path
import argparse
import random
import subprocess
import tempfile

from spatial import bag, vote, quorum


def exercise(cmd, module, settings, rows, widths):
    def run(lines, workers, failures=0):
        proc = subprocess.run([*cmd, "--batch", module, *settings, f"threads={workers}"],
                              input="".join(lines), text=True, capture_output=True, timeout=90)
        assert proc.returncode == (2 if failures else 0), (proc.returncode, proc.stderr)
        return proc.stdout, proc.stderr

    serial = run(rows, 1)
    results = serial[0].splitlines(keepends=True)
    assert len(results) == len(rows) and not serial[1]
    cases = []
    for pos in (0, 3, 10, len(rows) - 2):
        bad = rows[:pos] + ["(mu X (not X)) | " + rows[pos].split(" | ", 1)[1], "no more\n"] + rows[pos+1:]
        expected = run(bad, 1, 1)
        assert expected[0] == "".join(results[:pos]) and "malformed formula" in expected[1]
        cases.append((bad, expected))
    for workers in widths:
        assert run(rows, workers) == serial
        for bad, expected in cases:
            assert run(bad, workers, 1) == expected
    return (len(widths)+1) * (1 + len(cases))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    cmd = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    rng = random.Random(51)
    votes = [vote(who, how) for who in ("Ann", "Ben", "Cid") for how in ("Yes", "No")]
    forms = [quorum("Yes"), f"(dia {quorum('No')})", "(split bag (nonEmpty bag) (nonEmpty bag))", "(box bot)"]
    rows = [f"{rng.choice(forms)} | {bag(*rng.choices(votes, k=rng.randrange(7)))} | {rng.randrange(4)}\n"
            for _ in range(75)]
    runs = exercise(cmd, "tests/oslf/Votes.module", [], rows, (2, 4))
    jobs = [
        "(dia top) | (Config World0 (PNew (lam PZero))) | 3\n",
        "(is (PDrop (fvar \"a|b\"))) | (PDrop (fvar \"a|b\")) | 1\n",
        "(dia (empty bag)) | (bag (PInput (NQuote PZero) (lam (PDrop (bvar 0)))) (POutput (NQuote PZero) PZero)) | 3\n",
        "(dia (dia top)) | (Config World0 (PNew (lam (PNew (lam (POutput (bvar 1) (PDrop (bvar 0)))))))) | 3\n",
    ]
    rows = rng.choices(jobs, k=39)
    runs += exercise(cmd, "tests/tcalc/modules/gslt/RhoWithNew.module",
                     ["allocate=FreshAtom", "reflect=Comm"], rows, (3, 5))
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        defs = Path(directory) / "offers"
        defs.write_text("0 | (CTau CNil)\n0 | (CTau (CCall CZ CArgNil))\n")
        rows = [f"(dia (is CNil)) | (CCall {rng.choice(['CZ','(CS CZ)'])} CArgNil) | 2\n"
                for _ in range(33)]
        runs += exercise(cmd, "tests/tcalc/modules/oslf/CCSRec.module", [f"definitions={defs}"], rows, (4,))
    print(f"{runs} batches preserve every answer, witness and first refusal in input order")


if __name__ == "__main__":
    main()
