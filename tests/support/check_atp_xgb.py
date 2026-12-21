#!/usr/bin/env python3
"""Check scores, the incremental agenda, and actual proof replay in the host."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "benchmarks/atp"))
import guidance as g

ATP = ROOT / "tests/atp"
PROBLEMS = ATP / "problems"


def scoring(command, booster, buckets):
    rows = [(6, (3, 1, 0, 0, 1, 2.5, 0, 0, 0), (11, 11 + buckets, 13), (11,)),
            (4, (7, 0, 2, 1, 2, 2, 3, 1, 1), (), (19, 20)),
            (9, (3, 1, 0, 0, 1, 2.5, 0, 0, 0), (11, 11 + buckets, 13), (11,))]
    reference = booster.inplace_predict(np.stack([g.vector(row, buckets) for row in rows]))

    def emit(atom):
        if isinstance(atom, tuple):
            return "(" + " ".join(map(emit, atom)) + ")"
        return str(atom)

    good = f"!(guide:predict {emit(tuple(rows))})"
    bad = ["()", "((0 (1)))", "((0 3 2 1))", "((-1 (3 1 0 0 0 2 0 0 0) () ()))",
           "((4 (3 1 0 0 0 2 0 0 0) (-1) ()))", "((0 (a 1 0 0 0 2 0 0 0) () ()))",
           f"({emit(rows[0])} (0 (1 2) () ()))"]
    lines = g.run(*command, good, *(f"!(guide:predict {x})" for x in bad), good)
    values = [s for s in lines[1:] if s.startswith("(")]
    if (len(values) != len(bad) + 2 or values[0] != values[-1] or values[1:-1] != ["()"] * len(bad)
            or lines[-1] != "predicted 2 batches, 6 rows"):
        raise ValueError(lines)
    [pairs] = g.parse_sexprs(values[0])
    if [pair[0] for pair in pairs] != [6, 4, 9]:
        raise ValueError(pairs)
    np.testing.assert_array_equal(np.array([float(x.text) if isinstance(x, g.Symbol) else x
                                            for _, x in pairs], dtype=np.float32), reference)


def bad_layouts(booster, host, library, fixture):
    bad = fixture.with_suffix(".ubj")
    saved = booster.attr("cetta_layout")
    for spec in ("0+2", "9+0", "9+3", "-9+2", "9+-2", "9+2X", "9", "9" * 100 + "+2"):
        booster.set_attr(cetta_layout=spec)
        booster.save_model(bad)
        proc = subprocess.run([host, "petta", library, bad, fixture], cwd=ROOT, text=True,
                              capture_output=True)
        if proc.returncode != 1 or proc.stdout or "invalid cetta_layout" not in proc.stderr:
            raise AssertionError((spec, proc.returncode, proc.stderr[:240]))
    booster.set_attr(cetta_layout=saved)
    print("PASS: malformed and inconsistent model layouts fail at load")


def search(command):
    modes = (*g.POLICIES, "stale", "ambiguous", "absent")
    problem = PROBLEMS / "superposition_unit.p"
    tests = [g.query(mode, problem) for mode in modes]
    tests.extend([g.query("guide:predict", problem, 1),
                  g.query("guide:predict", PROBLEMS / "superposition_unit_satisfiable.p"),
                  g.query("guide:predict", PROBLEMS / "factoring_two_clauses.p"),
                  g.query("guide:predict", PROBLEMS / "equality_transitivity.p")])
    lines = g.run(*command, *tests)
    records = [r for r, _ in g.reports(lines)]
    expected = [(p, "checked") for p in modes]
    expected.extend(("guide:predict", s) for s in ("out-of-fuel", "saturated", "checked", "checked"))
    if ([(p, s) for p, _, s in records] != expected or records[len(modes)][1] != 1
            or any(records[i][1] != records[0][1] for i in (4, 5, 6))
            or not re.fullmatch(r"predicted [1-9]\d* batches, [1-9]\d* rows", lines[-1])):
        raise AssertionError(lines)
    refused = g.run(*command, g.query("guide:predict", ATP / "tptp_names/do_eq.p"))
    if "(NoCertificate InterpretedConstantsChangeClauses)" not in refused:
        raise AssertionError(refused)
    # No derived clauses. Even when all five are activated exactly one batch
    # should have been presented, including the clause later chosen by age.
    drained = g.run(*command, '!(let* (($kb (gc:start oldest (((pos a)) ((pos b)) ((pos c)) '
                    '((pos d)) ((pos e))))) ($ctx (feat:context $kb (fo-resolution:clauses-nil)))) '
                    '(agenda:run $kb (View feat:row $ctx) guide:predict heap 6))')
    if drained[-2:] != ["saturated", "predicted 1 batches, 5 rows"]:
        raise AssertionError(drained)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("host", type=Path)
    parser.add_argument("--library", type=Path, default=g.LIBRARY)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="cetta-guide-") as work:
        d = Path(work)
        model, fixture = d / "rank.ubj", d / "search.metta"
        fixture.write_text(g.IMPORT + "(= (stale $rows) ((-2 1)))\n"
                           "(= (ambiguous $rows) (superpose (() ())))\n"
                           "(= (absent $rows) (empty))\n")
        train = [PROBLEMS / "merging_ground_four.p", ATP / "certificates/chain_10.p",
                 ATP / "certificates/equality_paramodulation.p"]
        booster = g.train(args.binary.resolve(), train, model, buckets=32, rounds=12)
        bad_layouts(booster, args.host.resolve(), args.library.resolve(), fixture)
        for lane in ["petta", "he", "he-dtt", "petta-extended"]:
            command = [args.host.resolve(), lane, args.library.resolve(), model, fixture]
            scoring(command, booster, 32)
            search(command)
            if lane == "petta-extended":
                path = PROBLEMS / "superposition_unit.p"
                q = g.directive("guide:predict", path, 128, ROOT, True)
                lines = g.run(*command, q)
                if not re.fullmatch(r"\(Report guide:predict \d+ checked\)", lines[-2]):
                    raise ValueError(lines)
            print(f"PASS: {lane} scores, batch coverage, age fallback and checked search")


if __name__ == "__main__":
    main()
