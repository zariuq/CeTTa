#!/usr/bin/env python3
"""Exercise public constructor, proof and conversion observations on both GSLT hosts."""
import argparse
from contextlib import nullcontext
import csv
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from direct_cases import variable
from direct_observations import Probe, inventory, manual_sequent, one
from check_transform_corpus import Reading, authored_cases, check_authored, typed_page
from transform_program import ROOT


# Each entry exercises an independent semantic control. In particular,
# indexed scopes use a bound value, the traversal has an open sort index,
# and the conversion calls a declared relation through a lexical scope.
CASES = {
    "indexed_traversal": [("", "replay", "MapListNil")],
    "modules/ordered/ConversionInterface": [("", "replay", "Use")],
    "modules/ordered/Conversion": [("", "replay", "Parent")],
    "modules/ordered/QueryIndices": [("", "replay", "Call")],
    "modules/ordered/IndexedScopes": [("", "formation", "Tag")],
    "modules/gslt/FullLambda": [("", "replay", "Beta")],
    "modules/gslt/AllOk": [("", "expected-invalid", ""), ("Scoped", "replay", "AllUnder,AllOk,AllOk")],
    "modules/gslt/TypedCollectionArguments": [("", "derivation", "Ask")],
    "modules/gslt/refused_equation_sort": [("", "conversion", "Empties")],
    "modules/logic/RelationalLogic": [("", "replay", "PathStep")],
    "reply_matching": [("", "replay", "Select")],
    "judgment_search": [("", "derivation", "First")],
    "judgment_collections": [("", "derivation", "Use")],
    "judgment_assumptions": [("", "derivation", "Together")],
    "conditional_conversion": [("", "derivation", "Finish")],
    "internal_conversion": [("", "replay", "Plain")],
    "indexed_carriers": [("", "derivation", "Combine")],
}


def evidence(options, root):
    key = "|".join(map(re.escape, CASES))
    command = [sys.executable, "-B", Path(__file__).with_name("check_transform_corpus.py"),
               options.binary, options.gslt_source, root, "--require-complete", "--only", f"^fixtures/({key})\\.module$",
               "--timeout", str(options.timeout), "--budget", "40000", "--language", options.language]
    subprocess.run(command, cwd=ROOT, check=True)
    with (root / "coverage.tsv").open() as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    expected = sorted((f"fixtures/{name}.module", *item) for name, items in CASES.items() for item in items)
    actual = sorted((r["source"], r["theory"], r["result"], r["observation"]) for r in rows)
    assert actual == expected, actual
    for row in rows:
        assert int(row["checked_cases"]) == len(list(filter(None, row["observation"].split(","))))
    questions = root / "fixtures/judgment_collections.module"
    guided = (questions / "0.0.proof-replay.tcalc").read_text()
    checker = (questions / "0.0.proof-read.tcalc").read_text()
    assert '(steps (0 "Enter") (0 "suggestion.0.Use")' in guided
    assert '(tell (= $xs (env. ("Bag"))))' in guided
    assert '(tell (= $xs (env. ("Members"))))' not in guided
    assert "suggestion." not in checker
    return rows


def manual(options, work):
    theory = options.gslt_source / "module/LeanLogic.module"
    path = work / "variable.tcalc"
    options.cetta = options.binary
    # Ask the host explicitly. These scripts have no result normalization
    # requirement beyond ordinary import answers.
    if options.language == "he":
        import os
        os.environ["CETTA_ENGINE"] = str(options.binary)
        os.environ["HE_CALLS"] = str(work / "typed.calls")
        options.cetta = Path(__file__).with_name("he_engine.py").resolve()
    page = typed_page(options, theory, "", "LNil", "()", path)
    probe = Probe(options.binary, path, 40000, options.timeout, None, "Var")
    case = variable()
    assert manual_sequent(probe, case, one(case.question), lambda _: page) == "sequent"


def omissions():
    required = authored_cases(r"^module/MegalodonLogic\.module$")
    assert set(required) == {("module/MegalodonLogic.module", ""), ("module/MegalodonLogic.module", "SetTheory")}
    rows = [Reading(s, t, "derivation", observation=",".join(labels), checked_cases=len(labels))
            for (s, t), labels in required.items()]
    assert check_authored(required, rows) == 8
    for broken in [rows[:-1], [*rows, rows[0]], [rows[0], Reading(rows[1].source, rows[1].theory, "derivation",
                                                                observation="TermLam", checked_cases=1)]]:
        try:
            check_authored(required, broken)
        except ValueError:
            continue
        raise AssertionError("an absent, duplicate or partial set of observations was accepted")
    fields = ['1', '0', '0', '"reading."', ['"Correct"'], [['"Correct"', '0', '1']], [], [], [], [], []]
    valid = '(step one) (transform "Correct" (take (focus "A" $t $k)) (make (* $k)))'
    inventory(Reading("control", "", ""), fields, valid, "()")
    for broken in (valid.replace("Correct", "Other"), valid.replace("transform", "rewrite"),
                   valid + valid, ""):
        try:
            inventory(Reading("control", "", ""), fields, broken, "()")
        except ValueError:
            continue
        raise AssertionError("an omitted declaration or invalid program passed the inventory")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("gslt_source", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--timeout", type=float, default=75)
    parser.add_argument("--keep-work", action="store_true",
                        help="keep the per-host ledgers, programs and replay questions in WORK")
    options = parser.parse_args()
    options.binary = options.binary.resolve(strict=True)
    options.gslt_source = options.gslt_source.resolve(strict=True)
    options.work.mkdir(exist_ok=True, parents=True)
    omissions()
    previous = None
    directory = (nullcontext(options.work.resolve()) if options.keep_work else
                 tempfile.TemporaryDirectory(dir=options.work.resolve()))
    with directory as folder:
        for host in ("petta", "he"):
            options.language = host
            work = Path(folder) / host
            rows = evidence(options, work)
            manual(options, work)
            assert previous is None or previous == rows
            previous = rows
    count = sum(int(row["checked_cases"]) for row in previous)
    print(f"Each host checked {count} observations in {len(previous)} selections and a separate typed sequent.")
    print("Both hosts agreed on the occurrence inventory, observations and typed sequent controls.")


if __name__ == "__main__":
    main()
