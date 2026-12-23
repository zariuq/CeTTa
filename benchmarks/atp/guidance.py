#!/usr/bin/env python3
"""Train from checked refutations and compare clause scheduling on TPTP CNF."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import numpy as np
import xgboost as xgb

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from gslt2parse_schema_v1 import Symbol, parse_sexprs

PROGRAM = ROOT / "examples/atp/guidance.metta"
IMPORT = f"!(import! &self {json.dumps(str(PROGRAM))})\n"
POLICIES = ("oldest", "lightest", "guide:hand", "guide:predict")
LIBRARY = Path(xgb.__file__).parent / "lib/libxgboost.so"


def query(mode, path, fuel=128, library=None):
    root = f"(TPTP:LibraryRoot {json.dumps(str(library))})" if library else "TPTP:NoLibraryRoot"
    return f"!(guide:case-in {mode} {json.dumps(str(path))} {root} {fuel})"


def run(*command, timeout=None):
    proc = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
    if proc.returncode or proc.stderr:
        raise RuntimeError((proc.returncode, proc.stderr[-500:], proc.stdout[-200:]))
    return proc.stdout.splitlines()


def vector(row, buckets):
    _, numeric, *bags = row
    if not numeric or any(not isinstance(x, (int, float)) for x in numeric):
        raise ValueError("Expected numeric features")
    fields = [np.asarray(numeric, dtype=np.float32)]
    for bag in bags:
        if any(not isinstance(x, int) or x < 0 for x in bag):
            raise ValueError("Invalid feature index")
        ids = np.asarray(bag, dtype=np.int64) % buckets
        fields.append(np.bincount(ids, minlength=buckets))
    return np.concatenate(fields).astype(np.float32)


def training(binary, path, fuel, library=None):
    lines = run(binary, "--lang", "petta", "-e", IMPORT + query("train", path, fuel, library))
    if len(lines) != 2 or lines[0] != "true":
        raise RuntimeError((path.name, lines[-1:][0][:120] if lines else "no report"))
    [(tag, policy, selected, report)] = parse_sexprs(lines[1])
    if (tag != Symbol("Report") or policy != Symbol("train") or not isinstance(report, tuple)
            or len(report) != 3 or report[0] != Symbol("Training")):
        raise RuntimeError(f"No verified training proof for {path.name}: {lines[1][:160]}")
    _, rows, used = report
    if len(rows) != selected or len({row[0] for row in rows}) != selected:
        raise ValueError("Expected one observation per activated clause")
    return sorted(rows), set(used)


def train(binary, files, model, *, library=None, fuel=128, buckets=256, rounds=32):
    data, labels = [], []
    shape = None
    for path in files:
        rows, used = training(binary, path, fuel, library)
        for row in rows:
            current = (len(row[1]), len(row) - 2)
            if shape and shape != current:
                raise ValueError("Inconsistent feature layout")
            shape = current
            data.append(vector(row, buckets))
            labels.append(int(row[0] in used))
    if set(labels) != {0, 1}:
        raise ValueError("The training proofs need both used and unused clauses")
    samples = xgb.DMatrix(np.stack(data), label=labels, nthread=1)
    booster = xgb.train(dict(objective="binary:logistic", max_depth=4, seed=7, nthread=1,
                             min_child_weight=0, eta=0.15), samples, num_boost_round=rounds)
    booster.set_attr(cetta_layout=f"{shape[0]}+{shape[1]}")
    booster.save_model(model)
    print(f"{len(files)} training proofs, {sum(labels)}/{len(labels)} activated clauses used",
          file=sys.stderr)
    return booster


def reports(lines):
    times, results = [], []
    for line in lines:
        if line.startswith("(Report "):
            m = re.fullmatch(r"\(Report (\S+) (\d+) (\S+)\)", line)
            if not m:
                raise RuntimeError(line[:240])
            results.append((m[1], int(m[2]), m[3]))
        elif re.fullmatch(r"elapsed_us \d+\.\d+", line):
            times.append(float(line.split()[1]))
        elif line not in ("()", "true") and not re.fullmatch(r"predicted \d+ batches, \d+ rows", line):
            raise RuntimeError(line[:240])
    if len(times) != len(results):
        raise ValueError("Missing or ambiguous report")
    return list(zip(results, times))


def split(library, manifest):
    groups = {"train": [], "test": []}
    for line in manifest.read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            part, name = line.split()
            f = library / "Problems" / name[:3] / (name + ".p")
            if not f.is_file():
                raise FileNotFoundError(f)
            groups[part].append(f)
    train_files, test_files = groups.values()
    if (not train_files or not test_files or
            len(set(train_files + test_files)) != len(train_files + test_files) or
            {p.parent.name for p in train_files} & {p.parent.name for p in test_files}):
        raise ValueError("Use disjoint training and test domains and distinct files")
    return train_files, test_files


def directive(policy, path, fuel, library, extended):
    if policy == "focused":
        return (f"!(match &plans (compiled $p) (focus:case-in $p 3 1 1000 "
                f"{json.dumps(str(path))} (TPTP:LibraryRoot {json.dumps(str(library))}) {fuel}))")
    if extended and policy.startswith("guide:"):
        return (f"!(guide:using {policy} (Driver guide:execute priority) "
                f"{json.dumps(str(path))} (TPTP:LibraryRoot {json.dumps(str(library))}) {fuel})")
    return query(policy, path, fuel, library)


def benchmark(args):
    library = args.tptp.resolve()
    train_files, test_files = split(library, args.split)
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("problem", "round", "policy", "selected", "verdict", "elapsed_us",
                     "batches", "scored"))
    with tempfile.TemporaryDirectory(prefix="cetta-guidance-") as work:
        model = args.save.resolve() if args.save else Path(work) / "policy.ubj"
        train(args.binary.resolve(), train_files, model, library=library, fuel=args.train_fuel,
              buckets=args.buckets, rounds=args.trees)
        fixture = Path(work) / "load.metta"
        policies = POLICIES
        if args.datalog:
            policies += ("focused",)
            source = PROGRAM.with_name("relevance.metta")
            fixture.write_text(f"!(import! &self {json.dumps(str(source))})\n"
                               "!(bind! &plans (new-space))\n"
                               "!(let $p (focus:prepare) (add-atom &plans (compiled $p)))\n")
        else:
            fixture.write_text(IMPORT)
        profile = "petta-extended" if args.datalog else "petta"
        command = [args.host.resolve(), profile, args.library.resolve(), model, fixture]
        for j, path in enumerate(test_files):
            for i in range(args.repeat):
                shift = (j + i) % len(policies)
                order = policies[shift:] + policies[:shift]
                lines = run(*command, *(directive(p, path, args.fuel, library, args.datalog) for p in order))
                records = reports(lines)
                m = re.fullmatch(r"predicted (\d+) batches, (\d+) rows", lines[-1])
                if not m or [r[0] for r, _ in records] != list(order):
                    raise RuntimeError((path.name, lines[-3:]))
                for (p, count, status), us in records:
                    if status not in ("checked", "out-of-fuel") or (status == "out-of-fuel" and count != args.fuel):
                        raise RuntimeError((path.name, p, count, status))
                    stats = m.groups() if p == "guide:predict" else (0, 0)
                    writer.writerow((path.stem, i + 1, p, count, status, us, *stats))
                sys.stdout.flush()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("host", type=Path)
    parser.add_argument("tptp", type=Path, help="TPTP library containing Problems and Axioms")
    parser.add_argument("--datalog", action="store_true",
                        help="include SInE and run all policies in PeTTa extended with priority Spaces")
    parser.add_argument("--split", type=Path, default=Path(__file__).with_name("cnf.txt"))
    parser.add_argument("--library", type=Path, default=LIBRARY)
    parser.add_argument("--save", type=Path, help="keep a model for further searches")
    parser.add_argument("--train-fuel", type=int, default=128)
    parser.add_argument("--fuel", type=int, default=64)
    parser.add_argument("--repeat", type=int, default=1)
    parser.add_argument("--trees", type=int, default=32)
    parser.add_argument("--buckets", type=int, default=256)
    args = parser.parse_args()
    if min(args.repeat, args.fuel, args.train_fuel, args.trees, args.buckets) <= 0:
        parser.error("Choose positive budgets, repetitions, trees and hash widths")
    benchmark(args)


if __name__ == "__main__":
    main()
