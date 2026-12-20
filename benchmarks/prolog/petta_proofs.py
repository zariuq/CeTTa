"""Time Yenat's backward chainer on SWI, native Prolog and native PeTTa.

One process loads the library and searches a complete range. Check every
observation in source order. The independent kernel runs outside the timer.
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import petta_corpus_manifest as corpus


THEOREM = re.compile(r"^\(Order (\d+) (\S+) theorem\)$", re.MULTILINE)
RESULT = re.compile(r"\(Result (\S+) (proved|failed|fuel) (\d+) (\d+) (.+)\)")


def observations(text, cases, depth, fuel):
    rows = []
    for line in text.splitlines():
        if not line.startswith("(Result "):
            continue
        match = RESULT.fullmatch(line)
        if not match or len(rows) >= len(cases):
            raise ValueError(f"unexpected result {line[:160]}")
        index, expected = cases[len(rows)]
        name, status, level, used, proof = match.groups()
        level, used = int(level), int(used)
        proof = " ".join(proof.split())
        if (name != expected or not 1 <= level <= depth or used > fuel
                or (status == "fuel" and used != fuel)
                or (status == "failed" and level != depth)
                or (status == "proved") == (proof == "()")):
            raise ValueError(f"expected a valid result for {expected}, got {line[:160]}")
        row = dict(index=index, name=name, status=status, depth=level, goals=used)
        if status == "proved":
            row["proof"] = proof
        rows.append(row)
    if len(rows) != len(cases) or not text.rstrip().endswith("\ndone"):
        raise ValueError(f"unfinished run, {len(rows)}/{len(cases)} results")
    return rows


def execute(command, cwd, timeout, env):
    status, out, err, expired, capped = corpus.run_bounded_process(
        [str(x) for x in command], cwd, env, None, timeout)
    if expired or capped or status or err:
        reason = "timeout" if expired else "output limit" if capped else f"exit {status}"
        raise ValueError(f"{reason} {err[-600:]} {out[-300:]}")
    return out


def source_hashes(root):
    """Keep archived translators comparable when they lack a Git directory."""
    files = [root / "run.sh"]
    for subdir in ("src", "lib"):
        files.extend(sorted((root / subdir).rglob("*.pl")))
    return {f.relative_to(root).as_posix(): corpus.sha256_file(f) for f in files}


def check_proofs(work, rows, args):
    path = work / "proofs.jsonl"
    path.write_text("".join(json.dumps(r) + "\n" for r in rows), encoding="utf-8")
    execute([sys.executable, "-B", "verify.py", path], work, args.timeout,
            dict(os.environ, CETTA=str(args.native)))
    checked = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]
    if len(checked) != len(rows):
        raise ValueError("the proof checker lost results")
    for row, check in zip(rows, checked):
        if (any(check.get(k) != v for k, v in row.items())
                or row["status"] == "proved" and check.get("kernel") != "ok"):
            raise ValueError(f"kernel rejected or changed {row['name']} {check.get('kernel')}")
    return checked


def check_archive(rows, path):
    """Compare just the selected theorems with a matching upstream run."""
    expected = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        row = json.loads(line)
        if row["index"] in expected:
            raise ValueError(f"duplicate archive entry {row['index']}")
        if "proof" in row:
            row["proof"] = " ".join(row["proof"].split())
        expected[row["index"]] = row
    for row in rows:
        ref = expected.get(row["index"])
        if not ref or any(ref.get(k) != v for k, v in row.items()):
            raise ValueError(f"archive mismatch for {row['name']}")


def profile(work, cases, args, label):
    names = " ".join(name for _, name in cases)
    program = work / "batch.metta"
    source = (work / "prove.metta").read_text(encoding="utf-8")
    program.write_text(source + f"\n!(prove-all ({names}) {args.depth} {args.fuel})\n",
                       encoding="utf-8")
    commands = {
        "swipl": ["sh", args.petta_dir / "run.sh", program, "--silent"],
        "cetta-prolog": [args.native, "--lang", "prolog", "--profile", "swi",
                         args.petta_dir / "src/main.pl", "--", program, "--silent"],
        "cetta-petta": [args.native, "--lang", "petta@1.0.6", program],
    }
    usage = work / "usage"
    samples = {engine: [] for engine in commands}
    expected = None
    for trial in range(args.trials):
        engines = list(commands)
        offset = trial % len(engines)
        for engine in engines[offset:] + engines[:offset]:
            print(f"{label} {engine} trial {trial + 1}", flush=True)
            start = time.perf_counter()
            text = execute(["/usr/bin/time", "-o", usage, "-f", "%U %S %M", *commands[engine]],
                           work, args.timeout, dict(os.environ, LC_NUMERIC="C"))
            wall = time.perf_counter() - start
            actual = observations(text, cases, args.depth, args.fuel)
            if expected is None:
                expected = actual
            for want, got in zip(expected, actual):
                if got != want:
                    changed = [k for k in want.keys() | got.keys() if want.get(k) != got.get(k)]
                    raise ValueError(f"{engine} disagrees with SWI on {want['name']} {changed}")
            user, system, rss = usage.read_text().split()
            samples[engine].append(dict(wall_s=wall, cpu_s=float(user) + float(system),
                                        rss_kib=int(rss)))
    if args.reference and cases:
        check_archive(expected, args.reference)
    rows = check_proofs(work, expected, args) if cases else []
    print(label, dict(Counter(r["status"] for r in rows)), sum(r["goals"] for r in rows), "goals")
    print("engine median_wall_s median_cpu_s median_peak_rss_kib wall_over_swipl")
    reference = statistics.median(r["wall_s"] for r in samples["swipl"])
    for engine, runs in samples.items():
        medians = [statistics.median(r[k] for r in runs) for k in runs[0]]
        print(engine, *(round(m, 3) for m in medians), round(medians[0] / reference, 3),
              flush=True)
    return dict(observations=rows, samples=samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("native", "petta-dir", "bc-dir", "out"):
        parser.add_argument("--" + arg, required=True, type=lambda s: Path(s).resolve())
    parser.add_argument("--range", action="append", dest="ranges", metavar="FIRST:LAST",
                        help="inclusive theorem indices, repeatable (default 30:80 and 501:518)")
    parser.add_argument("--load", action="store_true", help="also measure an empty query batch")
    parser.add_argument("--reference", type=Path,
                        help="also compare with results from the same chainer revision (JSONL)")
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--fuel", type=int, default=1000)
    parser.add_argument("--trials", type=int, default=1)
    parser.add_argument("--timeout", type=int, default=1800)
    args = parser.parse_args()
    if min(args.trials, args.depth, args.fuel, args.timeout) < 1:
        parser.error("depth, fuel, trials and timeout must be positive")
    order = (args.bc_dir / "lib_order.metta").read_text(encoding="utf-8")
    batches = {"load": []} if args.load else {}
    for interval in args.ranges or ["30:80", "501:518"]:
        if not re.fullmatch(r"\d+:\d+", interval):
            parser.error(f"bad range {interval}")
        lo, hi = map(int, interval.split(":"))
        cases = [(int(i), n) for i, n in THEOREM.findall(order) if lo <= int(i) <= hi]
        if (not cases or len({n for _, n in cases}) != len(cases)
                or len({i for i, _ in cases}) != len(cases)):
            parser.error(f"empty range or duplicate theorem in {interval}")
        batches[interval] = cases
    report = dict(petta=corpus.git_head(args.petta_dir)[1],
                  chainer=corpus.git_head(args.bc_dir.parent.parent)[1],
                  depth=args.depth, fuel=args.fuel, sources={}, batches={},
                  executable=corpus.sha256_file(args.native),
                  petta_sources=source_hashes(args.petta_dir),
                  expected_batches=list(batches))
    if args.reference:
        report["reference"] = corpus.sha256_file(args.reference)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "bc"
        work.mkdir()
        for key, command in (("swipl", "swipl"), ("cetta", args.native)):
            report[key] = execute([command, "--version"], work, args.timeout, os.environ).strip()
        (work.parent / "metta").mkdir()
        for name in ("bc.metta", "prove.metta", "lib_order.metta", "levels.metta",
                     *(f"lib_{i}.metta" for i in range(8)), "verify.py", "convert.py",
                     "../metta/kernel.metta", "../metta/meglib.metta"):
            shutil.copyfile(args.bc_dir / name, work / name)
            report["sources"][name] = corpus.sha256_file(work / name)
        # A failed first run must not leave the previous run's verdict in place.
        args.out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n",
                            encoding="utf-8")
        for label, cases in batches.items():
            report["batches"][label] = profile(work, cases, args, label)
            args.out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n",
                                encoding="utf-8")


if __name__ == "__main__":
    main()
