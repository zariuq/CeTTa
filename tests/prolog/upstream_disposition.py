"""Locate unscored extracted Prolog cases in their original test modules.

Supply a trusted SWI test tree and the directory used for a fresh extraction
comparison. This replays both complete modules, including setup and term
expansion. An entire module passing is insufficient evidence for a particular
declaration. Require the entry notification and every numbered verdict.
"""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from case_workers import add_jobs, ordered_cases
from suites import DONE, ROW, commands, digest, suite_runs


HERE = Path(__file__).resolve().parent / "upstream"
FAILED = re.compile(r"^% \[(\d+)(?:-(\d+))?/\d+\] .*? \.+ \*\*FAILED\b", re.M)


def inventory(reference, source, seconds):
    with tempfile.TemporaryDirectory() as work:
        result = Path(work) / "inventory.tsv"
        subprocess.run([reference, "-q", "-f", "none", HERE / "extract.pl", "--",
                        "--catalog", result, source], cwd=work, timeout=seconds,
                       stdin=subprocess.DEVNULL, check=True, stdout=subprocess.DEVNULL)
        rows = {}
        for line in result.read_text().splitlines():
            name, unit, position, flags = line.split("\t")
            if name in rows:
                raise ValueError(f"duplicate declaration {name}")
            rows[name] = (unit, int(position), flags)
        return rows


def replay(command, seconds, mode):
    with tempfile.TemporaryDirectory() as work:
        observer = Path(work) / "observe.pl"
        shutil.copyfile(HERE / "observe.pl", observer)
        began = Path(work) / "began.tsv"
        run = subprocess.run(command, cwd=work, timeout=seconds, stdin=subprocess.DEVNULL,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = run.stdout.decode("utf8", "replace")
        events = began.read_text().splitlines() if began.exists() else []
    passed = {(int(i), int(j or 0)) for i, j, _, _ in ROW.findall(output)}
    failed = {(int(i), int(j or 0)) for i, j in FAILED.findall(output)}
    if passed.intersection(failed):
        raise ValueError(f"conflicting verdicts for {command[-1].stem}")
    seen = defaultdict(list)
    for event in events:
        unit, line, i, j = event.split("\t")
        key = int(i), int(j)
        status = "pass" if key in passed else "failed" if key in failed else "unconfirmed"
        seen[unit, int(line)].append((mode, key, status))
    return {"exit": run.returncode, "marked": output.splitlines().count(DONE) == 1,
            "started": len(events), "passed": len(passed), "failed": len(failed)}, seen


def check_group(args, group):
    name, cases = group
    source = args.tests / (name + ".pl")
    entries = inventory(args.swipl, source, args.seconds)
    multiplicity = Counter((u, line) for u, line, _ in entries.values())
    result = {"source": digest(source), "cases": {}}
    started = defaultdict(lambda: defaultdict(list))
    for mode, query, _ in suite_runs(name):
        for language, command in commands(args, source, "consult('observe.pl')," + query):
            summary, seen = replay(command, args.seconds, mode)
            result.setdefault(language, {})[mode] = summary
            for position, events in seen.items():
                started[language][position].extend(events)
    for filename, raw in sorted(cases.items()):
        row = {"extracted": raw}
        result["cases"][filename] = row
        if filename not in entries:
            row["status"] = "missing declaration"
            continue
        unit, line, flags = entries[filename]
        row.update(unit=unit, line=line, options=flags)
        if multiplicity[unit, line] != 1:
            row["status"] = "ambiguous source position"
            continue
        ref = row["swi"] = started["swi"][unit, line]
        got = row["native"] = started["native"][unit, line]
        if not ref and not got:
            row["status"] = "not entered"
        elif ref != got:
            row["status"] = "different results"
        elif any(v == "unconfirmed" for _, _, v in ref):
            row["status"] = "missing verdict"
        elif any(v == "failed" for _, _, v in ref):
            row["status"] = "both failed"
        else:
            row["status"] = "both passed"
    return name, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("tests", type=Path)
    parser.add_argument("extraction", type=Path)
    parser.add_argument("--swipl", default="swipl")
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--json", type=Path, required=True)
    add_jobs(parser)
    args = parser.parse_args()
    args.cetta = args.cetta.resolve(strict=True)
    args.tests = args.tests.resolve(strict=True)
    args.swipl = Path(shutil.which(args.swipl) or args.swipl).resolve(strict=True)
    root = args.extraction.resolve(strict=True)
    reference = root.with_name(root.name + ".swi.json")
    raw = json.loads(reference.read_text())
    if not raw or set(raw) != {p.name for p in root.glob("*.pl")}:
        parser.error("reference inventory differs from the extracted input")
    groups = defaultdict(dict)
    for filename, verdict in raw.items():
        if verdict == "pass":
            continue
        directory, module, _ = filename.split("__", 2)
        groups[directory + "/" + module][filename] = verdict
    audit = {"binary": digest(args.cetta), "reference": digest(reference), "suites": {}}
    counts = Counter()
    for name, result in ordered_cases(lambda g: check_group(args, g), sorted(groups.items()), args.jobs):
        audit["suites"][name] = result
        for filename, row in result["cases"].items():
            counts[row["status"]] += 1
            if row["status"] != "both passed":
                print(filename, row["status"], flush=True)
    audit["counts"] = dict(counts)
    args.json.write_text(json.dumps(audit, indent=2, ensure_ascii=False) + "\n")
    print(sum(counts.values()), "unscored cases in", len(groups), "modules", dict(counts))
    return int(any(status != "both passed" for status in counts))


if __name__ == "__main__":
    raise SystemExit(main())
