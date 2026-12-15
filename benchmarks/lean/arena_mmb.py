#!/usr/bin/env python3
"""Compare fresh processes on identical Arena inputs, including proof checking.

Use --source for repeated timings of a supported valid export, or --suite for the public tar.gz archive.
The good/bad directories are reported as labels. A decline, a timeout and a
failure of the tools are separate from a decision about an export.
"""

import argparse
from collections import Counter
import json
import math
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tarfile
import time

from run import CATALOGUE, ROOT, sha


def inputs(args):
    if args.source:
        yield "single", args.source.name, args.source
        return
    seen = set()
    with tarfile.open(args.suite, "r:gz") as archive:
        for member in archive:
            if not member.isfile() or not member.name.endswith(".ndjson"):
                continue
            label, _, rest = member.name.partition("/")
            if label not in ("good", "bad") or not rest or member.name in seen:
                raise ValueError(f"unrecognized or duplicate member {member.name}")
            if args.tutorials and not rest.startswith("tutorial/"):
                continue
            seen.add(member.name)
            # Never extract paths from the archive onto the filesystem.
            source = args.work / f"case-{len(seen)}.ndjson"
            with archive.extractfile(member) as inp, source.open("xb") as out:
                shutil.copyfileobj(inp, out)
            yield label, member.name, source
    if not seen:
        raise ValueError("empty Arena suite")


def classify(name, child, digest, output):
    code = child.returncode
    text = (child.stdout + child.stderr).strip()
    if name == "lean":
        if code == 0 and "Lean default kernel accepts the solution" in text:
            return {"verdict": "accepted"}
        if code == 1 and "rejects the solution:" in text:
            return {"verdict": "rejected", "stage": "replay", "reason": text[-320:]}
        # LeanExport.addConst checks uniqueness before the kernel receives a declaration.
        if code == 1 and text.startswith("uncaught exception: Duplicate declaration: "):
            return {"verdict": "rejected", "stage": "export-reader", "reason": text[-320:]}
    if name == "cetta":
        try:
            result = json.loads(child.stdout)
        except json.JSONDecodeError:
            result = {}
        if result.get("checker_backend") != "tcalc-rules-compiled-c11":
            raise ValueError(f"expected a compiled CeTTa receipt, got {text[-320:]}")
        if result.get("input_sha256") != digest:
            raise ValueError("checker receipt for different input")
        if code in (0, 1, 2) and result["verdict"] == ("accepted", "rejected", "declined")[code]:
            return {k: result[k] for k in ("verdict", "reason", "decl_count", "tcalc_steps")
                    if k in result}
    if name == "mmb":
        if code == 0 and text and text.splitlines()[-1].startswith("ACCEPT: stock mm0-c and licenses"):
            proof = output / "out.mmb"
            return {"verdict": "accepted", "bytes": proof.stat().st_size, "mmb": sha(proof),
                    "spec": sha(output / "out_joined.mm0")}
        for expected, prefix, verdict in ((1, "REJECT:", "rejected"), (2, "DECLINE:", "declined")):
            if code == expected and child.stderr.startswith(prefix):
                return {"verdict": verdict, "reason": child.stderr.strip()[:320]}
    return {"verdict": "fault", "exit": code, "reason": text[-320:]}


def sample(name, command, digest, output, timeout, env):
    start = time.perf_counter_ns()
    try:
        child = subprocess.run(command, cwd=ROOT, env=env, timeout=timeout,
                               capture_output=True, text=True, errors="replace")
    except subprocess.TimeoutExpired:
        return {"verdict": "timeout", "ms": (time.perf_counter_ns() - start) / 1e6}
    elapsed = (time.perf_counter_ns() - start) / 1e6
    return {"ms": elapsed, **classify(name, child, digest, output)}


def compare_decisions(results):
    """Report coverage first. Time only comparisons of two actual, matching verdicts."""
    groups = {}
    for line in results.read_text().splitlines():
        trial = json.loads(line)
        pair = groups.setdefault((trial["member"], trial["sha256"], trial["trial"]), {})
        pair[trial["checker"]] = trial
    for name in ("cetta", "mmb"):
        common = []
        different = []
        for (member, _, _), trial in groups.items():
            ref, other = trial["lean"], trial[name]
            decided = ("accepted", "rejected")
            if ref["verdict"] in decided and other["verdict"] == ref["verdict"]:
                common.append((ref["ms"], other["ms"]))
            elif ref["verdict"] in decided and other["verdict"] not in decided:
                different.append(member)
        print(f"{name} and Lean: {len(common)} matching decisions out of {len(groups)}")
        if common:
            left, right = zip(*common)
            print(f"  paired medians: lean={statistics.median(left):.3f} ms "
                  f"{name}={statistics.median(right):.3f} ms")
        print(f"  decisions by Lean where {name} did not decide: {len(different)}")
        for member in different[:12]:
            print(f"    {member}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--source", type=Path)
    source.add_argument("--suite", type=Path)
    parser.add_argument("--tutorials", action="store_true", help="tutorial files only")
    for option in ("cetta", "producer", "base", "leanchecker", "work"):
        parser.add_argument("--" + option, type=Path, required=True)
    parser.add_argument("--repeat", type=int, default=1)
    parser.add_argument("--steps", type=int, help="override CeTTa's per-declaration step limit")
    parser.add_argument("--timeout", type=float, default=8, help="seconds per checker invocation")
    args = parser.parse_args()
    if args.repeat < 1 or not 0 < args.timeout < math.inf or (args.tutorials and not args.suite):
        parser.error("use positive limits and --tutorials only with --suite")
    if args.steps is not None and args.steps < 1:
        parser.error("--steps must be positive")
    steps = [] if args.steps is None else ["--steps", str(args.steps)]
    for key, path in vars(args).items():
        if isinstance(path, Path):
            setattr(args, key, path.resolve())
    args.work.mkdir(parents=True, exist_ok=False)
    env = {k: v for k, v in os.environ.items() if not k.startswith("CETTA_")}
    env.update(LC_ALL="C", CETTA_LEAN_RULES=str(CATALOGUE))
    files = {"archive" if args.suite else "input": args.suite or args.source,
             "cetta": args.cetta, "rules": CATALOGUE, "producer": args.producer,
             "base": args.base, "leanchecker": args.leanchecker, "mm0-c": shutil.which("mm0-c")}
    if not files["mm0-c"]:
        parser.error("stock mm0-c is required on PATH")
    hashes = {k: sha(Path(p)) for k, p in files.items()}
    manifest = {"sha256": hashes, "repeat": args.repeat, "timeout": args.timeout,
                "tutorials": args.tutorials, "steps": args.steps}
    (args.work / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    counts = Counter()
    timings = {}
    mismatches = []
    with (args.work / "results.jsonl").open("x") as log:
        for index, (label, member, path) in enumerate(inputs(args)):
            digest = sha(path)
            expected = {"good": "accepted", "bad": "rejected"}.get(label)
            certified = None
            for i in range(args.repeat):
                dest = args.work / f"certificate-{index}-{i}"
                commands = [
                    ("lean", [args.leanchecker, "--from-export", path]),
                    ("cetta", [args.cetta, "--lang", "lean", "--profile", "open", "--explain", *steps, path]),
                    ("mmb", [args.producer, "--verify-mmb", args.base, path, dest]),
                ]
                # Rotate which executable gets the first read of a file.
                j = (index + i) % len(commands)
                for name, cmd in commands[j:] + commands[:j]:
                    record = sample(name, cmd, digest, dest, args.timeout, env)
                    verdict = record["verdict"]
                    if "mmb" in record:
                        pair = (record["spec"], record["mmb"])
                        if certified and pair != certified:
                            raise ValueError("nondeterministic certificate or statement")
                        certified = pair
                    result = {"member": member, "sha256": digest, "trial": i, "checker": name, **record}
                    print(json.dumps(result), file=log, flush=True)
                    counts[label, name, verdict] += 1
                    if (verdict == "fault" or (args.source and verdict != "accepted") or
                            (expected and verdict in ("accepted", "rejected") and verdict != expected)):
                        mismatches.append((member, name, verdict))
                    if args.source:
                        timings.setdefault((name, verdict), []).append(record["ms"])
            if sha(path) != digest:
                raise ValueError("source changed during comparison")
    if any(sha(Path(p)) != hashes[k] for k, p in files.items()):
        raise ValueError("tool, library or input changed during comparison")
    for key in sorted(counts):
        print(*key, counts[key])
    if args.suite:
        compare_decisions(args.work / "results.jsonl")
    for key, values in sorted(timings.items()):
        p90 = sorted(values)[math.ceil(len(values) * 0.9) - 1]
        print(*key, f"median_ms={statistics.median(values):.3f} p90_ms={p90:.3f}")
    for member, name, verdict in mismatches:
        print(f"Review {member} {name} {verdict}")
    if mismatches:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
