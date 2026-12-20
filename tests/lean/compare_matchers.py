"""Compare committed firing streams before timing the shared Transform matcher."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile


MODES = ("interpreted", "staged")
STATS = re.compile(
    r"\(TransformMatcherStats catalogue=([0-9a-f]+) staged=(\d) "
    r"load-ms=([0-9.]+) prepare-ms=([0-9.]+) nodes=(\d+)\)"
)


def environment(mode):
    env = {**os.environ, "CETTA_TCALC_MATCHER": mode, "CETTA_TCALC_MATCHER_STATS": "1", "LC_ALL": "C"}
    env.pop("CETTA_TCALC_TRACE_FILE", None)
    return env


def checker(args, source):
    command = [str(args.cetta), "--lang", "lean", "--profile", "open", "--explain"]
    if args.steps is not None:
        command.extend(("--steps", str(args.steps)))
    return command + [str(source)]


def result(args, mode, status, stdout, stderr):
    if status not in (0, 1, 2):
        raise ValueError(f"{mode} checker exited with {status}: {stderr[-400:]}")
    if "Transform trace write failed" in stderr:
        raise ValueError(f"{mode} trace write failed")
    record = json.loads(stdout)
    if record.get("checker_backend") != "tcalc-rules-compiled-c11":
        raise ValueError(f"{mode} did not use the shared Transform checker")
    if record.get("verdict") != ("accepted", "rejected", "declined")[status]:
        raise ValueError(f"{mode} verdict and exit status disagree")
    record.pop("elapsed_ms", None)
    match = STATS.search(stderr)
    if match is None:
        raise ValueError(f"{mode} matcher statistics missing")
    catalogue, staged, load_ms, prepare_ms, nodes = match.groups()
    if catalogue != args.catalogue_sha256 or int(staged) != (mode == "staged"):
        raise ValueError(f"{mode} matcher or rule catalogue differs from the requested one")
    return record, {"load_ms": float(load_ms), "prepare_ms": float(prepare_ms), "nodes": int(nodes)}


def stop(process):
    if process.poll() is None:
        process.terminate()
        process.wait()


def start_trace(stack, args, source, mode):
    read_fd, write_fd = os.pipe()
    trace = stack.enter_context(os.fdopen(read_fd, "rb"))
    stdout = stack.enter_context(tempfile.TemporaryFile())
    stderr = stack.enter_context(tempfile.TemporaryFile())
    env = environment(mode)
    env["CETTA_TCALC_TRACE_FILE"] = f"/dev/fd/{write_fd}"
    try:
        process = subprocess.Popen(
            ["timeout", "--kill-after=5", str(args.timeout), *checker(args, source)],
            stdout=stdout, stderr=stderr, env=env, pass_fds=(write_fd,),
        )
    finally:
        os.close(write_fd)
    stack.callback(stop, process)
    return trace, process, stdout, stderr


def compare_trace(args, source):
    digest = hashlib.sha256()
    size = 0
    with ExitStack() as stack:
        readers = stack.enter_context(ThreadPoolExecutor(max_workers=len(MODES)))
        sessions = [start_trace(stack, args, source, mode) for mode in MODES]
        while True:
            chunks = [readers.submit(session[0].read, 1 << 20) for session in sessions]
            left, right = [chunk.result() for chunk in chunks]
            if left != right:
                offset = next((i for i, (a, b) in enumerate(zip(left, right)) if a != b),
                              min(len(left), len(right)))
                raise ValueError(f"committed firing stream differs at byte {size + offset}")
            if not left:
                break
            digest.update(left)
            size += len(left)
        outcomes = []
        for mode, (_, process, stdout, stderr) in zip(MODES, sessions):
            status = process.wait()
            stdout.seek(0)
            stderr.seek(0)
            outcomes.append(result(args, mode, status, stdout.read().decode(), stderr.read().decode()))
    if outcomes[0][0] != outcomes[1][0]:
        raise ValueError("verdict records differ")
    record = outcomes[0][0]
    if record.get("tcalc_steps", 0) and size == 0:
        raise ValueError("committed steps are missing from the firing stream")
    return {"input": str(source), "trace_bytes": size, "trace_sha256": digest.hexdigest(),
            "result": record, "residual_nodes": outcomes[1][1]["nodes"]}


def measure(args, source, expected):
    samples = {mode: [] for mode in MODES}
    with tempfile.TemporaryDirectory(prefix="transform-matcher-") as scratch:
        time = Path(scratch) / "time"
        perf = Path(scratch) / "perf"
        for pair in range(args.pairs):
            order = MODES if pair % 2 == 0 else MODES[::-1]
            for mode in order:
                run = subprocess.run(
                    ["perf", "stat", "--no-big-num", "-x,", "-e", "instructions:u", "-o", str(perf), "--",
                     "/usr/bin/time", "-f", "%e %M %U %S", "-o", str(time), *checker(args, source)],
                    capture_output=True, text=True, env=environment(mode), timeout=args.timeout,
                )
                record, setup = result(args, mode, run.returncode, run.stdout, run.stderr)
                if record != expected:
                    raise ValueError(f"{mode} timing run differed from the traced outcome")
                seconds, rss, user, system = time.read_text().split()
                fields = next(line.split(",") for line in perf.read_text().splitlines()
                              if ",instructions:u," in line)
                sample = {"seconds": float(seconds), "peak_kib": int(rss),
                          "cpu_seconds": float(user) + float(system), "instructions": int(fields[0]),
                          **setup}
                samples[mode].append(sample)
                print(json.dumps({"pair": pair + 1, "mode": mode, **sample}), flush=True)
    for mode, runs in samples.items():
        summary = {key: (max if key == "peak_kib" else statistics.median)(run[key] for run in runs)
                   for key in runs[0]}
        print(json.dumps({"mode": mode, "summary": summary}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path, required=True)
    parser.add_argument("--catalogue-sha256", required=True)
    parser.add_argument("--timeout", type=float, default=120)
    parser.add_argument("--steps", type=int)
    parser.add_argument("--pairs", type=int, default=0)
    parser.add_argument("inputs", type=Path, nargs="+")
    args = parser.parse_args()
    args.cetta = args.cetta.resolve()
    if args.timeout <= 0 or args.pairs < 0 or (args.steps is not None and args.steps <= 0):
        parser.error("timeout and step budget must be positive, and pairs must be nonnegative")
    for source in args.inputs:
        try:
            match = compare_trace(args, source)
            print(json.dumps(match), flush=True)
            if args.pairs:
                measure(args, source, match["result"])
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            parser.exit(1, f"{source}: {error}\n")


if __name__ == "__main__":
    main()
