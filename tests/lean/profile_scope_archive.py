"""Compare a LeanScopes question with the corresponding theorem in a module.

Linux, a line-buffered PeTTa REPL and python-zstandard are required. Times
measure the check inside a fresh reader, excluding archive preparation.
RSS is sampled with the REPL idle after the answer. Diagnostic hashes are
a comparison aid. Each input must independently pass the checking policy.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from lean_scope_archive import pack, select


def measure(binary, query):
    with subprocess.Popen(["stdbuf", "-oL", binary, "--quiet", "--lang", "petta", "--repl"],
                          cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        def ask(command):
            proc.stdin.write("!" + command + "\n")
            proc.stdin.flush()
            return proc.stdout.readline().strip()

        try:
            if ask("(import! &self lib_lean)") != "true":
                raise RuntimeError("Lean reader unavailable")
            start = time.perf_counter()
            result = ask(query)
            ms = (time.perf_counter() - start) * 1000
            status = Path(f"/proc/{proc.pid}/status").read_text()
            memory = {key: int(re.search(key + r":\s+(\d+)", status)[1]) for key in ["VmHWM", "VmRSS"]}
            proc.communicate(":quit\n")
            if proc.returncode or not result.startswith("(Report "):
                raise RuntimeError(result)
            return dict(ms=ms, **memory, reply=result)
        finally:
            if proc.poll() is None:
                proc.kill()


def check(binary, directory, full, root, profile, repeat):
    with tempfile.TemporaryDirectory() as work:
        archive, out = Path(work) / "archive", Path(work) / "selected"
        pin = pack(directory, archive)
        wire = select(archive, pin, [root], out)
        index = json.loads((out / "index.json").read_bytes())
        if not index["common"]:
            raise ValueError("the reuse comparison requires a nonempty common prefix")
        prefix = out / index["common"]
        selected = out / index["branches"][0]["file"]
        sizes = dict(directory=(archive / "directory.json").stat().st_size,
                     selected_wire=wire, selected_raw=prefix.stat().st_size + selected.stat().st_size,
                     whole_raw=full.stat().st_size)
        trials = {}
        for label, count in (("selected", 1), ("reuse", repeat), ("whole", 0)):
            if count:
                checks = " ".join(f'($x{i} (lean:check-file {json.dumps(str(selected))} $env))'
                                  for i in range(count))
                report = " ".join(f"$x{i}" for i in range(count))
                code = f'(let* (($env (lean:environment {json.dumps(str(prefix))} native-{profile})) {checks}) (Report {report} (lean:stats $env)))'
            else:
                code = f'(let* (($env (lean:environment {json.dumps(str(full))} native-{profile})) ($th (lean:theorem $env {json.dumps(root)}))) (Report $env (lean:hashes $th) (lean:axioms $th) (lean:stats $env)))'
            row = measure(binary, code)
            result = row["reply"]
            if "(Fault " in result or "(Refused " in result or "(LeanStats " not in result:
                raise RuntimeError(result)
            if count and result.count(f'(Checked (Root "{root}")') != count:
                raise RuntimeError(result)
            matches = re.findall(r'\(Statement "(\w+)"\) \(Proof "(\w+)"\)', result)
            bases = re.findall(r'\(Axioms \(([^()]*)\)\)' if count else
                               r'\(Proof "[^"]+"\)\) \(([^()]*)\) \(LeanStats', result)
            if len(matches) != max(1, count) or len(bases) != max(1, count):
                raise RuntimeError(result)
            observations = [(s, p, sorted(set(re.findall(r'"([^"]*)"', a))))
                            for (s, p), a in zip(matches, bases)]
            if label == "selected":
                reference = observations[0]
            if any(item != reference for item in observations):
                raise ValueError("statement, evidence or assumption mismatch")
            trials[label] = row
        return dict(root=root, profile=profile, repeats=repeat, sizes=sizes, trials=trials)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--binary", type=Path, required=True)
    cli.add_argument("--profile", choices=["standard", "open"], default="standard")
    cli.add_argument("--repeat", type=int, default=6)
    cli.add_argument("directory", type=Path)
    cli.add_argument("full", type=Path)
    cli.add_argument("root")
    args = cli.parse_args()
    if args.repeat < 2:
        cli.error("--repeat must be at least two")
    print(json.dumps(check(args.binary.resolve(), args.directory.resolve(), args.full.resolve(),
                           args.root, args.profile, args.repeat)))
