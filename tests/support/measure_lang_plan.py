#!/usr/bin/env python3
"""Compare checked end-to-end runs with and without sharing a program plan."""
import argparse
import hashlib
import json
import statistics
import subprocess
import time
from pathlib import Path

from check_lang_chr import MINIMUM
from check_lang_library import raw


def program(language, source, mode, count):
    a, b = {"CHR": ("(minimum 3)", "(minimum 9)"),
            "Datalog": ('(Edge "a" "b")', '(Edge "x" "y")')}[language]
    fields = [f"($l (lang:load {language}))", "($a (new-space))", "($b (new-space))",
              f"($_ (add-atom $a {a}))", f"($_ (add-atom $b {b}))"]
    text = raw(source)
    if mode == "plan":
        fields.append(f"($p (lang:compile $l {text}))")
        text = "$p"
    for i in range(count):
        space = "$b" if i % 2 else "$a"
        fields.append(f"($r{i} (lang:eval $l {space} 1000000 {text}))")
    answer = "(Bench " + " ".join(f"$r{i}" for i in range(count)) + ")"
    if not count:
        answer = "(case $p (((LangProgramV1 $h) Compiled)))" if mode == "plan" else "(lang:module $l)"
        if mode == "source":
            answer = "(case $l (((LangDefinitionV1 $h) Loaded)))"
    return "!(import! &self lang)\n!(let* (" + " ".join(fields) + ") " + answer + ")"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--repetitions", type=int, default=5)
    parser.add_argument("--calls", type=int, default=8)
    args = parser.parse_args()
    if args.repetitions < 1 or args.calls < 2:
        parser.error("need at least one pair and two repeated calls")
    binary = args.binary.resolve(strict=True)
    g = Path(__file__).resolve().parents[2] / "tests/lang/reachability.dl"
    report = {"binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
              "clock": "wall milliseconds including process startup and language loading", "samples": []}
    for language, source in [("CHR", MINIMUM), ("Datalog", g.read_text())]:
        for count in (0, 1, args.calls):
            times = {"source": [], "plan": []}
            for repetition in range(args.repetitions):
                answers = []
                for mode in (("plan", "source") if repetition % 2 else ("source", "plan")):
                    expr = program(language, source, mode, count)
                    begin = time.perf_counter_ns()
                    result = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "-e", expr],
                                            capture_output=True, timeout=180, check=True)
                    times[mode].append((time.perf_counter_ns() - begin) / 1e6)
                    answer = result.stdout.splitlines()[-1]
                    if count:
                        if not answer.startswith(b"(Bench ") or answer.count(b"(LangCompleteV1 ") != count:
                            raise ValueError((language, mode, "incomplete run", answer[:160]))
                        answers.append(answer)
                    elif answer != (b"Compiled" if mode == "plan" else b"Loaded"):
                        raise ValueError((language, mode, "setup failed", answer[:160]))
                if count and answers[0] != answers[1]:
                    raise ValueError((language, count, "source/plan answer mismatch"))
            report["samples"].append({"language": language, "calls": count, "ms": times,
                                      "median_ms": {k: statistics.median(v) for k, v in times.items()}})
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
