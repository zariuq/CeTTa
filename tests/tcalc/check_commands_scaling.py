#!/usr/bin/env python3
"""A command costs what it reads and changes, not what its store holds or held.

Each program, with N and with 8N commands or questions, must cost at most
24 times as much with 8N. Linear work gives about 8, and work on the whole
store for each of them about 64:
- a store that grows: every command reads an atom that it names by one of its
  arguments, and puts one;
- a store that turns over: every command takes the oldest atom and puts one;
- a store of one atom: every command replaces it, and a question reads it;
- a store with gaps: a third of its atoms is taken, and every question reads
  the one atom of another operation;
- many answers: one question has them all, each from two inferences;
- many lines in a session: each proof needs that something is absent.

usage: check_commands_scaling.py CETTA SESSION
where SESSION is tests/tcalc/tcalc_session_main.c, compiled."""
from pathlib import Path
import resource
import subprocess
import sys
import tempfile


def grows(n):
    return "\n".join(["(edge 0 1)", "(admit extends (read (extend $y $z)) (read (edge $x $y)) --- (edge $y $z))",
                      *[f"(fire extend {i} {i + 1})" for i in range(1, n)], ""])


def turns_over(n):
    return "\n".join([*[f"(job {i} waits)" for i in range(n)],
                      "(admit does (read (do $x)) (take (job $x $how)) --- (done $x $how))",
                      *[f"(fire do {i})" for i in range(n)], ""])


def replaces(n):
    return "\n".join(["(item 0)", "(mode items (in $x))", "(infer items (read (item $x)) --- (items $x))",
                      "(admit turns (read (turn $x $y)) (take (item $x)) --- (item $y))",
                      *[f"(fire turn {i} {i + 1})\n(query items {i + 1})" for i in range(n)], ""])


def leaves_gaps(n):
    return "\n".join([*[f"(job {i})" for i in range(n)], "(item 0)",
                      "(mode items (in $x))", "(infer items (read (item $x)) --- (items $x))",
                      "(admit does (read (do $x)) (take (job $x)) --- (done $x))",
                      *[f"(fire do {i})" for i in range(0, n, 3)], *["(query items 0)"] * n, ""])


def many_answers(n):
    return "\n".join(["(mode says (in) (out $word))",
                      *[f'(infer says-{i} --- (says "{i % n}"))' for i in range(2 * n)], "(query says)", ""])


def many_lines(n):
    logic = '(mode holds (in $x))\n(mode lacks (in $x))\n(infer lacks (absent (holds $x)) --- (lacks $x))\n'
    proof = '(proof (lacks "none") (derivation (inference (sequent 1 (arguments "none") (arguments) (context)) 0)))'
    return logic, "\n".join([*[f'(given line-{i} (sequent (context) (holds "{i}")))' for i in range(n)], *[proof] * n, ""])


def session_cost(session, program):
    with tempfile.TemporaryDirectory() as folder:
        paths = [Path(folder) / "logic.tcalc", Path(folder) / "commands"]
        for path, text in zip(paths, program): path.write_text(text)
        before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime
        done = subprocess.run([session, *map(str, paths)], capture_output=True, text=True, timeout=600)
        after = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime
    assert done.returncode == 0, done.stderr
    assert done.stdout.count("(proof checked)") == program[1].count("(proof "), done.stdout[-400:]
    return after - before


def cost(cetta, program):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "commands.tcalc"
        path.write_text(program)
        before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime
        done = subprocess.run([cetta, "--lang", "tcalc", str(path)], capture_output=True, text=True, timeout=600)
        after = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime
    assert done.returncode == 0, done.stderr
    said = [line for line in done.stdout.split("\n") if line.startswith(("(fired ", "(queried "))]
    assert len(said) == program.count("(fire ") + program.count("(query "), len(said)
    assert all(line.endswith((" published)", " answered)")) for line in said)
    return after - before


def main():
    said = []
    for what, program, runner, measured in (
            ("a store that grows", grows, sys.argv[1], cost), ("a store that turns over", turns_over, sys.argv[1], cost),
            ("a store of one atom", replaces, sys.argv[1], cost), ("a store with gaps", leaves_gaps, sys.argv[1], cost),
            ("a question with many answers", many_answers, sys.argv[1], cost),
            ("a session with many lines", many_lines, sys.argv[2], session_cost)):
        small = min(measured(runner, program(4000)) for _ in range(3))
        large = min(measured(runner, program(32000)) for _ in range(2))
        ratio = large / max(small, 0.01)
        said.append(f"{what}: {small:.2f} s for 4000, {large:.2f} s for 32000 ({ratio:.1f}x)")
        assert ratio <= 24, said[-1]
    print("PASS: no command, question, answer or proof costs more on a larger store; " + "; ".join(said))


main()
