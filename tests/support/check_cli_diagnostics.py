#!/usr/bin/env python3
"""Check CLI errors while preserving source effects and uninterpreted data."""
import errno
import os
from pathlib import Path
import re
import select
import signal
import subprocess
import sys
import tempfile


def check_help_flags(root, run):
    """Compare each command's help with the options parsed by that command."""
    def options(*paths):
        source = "\n".join((root / p).read_text() for p in paths)
        return set(re.findall(r'(?:strcmp|same)\(argv\[(?:i|1)\],\s*"(--[^"= ]+)"\)', source))

    def flags(text):
        return set(re.findall(r"--[A-Za-z0-9-]+", text))

    def compare(command, accepted, shown):
        if accepted != shown:
            raise AssertionError(f"{command} missing {sorted(accepted - shown)}, "
                                 f"unknown {sorted(shown - accepted)}")

    top = run("--help")
    nested = run("--oslf", "--help")
    top.check_returncode()
    nested.check_returncode()
    oslf = options("native/oslf/cli.c", "native/oslf/evidence.c")
    compare("oslf", oslf, flags(nested.stdout + nested.stderr) | {"--help"})
    shown = set()
    for line in (top.stdout + top.stderr).splitlines():
        parts = re.split(r"(?<=\s)--oslf(?=\s|$)", line, maxsplit=1)
        shown.update(flags(parts[0]))
        if len(parts) == 1:
            continue
        shown.add("--oslf")
        if not flags(parts[1]) <= oslf:
            raise AssertionError(f"unknown OSLF option in {line}")
    compare("cetta", options("src/main.c"), shown)


def main():
    binary = Path(sys.argv[1]).resolve()
    root = Path(__file__).resolve().parents[2]
    environment = dict(os.environ, LC_ALL="C")
    checks = 0
    with tempfile.TemporaryDirectory(prefix="cli-diagnostics-", dir=root / "runtime") as work:
        directory = Path(work)
        malformed = "; source origin\n(Alpha λ\n"
        (directory / "malformed.metta").write_text(malformed, encoding="utf-8")
        (directory / "-literal.metta").write_text("!(+ 20 22)\n", encoding="utf-8")

        def run(*arguments):
            return subprocess.run([str(binary), *arguments], cwd=directory,
                                  env=environment, text=True, capture_output=True,
                                  timeout=30)

        check_help_flags(root, run)
        checks += 1
        for option in ("--not-a-cetta-option", "--lang=he", "-Z"):
            result = run(option)
            assert result.returncode == 2 and "unknown option" in result.stderr, result
            assert "could not read" not in result.stderr, result
            checks += 1
        for language in ("petta", "he"):
            for arguments in (("-e", malformed), ("malformed.metta",)):
                result = run("--lang", language, *arguments)
                assert result.returncode != 0, result
                assert re.search(r"line 3, column 1", result.stderr), result
                if len(arguments) == 1:
                    assert "malformed.metta" in result.stderr, result
                checks += 1
            result = run("--lang", language, "missing-input.metta")
            assert result.returncode != 0 and "missing-input.metta" in result.stderr, result
            assert os.strerror(errno.ENOENT) in result.stderr, result
            checks += 1
            result = run("--lang", language, "--", "-literal.metta")
            assert result.returncode == 0 and "42" in result.stdout, result
            checks += 1
            result = run("--lang", language, "-e", "!(unregistered-diagnostic-control 42)")
            assert result.returncode == 0 and "unregistered-diagnostic-control" in result.stdout, result
            checks += 1
        result = run("--lang", "he", "-e", "!(println! before-error)\n(\n")
        assert result.returncode != 0 and "before-error" in result.stdout, result
        assert "line 3, column 1" in result.stderr, result
        checks += 1
        # The small numbers are answers of the languages and the checkers. A
        # memory fault is none of them: the process ends as its signal does.
        endless = "!(println! started)\n(= (count $n) (count (+ $n 1)))\n!(count 0)"
        for language in ("petta", "he"):
            running = subprocess.Popen([str(binary), "--lang", language, "-e", endless], cwd=directory,
                                       env=environment, text=True, stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE)
            try:
                assert select.select([running.stdout], [], [], 30)[0], "no output"
                assert running.stdout.readline() == "started\n"
                running.send_signal(signal.SIGSEGV)
                _, error = running.communicate(timeout=30)
            finally:
                running.kill()
            assert running.returncode in (-signal.SIGSEGV, 128 + signal.SIGSEGV), running.returncode
            assert "memory fault" in error, error
            checks += 1
    print(f"CliDiagnostics {checks} controls pass; file origins, reader positions, option errors, inert data and memory faults")


if __name__ == "__main__":
    main()
