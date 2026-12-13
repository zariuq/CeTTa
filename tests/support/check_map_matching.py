#!/usr/bin/env python3
"""A relational read must see every unifiable map entry in insertion order."""
from itertools import product
import os
from pathlib import Path
import subprocess
import sys


def observe(binary, lang, policy, storage, entries, queries, stress):
    source = [f"!(bind! &m (new-space map {policy} {storage}))",
              "!(bind! &sink (new-space))"]
    source.extend(f"!(add-atom &m {entry})" for entry in entries)
    source.extend(queries)
    result = subprocess.run([binary, "--lang", lang, "--profile", "extended",
                             "-e", "\n".join(source)], capture_output=True,
                            text=True, timeout=30, check=True,
                            env=dict(os.environ, CETTA_PETTA_COLLECT_STRESS=str(int(stress)),
                                     CETTA_GC_BUDGET_MB="1" if stress else "32"))
    assert not result.stderr, result.stderr
    return [line.strip("[]") for line in result.stdout.splitlines()
            if line.startswith(("(observed ", "[(observed "))]


def probes(key, other):
    return [f"!(observed (collapse (match &m ({key} $v) $v)))",
            f"!(observed (collapse (match &m ({other} $v) $v)))",
            f"!(observed (collapse (transform &m (read ({key} $v)) $v)))",
            f"!(observed (collapse (transform &m (once (read ({key} $v))) $v)))",
            f"!(observed (collapse (transform &m (absent ({other} open)) forbidden &sink)))",
            "!(observed (collapse (get-atoms &sink)))"]


def check(binary, lang, policy, entries, queries, expected, stress=False):
    for storage in ("strict", "full"):
        actual = observe(binary, lang, policy, storage, entries, queries, stress)
        wanted = [f"(observed ({values}))" for values in expected]
        if actual != wanted:
            raise AssertionError((lang, policy, storage, len(entries), entries[:3], actual, wanted))


def main():
    binary = Path(sys.argv[1]).resolve()
    cases = 0
    for lang, policy in product(("he", "petta"), ("refuse", "replace")):
        for size, reverse, keys in product((15, 16, 17, 31, 32, 33), (False, True), (
                ("$key", "red", "blue"),
                ("(score $person)", "(score alice)", "(score bob)"))):
            general, key, other = keys
            entries = [f"({general} open)", f"({key} exact)"]
            if reverse:
                entries.reverse()
            entries.extend(f"(p{i} value)" for i in range(size - 2))
            both = "exact open" if reverse else "open exact"
            check(binary, lang, policy, entries, probes(key, other),
                  [both, "open", both, both.split()[0], "", ""], size == 33)
            cases += 1
        check(binary, lang, policy, ["[a]", "[b]"], [
            "!(observed (collapse (match &m [a] first)))",
            "!(observed (collapse (match &m [b] second)))",
        ], ["first", "second"])
        padding = [f"(p{i} value)" for i in range(32)]
        # A take removes the selected occurrence, including an open key.
        # Subsequent negative premises must use the changed inventory.
        check(binary, lang, policy, padding + ["((score $x) open)", "((score a) exact)"], [
            "!(observed (collapse (transform &m (once (take ((score a) $v))) $v)))",
            "!(observed (collapse (match &m ((score a) $v) $v)))",
            "!(observed (collapse (transform &m (absent ((score b) open)) safe &sink)))",
            "!(observed (collapse (get-atoms &sink)))",
            "!(add-atom &m ((score $again) open))",
            "!(observed (collapse (match &m ((score a) $v) $v)))",
            "!(observed (collapse (transform &m (absent ((score b) open)) unsafe &sink)))",
            "!(observed (collapse (get-atoms &sink)))",
        ], ["open", "exact", "1", "safe", "exact open", "", "safe"], True)
        # A callable alias in the evaluating Space does not rename the keys
        # of a separate dictionary whose raw occurrences are being read.
        check(binary, lang, policy, padding + ["(red exact)", "($k open)"], [
            "(=e red rouge)",
            "!(observed (collapse (match &m (rouge $v) $v)))",
            "!(observed (collapse (transform &m (read (rouge $v)) $v)))",
        ], ["open", "open"])
        entries = padding + ["((pair $x $x) repeat)", "((pair a $v) left)",
                             "((pair a b) exact)", "((pair $k b) right)"]
        check(binary, lang, policy, entries, [
            "!(observed (collapse (match &m ((pair a a) $v) $v)))",
            "!(observed (collapse (match &m ((pair a b) $v) $v)))",
            "!(remove-atom &m ((pair $z b) right))",
            "!(observed (collapse (match &m ((pair a b) $v) $v)))",
            "!(remove-atom &m ((pair a $z) left))",
            "!(add-atom &m ((pair a $t) later))",
            "!(observed (collapse (match &m ((pair a b) $v) $v)))",
        ], ["repeat left", "left exact right", "left exact", "exact later"], True)
        check(binary, lang, policy, padding + ["($k $k)", "(red exact)"], [
            "!(observed (collapse (match &m (red $v) $v)))",
            "!(observed (collapse (match &m (green $v) $v)))",
            "!(observed (collapse (match &m (green red) impossible)))",
        ], ["red exact", "green", ""], True)
        check(binary, lang, policy, padding + ["(1 integer)", "(1.0 decimal)"], [
            "!(observed (collapse (match &m (1 $v) $v)))",
        ], ["integer decimal" if lang == "he" else "integer"])
        check(binary, lang, policy, padding + ["([a $x] list)", "([a b] exact)"], [
            "!(observed (collapse (match &m ([a b] $v) $v)))",
            "!(observed (collapse (match &m ([a c] $v) $v)))",
        ], ["list exact", "list"])
        check(binary, lang, policy, padding + ["((-0.0 tag) kept)"], [
            "!(observed (collapse (match &m ((0.0 tag) $v) $v)))",
            "!(remove-atom &m ((0.0 tag) kept))",
            "!(observed (collapse (match &m ((-0.0 tag) $v) $v)))",
        ], ["kept", ""] if lang == "he" else ["", "kept"])
        check(binary, lang, policy, padding + ["(($f alice) any)", "((score alice) exact)"], [
            "!(observed (collapse (match &m ((score alice) $v) $v)))",
            "!(observed (collapse (match &m ((score bob) $v) $v)))",
        ], ["any exact", ""])
        if policy == "replace":
            check(binary, lang, policy, padding + ["((score $x) old)", "((score a) exact)"], [
                "!(add-atom &m ((score $y) new))",
                "!(observed (collapse (match &m ((score a) $v) $v)))",
                "!(remove-atom &m ((score $who) new))",
                "!(observed (collapse (match &m ((score a) $v) $v)))",
                "!(observed (collapse (transform &m (absent ((score b) new)) cleared &sink)))",
                "!(observed (collapse (get-atoms &sink)))",
            ], ["new exact", "exact", "1", "cleared"], True)
    example = Path(__file__).resolve().parents[2] / "examples/petta/service_registry.metta"
    run = subprocess.run([binary, "--lang", "petta", "--profile", "extended", example],
                         capture_output=True, text=True, timeout=30, check=True)
    assert not run.stderr and run.stdout.splitlines() == [
        "true", "true", "(shared local)", "(shared)", "true", "(shared)", "()",
        "(queued ())", "true", "(upgraded)", "(1)", "(queued ((needed (translate bob))))",
    ], (run.stdout, run.stderr)
    print(f"PASS: {cases} ordered map histories plus edits, correlated variables, numbers and absence")


if __name__ == "__main__":
    main()
