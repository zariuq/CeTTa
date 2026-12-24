#!/usr/bin/env python3
"""What a transaction rests on while other branches act.

In each program one branch is a transaction that reads something, gives a sign outside
and waits for the sign of the other branch, which changes a space in between.  A change
that leaves what the transaction has used as it was is made at once; any other waits for
the transaction as long as its claim lasts, and then the transaction reads again."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import tempfile

FRAME = """!(import! &self (library fs))
!(import! &self (library io))
!(import! &self (library lib_transform))
{setup}
(= (until $sign $left)
   (if (== $left 0) never
       (if (fs:exists $sign) seen (progn (io:sleep 5) (until $sign (- $left 1))))))
(= (step)
   (transaction
     (let* (($found {body})
            ($_ (fs:append-text "{folder}/read" "x"))
            ($sign (until "{folder}/changed" 4000)))
       (found $sign $found))))
(= (other)
   (let* (($sign (until "{folder}/read" 4000))
          ($before (current-time))
          ($_ {change})
          ($after (current-time))
          ($_ (fs:append-text "{folder}/changed" "x")))
     (changed $sign (- $after $before))))
!(collapse (hyperpose ((step) (other))))
"""
TOKENS = "!(add-atom &s (tok 1))\n!(add-atom &s (tok 2))\n!(add-atom &s (one 1))\n!(add-atom &s (cap 5))"

# What is there, what the transaction reads, what changes meanwhile, whether that touches
# what the transaction has used, and what it finds in the end.
STEPS = {
    # One match is enough, whatever else comes or goes.
    "once, one more comes": (TOKENS, "(once (match &s (tok $x) $x))", "(add-atom &s (tok 9))", False, "1"),
    "once, another goes": (TOKENS, "(once (match &s (tok $x) $x))", "(remove-atom &s (tok 2))", False, "1"),
    "once, and then none": (
        TOKENS, "(case (let $x (once (match &s (tok $x) $x)) (if (> $x 5) $x (empty))) (($x $x) (Empty none)))",
        "(add-atom &s (tok 9))", False, "none"),
    "the first answer": (TOKENS, "(match &s (tok $x) $x)", "(add-atom &s (tok 9))", False, "1"),
    "the second match, one more comes": (
        TOKENS, "(let $x (match &s (tok $x) $x) (if (> $x 1) $x (empty)))", "(add-atom &s (tok 9))", False, "2"),
    "the last of many": (
        TOKENS + "\n(= (deep $n) (if (== $n 0) done (let $x (match &s (tok $x) $x) (deep (- $n 1)))))",
        "(once (deep 100))", "(add-atom &s (tok 9))", False, "done"),
    "there is one": (TOKENS, "(case (match &s (tok $x) $x) (($x some)))", "(add-atom &s (tok 9))", False, "some"),
    "the only one there is": (TOKENS, "(match &s (one $x) $x)", "(add-atom &s (one 9))", False, "1"),
    "a transform reads": (TOKENS, "(once (transform &s (read (tok $x)) $x))", "(add-atom &s (tok 9))", False, "1"),
    "a transform takes": (TOKENS, "(once (transform &s (take (tok $x)) $x))",
                          "(progn (add-atom &s (tok 9)) (remove-atom &s (tok 2)))", False, "1"),
    "a transform fires twice": (
        TOKENS, "(let $x (transform &s (read (tok $x)) $x) (if (> $x 1) $x (empty)))",
        "(add-atom &s (tok 9))", False, "2"),
    "a transform calls a function": (
        TOKENS + "\n(= (first) (once (match &s (tok $x) $x)))",
        "(once (transform &s (, (take (one $n)) (let $x (first))) ($n $x)))", "(add-atom &s (cap 9))", False, "(1 1)"),
    "one of each": (TOKENS, "(let $c (match &s (cap $c) $c) (once (match &s (tok $x) ($c $x))))",
                    "(progn (add-atom &s (cap 9)) (add-atom &s (tok 9)))", False, "(5 1)"),
    "a conjunction": (TOKENS, "(once (match &s (, (tok $x) (cap $c)) ($x $c)))",
                      "(progn (add-atom &s (tok 9)) (add-atom &s (cap 9)) (remove-atom &s (tok 2)))", False, "(1 5)"),
    "a conjunction in the own space": (
        "(tok 1)\n(tok 2)\n(cap 5)", "(once (match &self (, (tok $x) (cap $c)) ($x $c)))",
        "(progn (add-atom &self (tok 9)) (add-atom &self (cap 9)) (remove-atom &self (tok 2)))", False, "(1 5)"),
    # The match itself, that there is none, and what comes after it, are used.
    "the match goes": (TOKENS, "(once (match &s (tok $x) $x))", "(remove-atom &s (tok 1))", True, "2"),
    "there was none": (TOKENS, "(case (once (match &s (none $x) $x)) (($x some) (Empty none)))",
                       "(add-atom &s (none 1))", True, "some"),
    "the second match goes": (TOKENS, "(let $x (match &s (tok $x) $x) (if (> $x 1) $x (empty)))",
                              "(transaction (progn (remove-atom &s (tok 2)) (add-atom &s (tok 3))))", True, "3"),
    "all of many fail": (
        TOKENS + "\n(= (deep $n) (if (== $n 0) (match &s (none $x) $x) (let $x (match &s (one $x) $x) (deep (- $n 1)))))",
        "(case (once (deep 100)) (($x $x) (Empty none)))", "(add-atom &s (none 7))", True, "7"),
    "the last of many tried goes": (
        "\n".join(f"!(add-atom &s (num {n}))" for n in range(40)),
        "(let $x (match &s (num $x) $x) (if (> $x 30) $x (empty)))", "(remove-atom &s (num 31))", True, "32"),
    "one comes after two failed around a choice of many": (
        TOKENS + "\n(= (deep $n) (if (== $n 0) done (let $x (match &s (cap $x) $x) (deep (- $n 1)))))\n!(add-atom &s (cap 6))",
        "(case (let $x (match &s (tok $x) $x) (let $done (once (deep 100)) (if (> $x 2) $x (empty))))"
        " (($x $x) (Empty none)))", "(add-atom &s (tok 3))", True, "3"),
    "one comes for one of many that fail": (
        "\n".join(f"!(add-atom &s (level {n} 0))" for n in range(1, 61))
        + "\n(= (deep $n $sum) (if (== $n 0) (if (> $sum 0) $sum (empty))"
        " (let $x (match &s (level $n $x) $x) (deep (- $n 1) (+ $sum $x)))))",
        "(case (once (deep 60 0)) (($x $x) (Empty none)))", "(add-atom &s (level 30 7))", True, "7"),
    "one comes after the only one failed": (
        TOKENS, "(case (let $x (match &s (one $x) $x) (if (> $x 1) $x (empty))) (($x $x) (Empty none)))",
        "(add-atom &s (one 3))", True, "3"),
    "what a transform read goes": (TOKENS, "(once (transform &s (read (tok $x)) $x))",
                                   "(remove-atom &s (tok 1))", True, "2"),
    "a transform fires no more": (
        TOKENS, "(case (let $x (transform &s (read (one $x)) $x) (if (> $x 1) $x (empty))) (($x $x) (Empty none)))",
        "(add-atom &s (one 3))", True, "3"),
    "no transform fired": (TOKENS, "(case (once (transform &s (take (none $x)) $x)) (($x $x) (Empty none)))",
                           "(add-atom &s (none 7))", True, "7"),
    "a later leg's match goes": (TOKENS, "(once (match &s (, (tok $x) (cap $c)) ($x $c)))",
                                 "(transaction (progn (remove-atom &s (cap 5)) (add-atom &s (cap 6))))", True, "(1 6)"),
    "a later leg's match goes in the own space": (
        "(tok 1)\n(tok 2)\n(cap 5)", "(once (match &self (, (tok $x) (cap $c)) ($x $c)))",
        "(transaction (progn (remove-atom &self (cap 5)) (add-atom &self (cap 6))))", True, "(1 6)"),
    "a later leg's match goes before it is read": (
        TOKENS + "\n!(add-atom &s (cap 1))\n!(add-atom &s (cap 2))",
        "(case (let $x (match &s (, (tok $x) (cap $x)) $x) (if (== $x 1) (progn WAIT (empty)) $x))"
        " (($x $x) (Empty none)))", "(remove-atom &s (cap 2))", True, "none"),
    "one goes in the own space before it is read": (
        "(tok 1)\n(tok 2)\n(cap 1)\n(cap 2)\n(cap 5)",
        "(case (let $x (match &self (, (tok $x) (cap $x)) $x) (if (== $x 1) (progn WAIT (empty)) $x))"
        " (($x $x) (Empty none)))", "(remove-atom &self (cap 2))", True, "none"),
    "no two went together": (
        TOKENS, "(case (once (match &s (, (tok $x) (cap $x)) $x)) (($x $x) (Empty none)))",
        "(add-atom &s (tok 5))", True, "5"),
    "one comes after the only one of its space failed": (
        "!(add-atom &o (one 1))",
        "(case (let $x (match &o (one $x) $x) (if (> $x 1) $x (empty))) (($x $x) (Empty none)))",
        "(add-atom &o (one 3))", True, "3"),
    "one comes and all are counted": (TOKENS, "(length (collapse (match &s (tok $x) $x)))",
                                      "(add-atom &s (tok 9))", True, "3"),
}


# A space is read through its index once it has a number of atoms.
MORE = "".join(f"\n(more {n})\n!(add-atom &s (more {n}))" for n in range(20))


def run(binary, workers, more, name):
    setup, body, change, touches, right = STEPS[name]
    setup += MORE if more else ""
    with tempfile.TemporaryDirectory(prefix="cetta-steps-", dir=os.environ.get("TMPDIR")) as folder:
        program = Path(folder) / "program.metta"
        body = body.replace("WAIT", f'(fs:append-text "{folder}/read" "x") (until "{folder}/changed" 4000)')
        program.write_text(FRAME.format(setup=setup, body=body, change=change, folder=folder))
        done = subprocess.run([binary, "--lang", "petta", "--num-threads", str(workers), str(program)],
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, timeout=120)
    found = re.search(r"\(found seen (.*?)\)(?= \(changed|\)$)", done.stdout, re.M)
    changed = re.search(r"\(changed seen ([\d.e-]+)\)", done.stdout)
    if done.returncode == 0 and found and changed and found[1] == right and \
            (touches or float(changed[1]) < 0.5):
        return None
    return f"FAIL: {name} on {workers} workers{' in a larger space' if more else ''}, status {done.returncode}, wanted {right}" \
           f"{'' if touches else ' and no wait'}\n{done.stdout}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    options = parser.parse_args()
    binary = str(options.binary.resolve())
    cases = [(workers, more, name) for name in STEPS for workers in (2, 4) for more in (False, True)]
    with ThreadPoolExecutor(options.jobs) as pool:
        failures = [text for text in pool.map(lambda case: run(binary, *case), cases) if text]
    assert not failures, "\n".join(failures[:int(os.environ.get("SHOW", 4))]) + f"\n{len(failures)} of {len(cases)} runs"
    print(f"PASS: transactions rest on what they have used, in {len(cases)} runs")


if __name__ == "__main__":
    main()
