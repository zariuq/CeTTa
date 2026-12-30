#!/usr/bin/env python3
"""Check ordinary equation promotion against integer arithmetic and the source VM."""

import argparse
import os
from pathlib import Path
import random
import subprocess


class Compare:
    def __init__(self, binary):
        self.binary = str(binary.resolve(strict=True))
        self.observations = 0

    def run(self, source, expected, mode, trace=(), *, language="relay", prepared=None):
        env = dict(os.environ, CETTA_PREPARED_PURE_NATIVE=mode, CETTA_PREPARED_PURE_DEBUG="events")
        for flag in ("CETTA_RELAY_PURE", "CETTA_RELAY_PURE_DEBUG", "CETTA_PREPARED_PURE_REFERENCE"):
            env.pop(flag, None)
        if prepared is not None:
            env["CETTA_RELAY_PURE_DEBUG"] = "1"
        elif mode == "0":
            # Disabling machine code alone still leaves the register interpreter.
            env["CETTA_RELAY_PURE"] = "0"
            env["CETTA_PREPARED_PURE_REFERENCE"] = "1"
        proc = subprocess.run([self.binary, "--lang", language, "-e", source], env=env,
                              capture_output=True, text=True, timeout=30, check=True)
        got = proc.stdout.splitlines()
        want = [f"[{answer}]" for answer in expected]
        if got != want:
            raise AssertionError((language, mode, source, want, got, proc.stderr))
        events = []
        for line in proc.stderr.splitlines():
            if line.startswith("relay.route.v1\t"):
                _, kind, arity, head = line.split("\t")
                events.append(f"{kind} {bytes.fromhex(head).decode()}/{int(arity)}")
        if trace is not None and events != list(trace):
            raise AssertionError((language, mode, source, trace, events))
        if prepared is not None:
            calls = [line.removeprefix("relay-pure: ran closed ")
                     for line in proc.stderr.splitlines() if line.startswith("relay-pure: ran closed ")]
            if calls != prepared:
                raise AssertionError((language, mode, source, prepared, calls))
        self.observations += len(got)

    def compare(self, source, expected, eager, work=()):
        self.run(source, expected, "0")
        self.run(source, expected, "eager", eager)
        self.run(source, expected, "work", work)


def arguments(c):
    rng = random.Random(2179)
    # Different integer inputs use the same image. All registers contribute;
    # neither a permutation nor an omitted argument preserves these weights.
    for n in (1, 2, 3, 5, 8, 15, 16, 17):
        names = [f"$x{i}" for i in range(n)]
        body = "17"
        for i, x in enumerate(names):
            body = f"(- {body} (* {i+1} {x}))"
        code = [f"(= (weighted {' '.join(names)}) {body})"]
        answers = []
        for _ in range(7):
            args = [rng.randrange(-5000, 5000) for _ in names]
            code.append(f"!(weighted {' '.join(map(str, args))})")
            answers.append(17 - sum(i*x for i, x in enumerate(args, 1)))
        trace = [f"compiled weighted/{n}"] + [f"native weighted/{n}"]*len(answers)
        c.compare("\n".join(code), answers, trace if n <= 16 else [])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    c = Compare(parser.parse_args().binary)
    example = Path(__file__).resolve().parents[2] / "examples" / "iterated_functions.metta"
    expected = [10 + 2 * 123 * 2, 10 - 2 * 123 * 3, "(unknown (unknown 4))",
                1 + 21 * 2 - 20 * 3, 100, "()", "(rise (rise 2))", "()", 3 * 2**4]
    for language in ("he", "relay"):
        for mode in ("0", "eager", "work"):
            c.run(example.read_text(), expected, mode, trace=None, language=language)
    arguments(c)
    # Moving a local witness into the surrounding scope changes how
    # many consistent assignments exist, even with no mutable closure.
    scopes = Path(__file__).resolve().parents[2] / "examples/relay/instrument_scope.metta"
    c.compare(scopes.read_text(), [64, 2, "()", "()", 16, 0], [])
    hot = ["compiled sum-observations/2"] + ["native sum-observations/2"]*3
    c.compare("""
        (= (reading $x) (+ $x 3))
        (= (sum-observations $n $total)
           (if (<= $n 0) $total (sum-observations (- $n 1) (+ (reading $n) $total))))
        !(sum-observations 20000 0)
        !(sum-observations 13 0)
        !(sum-observations 2 7)
    """, [20000*20001//2 + 3*20000, 13*14//2 + 39, 2*3//2 + 6 + 7], hot, hot)

    # A failed run owes its entire answer to the source evaluation.
    # Retry only in a new query, not for each of the 1,000 recursive calls.
    overflow = ["compiled loop/2", "declined loop/2", "native loop/2"]
    c.compare("""
        (= (loop $n $x) (if (<= $n 0) (* $x $x) (loop (- $n 1) $x)))
        !(loop 1000 4000000000)
        !(loop 1000 3)
    """, [4000000000**2, 9], overflow, overflow)
    c.compare("""
        (: typed (-> Number Number))
        (= (typed $x) (+ $x 1))
        (= (same $x $x) (+ $x 1))
        (= (twice $x) (amb $x $x))
        (= (stamp $x) (add-atom &self (quote (Seen yes))))
        (= (solo $n) (+ 2 $n))
        !(typed 4)
        !(same 3 3)
        !(same 3 4)
        !(twice 9)
        !(stamp 10)
        !(solo 2.5)
        !(solo 3)
        !(add-atom &self (quote (= (solo $y) (+ 2 $y))))
        !(solo 3)
    """, [5, 4, "(same 3 4)", "9, 9", "()", 4.5, 5, "()", "5, 5"],
              ["compiled solo/1", "native solo/1"])

    # In a fair or metered search a competing result can overtake a long
    # computation. Both the first page and its remaining work are visible.
    metered = """
        (= (loop $n) (if (<= $n 0) $n (loop (- $n 1))))
        !(let $w (work:live (loop 500)) (take $w 1 800))
        !(let $w (search (loop 500)) (take $w 1 800))
        !(let $w (search (amb (loop 500) served)) (take $w 1 800))
        !(let $w (work:live (amb (loop 500) served)) (take $w 1 800))
        !(let $w (search (count (collapse (loop 500)))) (take $w 1 800))
        !(let $w (search (case (loop 500) ((0 hit)))) (take $w 1 800))
        !(let $w (search (superpose ((loop 500) done))) (take $w 2 800))
    """
    pages = (["(Page () paused)"]*2 + ["(Page (served) more)"]*2 +
             ["(Page () paused)"]*2 + ["(Page (done) paused)"])
    c.compare(metered, pages, [])
    c.run(metered, pages, "0", prepared=[])

    # In an exhaustive depth-first query the same alternatives stay in
    # order. Check that each eligible call actually took the selected route.
    full = """
        (= (loop $n) (if (<= $n 0) $n (loop (- $n 1))))
        !(amb (loop 500) served)
        !(count (reify (loop 500)))
        !(case (loop 500) ((0 selected) ($_ wrong)))
        !(superpose ((loop 500) (loop 500)))
        !(work:once (amb (loop 500) served))
        !(reflect (collapse (amb (loop 500) x (loop 500))))
        !(let $c (collapse (loop 9)) (loop 500))
        !(loop 500)
    """
    values = ["0, served", 1, "selected", "0, 0", 0, "0, x, 0", 0, 0]
    calls = ["compiled loop/1"] + ["native loop/1"]*11
    c.compare(full, values, calls, calls)
    c.run(full, values, "0", prepared=["loop/1"]*11)
    # Mutating a primitive does not require changing the Space. Later edits
    # do change the theory; the duplicate must restore two occurrences.
    c.compare("""
        (= (d $x) (+ $x 3))
        (= (calc $x) (* (d $x) 2))
        !(calc 4)
        !(bind! + -)
        !(calc 4)
        !(let $w (work:live (calc 4)) (take $w 1 800))
        !(remove-atom &self (quote (= (d $x) (+ $x 3))))
        !(add-atom &self (quote (= (d $x) (* $x 2))))
        !(calc 4)
        !(add-atom &self (quote (= (d $x) (* $x 2))))
        !(calc 4)
    """, [14, "()", 2, "(Page (2) complete)", "()", "()", 16, "()", "16, 16"],
              ["compiled calc/1", "native calc/1",
               "compiled calc/1", "native calc/1"])
    print(f"PASS: {c.observations} Relay and HE equation observations with Relay route checks")


if __name__ == "__main__":
    main()
