#!/usr/bin/env python3
"""What a variable holds stays a value in the code of a PeTTa transform.

A transform that finds what it needs is its code: (transform &s (read (one)) CODE) answers and
prints what CODE does in the same place, and a waiting transform does when it fires.  CODE names
a variable that holds a call, (boom), which would print BOOM if naming it ran it.  The value
comes there in every way a program has, and the transform stands in every kind of place.  Each
program is written once with CODE alone and once for every transform around it, and the lines
have to be the same."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import count
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HEAD = """!(import! &self (library waiting))
(= (boom) (progn (println! BOOM) bang))
(= (one-plus $x) (+ $x 1))
(= (show $x) (shown $x))
(= (held $x) (h2 $x))
(= (mk $x) (box $x))
!(bind! &s (new-space))
!(add-atom &s (one))
!(add-atom &s (two 2))
!(bind! &out (new-space))
!(bind! &k (new-space))
!(add-atom &k (kept (boom)))
"""

# How $v comes to hold the value: definitions, and what is asked.  F and G are names of this case.
CARRIERS = {
    "let": ("", "(let $v (quote (boom)) CALL)"),
    "let*": ("", "(let* (($u (quote (boom))) ($v $u)) CALL)"),
    "parameter": ("(: F (-> Atom %Undefined%))\n(= (F $v) CALL)", "(F (boom))"),
    "second equation": ("(: F (-> Atom Atom %Undefined%))\n(= (F a $v) CALL)\n(= (F b $v) CALL)", "(F b (boom))"),
    "expression": ("(: G (-> Expression %Undefined%))\n(= (G $v) CALL)", "(G (boom))"),
    "match": ("", "(match &k (kept $v) CALL)"),
    "match in a function": ("(= (F) (match &k (kept $v) CALL))", "(F)"),
    "handed on": ("(= (G $v) CALL)\n(= (F) (let $w (quote (boom)) (G $w)))", "(F)"),
    "within a value": ("(= (G $v) CALL)\n(= (F) (let $w (quote (box (boom) 1)) (G $w)))", "(F)"),
    "part of a value": ("(= (G ($k $v)) CALL)", "(let $w (quote (key (boom))) (G $w))"),
    "case": ("(= (G $x) (case $x (((pair $v $n) CALL) ($_ none))))", "(let $w (quote (pair (boom) 2)) (G $w))"),
    "branch": ("(= (F) (let $v (quote (boom)) (hyperpose (CALL))))", "(F)"),
    "two branches": ("(= (G $v) CALL)\n(= (F) (let $w (quote (boom)) (hyperpose ((G $w) (G $w)))))",
                     "(println! (size (collapse (F))))"),
    "transaction": ("(= (G $v) (transaction CALL))", "(let $w (quote (boom)) (G $w))"),
    "catch": ("(= (G $v) (catch CALL))", "(let $w (quote (boom)) (G $w))"),
    "function argument": ("(= (G $h $v) (let $u ($h 1) (progn (println! (u $u)) CALL)))",
                          "(let $w (quote (boom)) (G one-plus $w))"),
    "recursion": ("(= (G $n $v) (if (== $n 0) CALL (G (- $n 1) $v)))", "(let $w (quote (boom)) (G 3 $w))"),
    "map": ("(= (F) (map-atom ((boom) 2 (box (boom))) $v CALL))", "(F)"),
    "fold": ("(= (G $a $v) CALL)\n(= (F) (foldl-atom ((boom)) 0 $a $v (G $a $v)))", "(F)"),
    "superpose": ("(= (F) (let $v (superpose ((boom) 3)) CALL))", "(println! (all (collapse (F))))"),
    "after a definition": ("(= (G $v) (let $d (add-atom &self (= (late) 1)) CALL))", "(let $w (quote (boom)) (G $w))"),
    "closure": ("(= (G $v) (|-> ($q) CALL))\n(= (F) (let $w (quote (boom)) (let $c (G $w) ($c 1))))", "(F)"),
    "lambda": ("(= (F) (let $v (quote (boom)) ((|-> ($q) CALL) 1)))", "(F)"),
    "one variable twice": ("(= (G $v) CALL)", "(let $w (quote (pr $a $a (boom))) (G $w))"),
    "two variables": ("(= (G $v) CALL)", "(let $w (quote (pr $a $b (boom))) (G $w))"),
}
PLACES = {
    "alone": "CALL",
    "argument": "(println! (p CALL))",
    "held argument": "(println! (h (held CALL)))",
    "if": "(if (== 1 1) CALL no)",
    "let": "(let $r CALL (println! (r $r)))",
    "progn": "(progn (println! before) CALL)",
    "collapse": "(println! (c (collapse CALL)))",
    "once": "(println! (o (once CALL)))",
    "twice": "(println! (t CALL CALL))",
}
# The answers of a transform have variables of their own.
APART = {("one variable twice", "twice"), ("two variables", "twice")}
# How often these reach the place; what runs side by side races for a space.
SEVERAL = {"two branches": 2, "superpose": 2, "map": 3}
CODES = {
    "data": "(made (one-plus 1) $v)",
    "variable": "$v",
    "call": "(show $v)",
    "eval": "(ran (eval $v))",
    "let": "(let $y (one-plus 2) (made $y $v (deep ($v))))",
    "quoted": "(quote (q $v (one-plus 1)))",
    "written function": "((|-> ($z) (pair $z $v)) 1)",
    "error": "(catch ((|-> ($z) (/ 1 $z)) 0))",
    "space": "(progn (add-atom &out (o $v)) (collapse (match &out (o $z) (z $z))))",
    "map": "(map-atom (1 2) $z (pair $z $v))",
    "fold": "(foldl-atom (1 2) 0 $x $z (pair $x $z $v))",
    "case": "(case (one-plus 1) ((2 (two $v)) ($z (other $v))))",
    "let*": "(let* (($y (one-plus 1)) ($z (box $v))) (got $y $z))",
    "empty list": "(if (== (collapse (match &out $v yes)) ()) (box ()) $v)",
    "answers": "(superpose ($v (one-plus 1)))",
}
PLAIN = "CODE"
NOW = {
    "nothing asked": "(transform &s () CODE)",
    "read": "(transform &s (read (one)) CODE)",
    "two reads": "(transform &s (, (read (one)) (read (two $t))) CODE)",
    "question": "(transform &s (, (read (one)) (let $q (one-plus 5))) CODE)",
    "else, not needed": "(else (transform &s (read (one)) CODE) never)",
    "else": "(else (transform &s (read (no-one)) never) CODE)",
    "choose": "(choose (transform &s (read (no-one)) never) (transform &s (read (one)) CODE))",
}
SHOWN = "(println! (w CODE))"
# Only in the place "alone", printing itself; TICK is an atom of this case, which is sent afterwards.
LATER = {
    "await, at once": "(await (transform &s (read (one)) (println! (w CODE))))",
    "await": "(await (transform &s (take TICK) (println! (w CODE))))",
    "whenever": "(whenever (transform &s (take TICK) (println! (w CODE))))",
    "await choose": "(await (choose (transform &s (take (tock)) never) (transform &s (take TICK) (println! (w CODE)))))",
    "par": "(par (println! (w CODE)))",
    "asked": "(println! (w (transform &s (let $aq CODE) $aq)))",
    "asked, left side": "(println! (w (transform &s (let (box $aq) (mk CODE)) $aq)))",
    "asked by one that waits": "(await (transform &s (, (take TICK) (let $aq CODE)) (println! (w $aq))))",
}
VARIABLE = re.compile(r"\$[A-Za-z_][\w.\-]*(?:#\d+)*|\$_?\d+(?:#\d+)*")


def cases(carrier, later):
    for place in PLACES if not later else ["alone"]:
        for code in CODES:
            races = code == "space" and carrier in SEVERAL and (later or carrier == "two branches")
            # A form that leaves a transform waiting has one answer, whatever its code has.
            if not races and (code != "answers" if later else (carrier, place) not in APART):
                yield place, code


def program(carrier, around, later):
    """Every place and every code for CARRIER, with AROUND in place of CODE."""
    text = [HEAD]
    defined, asked = CARRIERS[carrier]
    if later:
        asked = asked.replace("(all (collapse", "(size (collapse")
    for number, (place, code) in enumerate(cases(carrier, later)):
        uses = count()

        def own(_):
            # In one function the same name is one variable, so each use has its own.
            use = next(uses)
            return re.sub(r"\$(aq|[tqxyz])\b", lambda name: f"{name.group()}{use}",
                          around.replace("CODE", CODES[code])).replace("TICK", f"(tick {number})")

        here = re.sub("CALL", own, PLACES[place])
        names = lambda part: re.sub(r"\b([FG])\b", lambda name: f"{name.group().lower()}-{number}",
                                    part).replace("CALL", here)
        text += [names(defined), f"!(println! (case {number}))", f"!(let $done {names(asked)} done)"]
        if later and "TICK" in around:
            text += [f"!(add-atom &s (tick {number}))"] * SEVERAL.get(carrier, 1)
    return "\n".join(text + ["!(println! (case end))", ""])


def lines(output):
    """What each case has printed, a variable named by where it first stands in its line."""
    printed, here = {}, None
    for line in output.splitlines():
        if line.startswith("(case "):
            here = printed.setdefault(line, [])
        elif here is not None:
            seen = {}
            here.append(VARIABLE.sub(lambda name: f"${seen.setdefault(name.group(), len(seen))}", line))
    return printed


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("cetta")
    parser.add_argument("--jobs", type=int, default=int(
        os.environ.get("CETTA_SUITE_FIXTURE_JOBS") or min(4, os.cpu_count() or 1)))
    parser.add_argument("--keep", help="a folder for the programs")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="cetta-values-", dir=os.environ.get("TMPDIR")) as folder:
        folder = Path(options.keep or folder)
        folder.mkdir(exist_ok=True)

        def run(job):
            carrier, name, around, later, threads = job
            path = folder / re.sub(r"\W+", "-", f"{carrier}-{name}-{later}-{threads}.metta")
            path.write_text(program(carrier, around, later))
            command = [options.cetta, "--lang", "petta", "--profile", "extended", "--num-threads", str(threads),
                       "--no-results", str(path)]
            done = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, timeout=120)
            return lines(done.stdout), path

        jobs = [(carrier, name, around, later, threads) for carrier in CARRIERS for threads in (1, 4)
                for later, ways in ((False, {"plain": PLAIN, **NOW}), (True, {"plain": SHOWN, **LATER}))
                for name, around in ways.items()]
        with ThreadPoolExecutor(options.jobs) as pool:
            answers = dict(zip(jobs, pool.map(run, jobs)))
    compared, wrong = 0, []
    for (carrier, name, around, later, threads), (got, path) in answers.items():
        plain, _ = answers[carrier, "plain", SHOWN if later else PLAIN, later, threads]
        assert "(case end)" in plain and any("BOOM" in case for case in plain.values()), (carrier, plain)
        for number, (place, code) in enumerate(cases(carrier, later)):
            case = f"(case {number})"
            compared += name != "plain"
            # Branches print side by side.
            if sorted(got.get(case, ["nothing"])) != sorted(plain[case]):
                wrong.append(f"FAIL: $v by {carrier}, {place}, {code}, in {name}, on {threads} thread(s), case "
                             f"{number} of {path.name}\nthe code alone: {plain[case]}\ngot: {got.get(case)}")
    for report in wrong[:12]:
        print(report, file=sys.stderr)
    if wrong:
        sys.exit(f"{len(wrong)} of {compared} differ")
    print(f"PASS: what a variable holds stays a value in the code of a transform, now and later ({compared} cases)")


if __name__ == "__main__":
    main()
