#!/usr/bin/env python3
"""A space answers alike whether its heads keep relations or rows.

From many facts on a space keeps those of a head in a relation (space.c,
SPACE_DENSE_THRESHOLD): bits, a table, or the holes of a common shape.  A row that does
not fit, with a variable, an expression or another number of columns, stays beside it.
Every question, removal and repeated addition still has to meet both.  With
CETTA_SPACE_DENSE=off a space keeps all as rows, and with eager it begins relations with
the first fact, so the three must be the same store to every reader.

The programs written out here put rows that no relation takes before, among and after
many that one does, or add to the space they read.  The others are made at random from a
seed: they add rows one by one, in batches and by the thousand, take them away by value and
by pattern, copy them from space to space, match, join, count and fold.  Answers and
contents must be the same bags: no order of rows is promised.
"""
import argparse
import collections
import os
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SETTINGS = ("off", None, "eager")

FILL = """(= (fill $s $n) (if (== $n 0) done (let $u (add-atom $s (p 0 $n)) (fill $s (- $n 1)))))
(= (deep $s $n) (if (== $n 0) done (let $u (add-atom $s (p $n (d $n))) (deep $s (- $n 1)))))
(= (rows $s $n) (if (== $n 0) done (let $u (add-atom $s (r (d $n) 2)) (rows $s (- $n 1)))))
"""
SEVEN = "!(println! (seven (collapse (match &s (p 7 $z) $z))))\n"
JOINED = "!(println! (joined (collapse (match &s (, (p 0 7) (p 7 $z)) $z))))\n"
COUNTED = "!(println! (counted (length (collapse (match &s (p $x $y) 1)))))\n"
ASK = SEVEN + JOINED + COUNTED

# (what it is about, languages, program, the answers).  A space remembers the last head that
# kept its rows, and asks it no more: the rows of r leave p to take a relation.
WRITTEN = (
    ("rows from before the relation", "petta",
     "!(bind! &s (new-space KIND))\n!(add-atom &s (p 7 1))\n!(add-atom &s (p 7 (d 7)))\n"
     "!(add-atom &s (p 7 2 3))\n!(add-atom &s (r 7 1))\n!(add-atom &s (r 7 (d 7)))\n"
     "!(fill &s 5000)\n" + ASK,
     ("(seven (1 (d 7)))", "(joined (1 (d 7)))", "(counted 5002)")),
    ("an open row from before the relation", "petta",
     "!(bind! &s (new-space KIND))\n!(add-atom &s (p 7 $any))\n!(add-atom &s (r 7 $any))\n"
     "!(fill &s 5000)\n" + ASK,
     ("(seven ($z))", "(joined ($z))", "(counted 5001)")),
    ("rows that come in one batch with the facts of the relation", "petta",
     "!(bind! &from (new-space))\n!(add-atom &from (p 7 (d 7)))\n!(fill &from 5000)\n"
     "!(bind! &s (new-space KIND))\n"
     "!(let $rows (collapse (match &from $row $row)) (let $u (add-atoms &s $rows) ()))\n" + ASK,
     ("(seven ((d 7)))", "(joined ((d 7)))", "(counted 5001)")),
    ("a set holds an open row once", "petta",
     "!(bind! &s (new-space set))\n!(deep &s 5000)\n!(add-atoms &s ((p $x (d $x))))\n"
     "!(add-atoms &s ((p $y (d $y))))\n!(add-atom &s (p $z (d $z)))\n" + COUNTED + SEVEN,
     ("(counted 5001)", "(seven ((d 7) (d 7)))")),
    ("an open row goes with an atom that it unifies with", "petta",
     "!(bind! &s (new-space KIND))\n!(deep &s 5000)\n!(add-atom &s (p $x (d $y)))\n"
     "!(remove-atom &s (p 9000 (d 1)))\n" + SEVEN + COUNTED,
     ("(seven ((d 7)))", "(counted 5000)")),
    ("the variables of an open row keep their names", "he",
     "!(bind! &s (new-space set))\n!(deep &s 5000)\n!(add-atom &s (p one (d ($x $y))))\n"
     "!(add-atoms &s ((p two (d ($x $y))) (p two (d ($y $x)))))\n"
     "!(println! (one (collapse (match &s (p one $q) $q))))\n"
     "!(println! (two (collapse (match &s (p two $q) $q))))\n",
     ("(one ((d ($x $y))))", "(two ((d ($x $y))))")),
    # Asked before the removal, or with a number in the pattern, the question gives the
    # relation back or takes another way, and shows nothing.
    ("an open row in the relation stays when the one beside it goes", "petta",
     "!(bind! &s (new-space set))\n!(deep &s 5000)\n!(add-atom &s (p seven (d $any)))\n"
     "!(add-atom &s (r $any one))\n!(remove-atom &s (r two one))\n"
     "!(println! (none (== () (collapse (once (match &s (p seven (d nine)) yes))))))\n" + COUNTED,
     ("(none false)", "(counted 5001)")),
    ("open rows that a question adds to a set with a relation of their form", "petta",
     "!(bind! &s (new-space set))\n!(bind! &from (new-space))\n!(deep &s 5000)\n"
     "!(add-atoms &from ((r 7 $a) (r 7 $b) (r 8 $b)))\n"
     "!(println! (asked (length (collapse (match &from (r $x $y) (add-atom &s (p $x (d $y))))))))\n"
     + COUNTED + "!(println! (joined (collapse (match &s (, (p 7 $z) (p 8 $z)) $z))))\n"
     "!(remove-atom &s (p 7 (d 70)))\n" + SEVEN,
     ("(asked 3)", "(counted 5002)", "(joined ((d 7) (d 8) (d $z)))", "(seven ((d 7)))")),
    ("a row that is replaced where it stands by one of the relation's head", "petta",
     "!(bind! &s (new-space))\n!(fill &s 5000)\n!(add-atom &s (r 7 1))\n"
     "!(println! (replaced (__cetta_lib_space_replace_first &s (r 7 1) (p 7 1))))\n" + ASK,
     ("(replaced true)", "(seven (1))", "(joined (1))", "(counted 5001)")),
    # A head that takes its relation takes its earlier rows out of the list, and those after
    # them move up.  No question may be reading the list then.
    ("facts added to the space that is being read", "petta he",
     "!(bind! &s (new-space KIND))\n!(add-atom &s (r 1 1))\n!(add-atom &s (p 0 (d 1002)))\n"
     "!(rows &s 4097)\n"
     "!(let $all (collapse (match &s (r $x $y) (add-atom &s (p $x (d $y)))))"
     " (println! (seen (size-atom $all))))\n"
     "!(let $all (collapse (match &s (p $x $y) 1)) (println! (added (size-atom $all))))\n",
     ("(seen 4098)", "(added 4099)")),
)


class Program:
    """Statements on one or two spaces, and what they hold at the end."""

    def __init__(self, seed, lang):
        rng = self.rng = random.Random(seed)
        self.he, self.names, self.loops, self.kept = lang == "he", 0, 0, {}
        self.heads = rng.sample("abcdefg", rng.randint(2, 4))
        self.turned = rng.random() < 0.5  # which column the many rows have in common
        self.spaces = ["&s", "&t"][:rng.randint(1, 2)]
        self.define, self.lines = [], ["!(bind! %s (new-space%s))" % (
            space, " set" if rng.random() < 0.3 else "") for space in self.spaces]
        many = rng.randint(1, 3)
        for _ in range(rng.randint(10, 40)):
            many -= self.change(rng.choice(self.spaces), many)
        for _ in range(many):
            self.fill(rng.choice(self.spaces), rng.choice((4095, 4096, 5000)))
        for _ in range(rng.randint(4, 9)):
            self.question(rng.choice(self.spaces))
        self.lines += ["!(println! (end (collapse (match %s $all $all))))" % space
                       for space in self.spaces]

    def text(self):
        return "\n".join(self.define + self.lines) + "\n"

    def name(self):
        self.names += 1
        return self.names

    def var(self):
        return "$v%d" % self.name()

    def value(self):
        return self.rng.choice([str(n) for n in range(5)] + ["1000", "1001", "x", '"t"', "1.5"])

    def leg(self, first, second, head=None):
        columns = (second, first) if self.turned else (first, second)
        return "(%s %s %s)" % ((head or self.rng.choice(self.heads),) + columns)

    def row(self, ground=False):
        """A fact: mostly flat, or with an expression, a variable or another length."""
        rng, a, b, x = self.rng, self.value(), self.value(), self.var()
        shapes = [(12, (a, b)), (3, (a, "(d %s)" % b)), (1, ("(d %s)" % a, "(d %s %s)" % (b, a))),
                  (1, (a,)), (1, (a, b, a))]
        if not ground:
            shapes += [(1, (a, x)), (1, (x, a)), (1, (x, x)), (1, (x, "(d %s)" % x)),
                       (1, (a, "(d %s)" % x))]
        columns = rng.choices([s for _, s in shapes], [w for w, _ in shapes])[0]
        if len(columns) == 2:
            return self.leg(*columns)
        return "(%s %s)" % (rng.choice(self.heads), " ".join(columns))

    def fill(self, space, count, does="add-atom"):
        """COUNT rows of one head, one by one."""
        self.loops += 1
        many = self.leg(str(self.rng.randint(0, 3)), self.rng.choice(("$n", "$n", "$n", "(d $n)")))
        self.define.append("(= (loop%d $s $n $m) (if (== $n $m) done (let $u (%s $s %s) "
                           "(loop%d $s (+ $n 1) $m))))" % (self.loops, does, many, self.loops))
        self.lines.append("!(loop%d %s 1000 %d)" % (self.loops, space, 1000 + count))

    def change(self, space, many):
        """One statement; whether it was one of the MANY fills that are still to come."""
        rng, say, kind = self.rng, self.lines.append, self.rng.random()
        kept = self.kept.setdefault(space, [])
        if kind < 0.40:
            row = self.row()
            kept += [row] * ("$" not in row)
            say("!(add-atom %s %s)" % (space, row))
        elif kind < 0.52:
            rows = [self.row() for _ in range(rng.randint(1, 20))]
            kept += [row for row in rows if "$" not in row]
            say("!(add-atoms %s (%s))" % (space, " ".join(rows)))
        elif kind < 0.60 and many:
            self.fill(space, rng.choice((700, 4095, 4096, 4097, 5000)))
            return 1
        elif kind < 0.63 and self.loops:
            self.fill(space, rng.choice((40, 2000)), "remove-atom")
        elif kind < 0.72:
            row = rng.choice(kept) if kept and rng.random() < 0.7 else self.row(ground=True)
            say("!(remove-atom %s %s)" % (space, row))
        elif kind < 0.76:
            row = self.leg(self.value(), self.var())
            say("!(println! (gone%d %s))" % (self.name(), self.count(
                "(match %s %s (remove-atom %s %s))" % (space, row, space, row))))
        elif kind < 0.79:
            x, y = self.var(), self.var()
            say("!(println! (copied%d %s))" % (self.name(), self.count(
                "(match %s %s (add-atom %s %s))" % (
                    space, self.leg(rng.choice((self.value(), y)), x), rng.choice(self.spaces),
                    self.leg(x, "(d %s)" % x)))))
        else:
            self.question(space)
        return 0

    def count(self, answers):
        """HE hands size-atom its argument as it stands."""
        name = self.var()
        return ("(let %s (collapse %s) (size-atom %s))" % (name, answers, name) if self.he
                else "(length (collapse %s))" % answers)

    def question(self, space):
        rng, a, b = self.rng, self.value(), self.value()
        x, y, z = self.var(), self.var(), self.var()
        pattern, answer = rng.choice((
            (self.leg(x, y), (x, y)), (self.leg(a, y), (y,)), (self.leg(x, a), (x,)),
            (self.leg(a, b), ("yes",)), (self.leg(a, "(d %s)" % y), (y,)), (self.leg(x, x), (x,)),
            ("(%s %s %s %s)" % (rng.choice(self.heads), x, y, z), (x, y, z)),
            ("(, %s %s)" % (self.leg(x, y), self.leg(y, z)), (x, y, z)),
            ("(, %s %s)" % (self.leg(a, y), self.leg(y, z)), (y, z)),
            ("(, %s %s)" % (self.leg(x, y), self.leg(y, b)), (x, y)),
            ("(, %s %s)" % (self.leg(a, y), self.leg(b, y)), (y,)),
            ("(, %s %s)" % (self.leg(x, a), self.leg(x, y)), (x, y)),
            ("(, %s %s %s)" % (self.leg(a, y), self.leg(y, z), self.leg(z, x)), (x, y, z))))
        match, kind = "match %s %s" % (space, pattern), rng.random()
        if kind < 0.6:
            asked = "(collapse (%s (o %s)))" % (match, " ".join(answer))
        elif kind < 0.8 or self.he:
            asked = self.count("(%s 1)" % match)
        else:
            asked = "(foldall (|-> ($i $sum) (+ $sum $i)) (%s 1) 0)" % match
        self.lines.append("!(println! (asked%d %s))" % (self.name(), asked))


def bag(line):
    """A printed (NAME ROWS) as the bag of its rows, variables named by their first place."""
    stack = [[]]
    for token in re.findall(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+', line):
        if token == "(":
            stack.append([])
        elif token == ")" and len(stack) > 1:
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(token)

    def write(term, names):
        if isinstance(term, list):
            return "(%s)" % " ".join(write(part, names) for part in term)
        return names.setdefault(term, "$%d" % len(names)) if term.startswith("$") else term
    said = stack[0][0] if stack[0] else []
    rows = said[1] if len(said) == 2 and isinstance(said[1], list) else [said]
    return collections.Counter([str(said[:1])] + [write(row, {}) for row in rows])


def run(binary, path, lang, setting):
    """The exit code, the answers, and what the engine says of the relations it makes."""
    env = {name: value for name, value in os.environ.items() if name != "CETTA_SPACE_DENSE"}
    env["CETTA_SPACE_DENSE_TRACE"] = "1"
    if setting:
        env["CETTA_SPACE_DENSE"] = setting
    done = subprocess.run([binary, "--lang", lang, "--profile", "extended", "--num-threads", "1",
                           "--no-results", path], cwd=ROOT, env=env, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    lines = done.stdout.decode("utf8", "replace").splitlines()
    relations = [line for line in lines if line.startswith("space relations: ")]
    return done.returncode, [line for line in lines if line not in relations], relations


def differs(binary, path, lang, wanted=None):
    """What a setting answers other than WANTED, or than the space that keeps all as rows."""
    written = wanted is not None
    for setting in SETTINGS:
        code, said, relations = run(binary, path, lang, setting)
        if code or not said:
            return "%s: exit %d, %s" % (setting or "as usual", code, " ".join(said[-2:])[:300])
        if written and any(" p takes " in line for line in relations) != (setting != "off"):
            return "%s: this program is about a relation of p: %s" % (
                setting or "as usual", relations)
        if wanted is None:
            wanted = said
        for expected, got in zip(wanted, said):
            lost, more = bag(expected) - bag(got), bag(got) - bag(expected)
            if lost or more:
                return "%s: %s lacks %s and has %s more" % (
                    setting or "as usual", got[:12], list(lost.elements())[:3],
                    list(more.elements())[:3])
        if len(said) != len(wanted):
            return "%s: %d answers, not %d" % (setting or "as usual", len(said), len(wanted))
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("binary")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--programs", type=int, default=60)
    parser.add_argument("--jobs", type=int, default=4)
    options = parser.parse_args()
    binary = os.path.abspath(options.binary)
    with tempfile.TemporaryDirectory() as directory:
        def check(job):
            about, lang, program, wanted = job
            path = os.path.join(directory, re.sub(r"\W+", "_", about) + ".metta")
            with open(path, "w") as out:
                out.write(program)
            found = differs(binary, path, lang, wanted)
            return found and "FAIL: %s (%s): %s" % (about, lang, found)
        jobs = [("%s, %s" % (about, kind or "bag"), lang,
                 FILL + program.replace(" KIND", " " + kind if kind else ""), wanted)
                for about, langs, program, wanted in WRITTEN for lang in langs.split()
                for kind in (("", "set") if "KIND" in program
                             else ("set" if "(new-space set)" in program else "",))]
        for seed in range(options.seed, options.seed + options.programs):
            lang = "he" if seed % 4 == 0 else "petta"
            jobs.append(("program %d" % seed, lang, Program(seed, lang).text(), None))
        with ThreadPoolExecutor(options.jobs) as pool:
            failures = [found for found in pool.map(check, jobs) if found]
    if failures:
        print("\n".join(failures[:12]))
        print("%d of %d programs answer otherwise with relations" % (len(failures), len(jobs)))
        return 1
    print("PASS: spaces answer alike with relations from many facts on, from the first and "
          "never, in %d programs" % len(jobs))
    return 0


if __name__ == "__main__":
    sys.exit(main())
