#!/usr/bin/env python3
"""A transaction that lays its changes over a space answers as one that copies it.

A transaction that has the program to itself lays its changes of a space of data over
that space: a layer keeps which rows are gone and which have come (space.c,
space_can_lie_beneath).  CETTA_TRANSACTION_COPY_REFERENCE=1 copies the whole space, as
every transaction did before, and the two must be the same store to every reader.

Each program here is made at random from a seed.  Its transactions add rows, take them
away by value and by pattern, read, join, count and fire transforms on two spaces, call
and change definitions, stand inside each other, fail and raise; after each one the
spaces are read from outside.  Every program runs both ways, in both profiles, with
relations kept from the first fact on, and with layers that go over to a copy in the
middle of their transaction, as one does that has passed over too many rows that are
gone (CETTA_LAYER_DETOURS=N: after N).  Answers and contents must be the same bags: no
order of rows is promised, and no program here asks which of several rows comes first.

What a transaction costs must not grow with the space that it changes, and one that
takes everything out of a space must not cost much more than on a copy.
"""
import argparse
import os
import random
import re
import resource
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
REFERENCE = "CETTA_TRANSACTION_COPY_REFERENCE"

HEAD = [
    "!(import! &self (library lib_transform))",
    "(= (fill $s $n) (if (== $n 0) done"
    " (let $_ (add-atom $s (row $n (% $n 7))) (fill $s (- $n 1)))))",
]

# (weight, shape): N a small number, V a variable of the stored row
ROWS = (
    (30, "(p N N)"), (20, "(q N)"), (10, "(r (s N) N)"), (8, "(p N (t N N))"),
    (6, "(v $x N)"), (4, "(v $x $x)"), (6, "symN"), (4, '(k "sN" N)'),
    (4, "(w N N N N)"), (3, "(p N.0 N)"), (3, "((p N) N)"), (2, "(row M N)"),
    (2, "(= (h N) N)"), (2, "(: symN (T N))"),
)


class Program:
    """Blocks of a program that don't touch each other's spaces."""

    def __init__(self, rng):
        self.rng, self.names = rng, 0

    def name(self):
        self.names += 1
        return self.names

    def row(self):
        shape = self.rng.choices([s for _, s in ROWS], [w for w, _ in ROWS])[0]
        shape = re.sub("M", lambda _: str(self.rng.randrange(210)), shape)
        return re.sub("N", lambda _: str(self.rng.randrange(5)), shape)

    def pattern(self):
        """A row with variables at some of its places, and these variables."""
        words = re.findall(r'"[^"]*"|[()]|[^\s()]+', self.row().replace("$x", "1"))
        out, used, head = [], [], False
        for word in words:
            if word not in "()" and not head and len(words) > 1 and self.rng.random() < .5:
                word = "$" + self.rng.choice("xyz")
                if word not in used:
                    used.append(word)
            out.append(word)
            head = word == "("
        return " ".join(out).replace("( ", "(").replace(" )", ")"), used

    def query(self, spaces):
        rng, k = self.rng, self.rng.random()
        space, (pattern, seen) = rng.choice(spaces), self.pattern()
        found = "(m %s)" % " ".join(seen)
        if k < .10:
            return "(collapse (match %s $r $r))" % space
        if k < .15:
            return "(collapse (get-atoms %s))" % space
        if k < .20:
            return "(length (collapse (match %s $r $r)))" % space
        if k < .46:
            return "(collapse (match %s %s %s))" % (space, pattern, found)
        if k < .54:
            return "(length (collapse (match %s %s %s)))" % (space, pattern, found)
        if k < .62:
            return "(length (collapse (once (match %s %s %s))))" % (space, pattern, found)
        other, more = self.pattern()
        found = "(j %s)" % " ".join(seen + [v for v in more if v not in seen])
        if k < .78:
            return "(collapse (match %s (, %s %s) %s))" % (space, pattern, other, found)
        return "(collapse (match %s %s (match %s %s %s)))" % (
            space, pattern, rng.choice(spaces), other, found)

    def change(self, spaces):
        rng, k = self.rng, self.rng.random()
        space, (pattern, seen) = rng.choice(spaces), self.pattern()
        if k < .45:
            return "(add-atom %s %s)" % (space, self.row())
        if k < .62:
            return "(remove-atom %s %s)" % (space, self.row())
        if k < .78:
            return "(remove-atom %s %s)" % (space, pattern)
        if k < .86:
            return "(collapse (match %s %s (add-atom %s (n %s))))" % (
                space, pattern, rng.choice(spaces), " ".join(seen))
        if k < .93:
            return "(collapse (match %s %s (remove-atom %s %s)))" % (
                space, pattern, space, rng.choice([pattern, self.pattern()[0]]))
        return "(add-atom-nodup %s %s)" % (space, self.row().replace("$x", "1"))

    def firing(self, spaces):
        """A transform whose answers don't hang on which row comes first."""
        rng, k = self.rng, self.rng.random()
        (taken, seen), (read, more) = self.pattern(), self.pattern()
        source = "(take %s)" % taken
        if k < .20:
            source = "(read %s)" % taken
        elif k < .60:
            # A stored (v $x 1) would leave a variable of the take open.
            parts = ["(take %s)" % taken.replace("(v ", "(p "), "(read %s)" % read]
            rng.shuffle(parts)
            source = "(, %s)" % " ".join(parts)
        elif k < .70:
            source = "(, (read %s) (read %s))" % (taken, read)
            seen = seen + [v for v in more if v not in seen]
        elif k < .80:
            source, seen = "(all (take %s))" % taken, []
        target = rng.choice(["", " " + rng.choice(spaces)])
        return "(collapse (transform %s %s (f %s)%s))" % (
            rng.choice(spaces), source, " ".join(seen), target)

    def body(self, spaces, depth, steps):
        """Steps one after another; the last word shows what they have found."""
        rng, bound, shown = self.rng, [], []
        for _ in range(steps):
            name, k = "$b%d" % self.name(), rng.random()
            if k < .50:
                bound.append("(%s %s)" % (name, self.change(spaces)))
                continue
            if k < .92 or depth == 2:
                step = self.query(spaces) if k < .84 else self.firing(spaces)
            else:
                step = "(collapse (transaction %s))" % self.body(
                    spaces, depth + 1, rng.randrange(1, 5))
            bound.append("(%s %s)" % (name, step))
            shown.append(name)
        k = rng.random()
        end = "(empty)" if k < .12 else "(/ 1 0)" if k < .15 else "(out %s)" % " ".join(shown)
        return "(let* (%s) %s)" % (" ".join(bound), end)

    def data(self, i):
        rng, spaces, lines = self.rng, ["&a%d" % i, "&b%d" % i], []
        for space in spaces:
            lines.append("!(bind! %s (new-space))" % space)
            if rng.random() < .15:
                lines.append("!(fill %s 200)" % space)
            for _ in range(rng.choice((0, 3, 8, 12, 40))):
                lines.append("!(add-atom %s %s)" % (space, self.row()))
        for t in range(rng.randrange(1, 4)):
            lines.append("!(println! (b%d t%d (collapse (catch (transaction %s)))))" % (
                i, t, self.body(spaces, 0, rng.randrange(1, 9))))
            lines += ["!(println! (b%d %s%d (collapse (match %s $r $r))))" % (i, s[1], t, s)
                      for s in spaces]
        return lines

    def definitions(self, i):
        """Equations and notes of &self, changed in transactions and called there."""
        rng, names, lines = self.rng, ("ff%d" % i, "gg%d" % i), []

        def equation():
            shape = rng.choice(("(= (F 0) aa)", "(= (F $n) (bb $n))", "(= (F 1) (F 0))",
                                "(= (F $n) (+ $n 1))", "(= (F 2) cc)"))
            return re.sub("F", lambda _: rng.choice(names), shape)

        def call():
            return "(%s %d)" % (rng.choice(names), rng.randrange(3))

        def body(depth, steps):
            bound, shown = [], []
            for _ in range(steps):
                name, k = "$b%d" % self.name(), rng.random()
                if k < .52:
                    act = "add-atom" if k < .32 else "remove-atom"
                    bound.append("(%s (%s &self %s))" % (name, act, equation()))
                    continue
                if k < .60:
                    bound.append("(%s (add-atom &self (note%d %d)))" % (name, i, rng.randrange(5)))
                    continue
                if k < .92 or depth == 2:
                    step = call() if k > .72 else "(match &self %s $x)" % rng.choice(
                        ("(note%d $x)" % i, "(= (%s 0) $x)" % names[0]))
                else:
                    step = "(transaction %s)" % body(depth + 1, rng.randrange(1, 5))
                bound.append("(%s (collapse %s))" % (name, step))
                shown.append(name)
            end = "(empty)" if rng.random() < .15 else "(out %s)" % " ".join(shown)
            return "(let* (%s) %s)" % (" ".join(bound), end)

        lines += ["!(add-atom &self (= (%s 9) nine))" % name for name in names]
        lines += ["!(add-atom &self %s)" % equation() for _ in range(rng.randrange(1, 5))]
        for t in range(rng.randrange(1, 4)):
            lines.append("!(println! (b%d t%d (collapse (transaction %s))))" % (
                i, t, body(0, rng.randrange(1, 8))))
            lines.append("!(println! (b%d c%d (collapse %s) (collapse %s)))" % (
                i, t, call(), call()))
        lines.append("!(println! (b%d n (collapse (match &self (note%d $x) $x))))" % (i, i))
        return lines

    def block(self, i):
        return self.definitions(i) if self.rng.random() < .25 else self.data(i)


def run(binary, path, settings, copies, seconds=300):
    env = {k: v for k, v in os.environ.items() if k != REFERENCE}
    env.update(settings.get("env", {}))
    if copies:
        env[REFERENCE] = "1"
    command = [binary, "--lang", "petta", "--num-threads", "1", "--no-results"]
    done = subprocess.run(command + settings.get("args", []) + [path], cwd=ROOT, env=env,
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=seconds)
    return done.returncode, done.stdout.decode("utf-8", "replace")


def bags(output):
    """What each line of a block says, as a bag of its words: variables have no names, and
    the rows of a space no order."""
    lines, rest = {}, []
    for line in output.splitlines():
        label = re.match(r"\((b\d+ \w+)", line)
        if label:
            lines[label.group(1)] = sorted(re.findall(
                r'"[^"]*"|[()]|[^\s()]+', re.sub(r"\$[^\s()]+", "$", line)))
        elif line.strip():
            rest.append(line)
    return lines, rest


SETTINGS = (
    ("as it is", {}),
    ("extended", {"args": ["--profile", "extended"]}),
    ("relations from the first fact", {"env": {"CETTA_SPACE_DENSE": "eager"}}),
    ("no search machine", {"env": {"CETTA_PETTA_SEARCH_MACHINE": "0"}}),
    ("copied at once", {"env": {"CETTA_LAYER_DETOURS": "0"}}),
    ("copied midway", {"args": ["--profile", "extended"]}),
)


def check_answers(binary, directory, seeds, blocks, jobs):
    def one(job):
        seed, (name, settings) = job
        if name == "copied midway":
            settings = dict(settings, env={"CETTA_LAYER_DETOURS": str(1 + seed % 9)})
        program = Program(random.Random(seed))
        parts = [program.block(i) for i in range(blocks)]
        path = os.path.join(directory, "%d-%s.metta" % (seed, name.replace(" ", "-")))
        with open(path, "w") as out:
            out.write("\n".join(HEAD + [line for part in parts for line in part]) + "\n")
        (code, laid), (code_copied, copied) = (
            run(binary, path, settings, copies) for copies in (False, True))
        (lines, rest), (expected, expected_rest) = bags(laid), bags(copied)
        wrong = sorted(k for k in set(lines) | set(expected) if lines.get(k) != expected.get(k))
        printed = sum("println!" in line for part in parts for line in part)
        if not wrong and code == code_copied and rest == expected_rest and len(expected) == printed:
            return len(expected), None
        report = ["FAIL: seed %d, %s: exit %d, with copies %d; %d of %d lines said, %d differ" % (
            seed, name, code, code_copied, len(expected), printed, len(wrong))]
        if wrong:
            block = int(re.match(r"b(\d+)", wrong[0]).group(1))
            report += parts[block]
            report += [line[:400] for text in (copied, laid) for line in text.splitlines()
                       if line.startswith("(%s " % wrong[0])]
        report += [line[:200] for line in rest if line not in expected_rest][:3]
        return len(expected), "\n  ".join(report)

    said = 0
    with ThreadPoolExecutor(jobs) as pool:
        for lines, fault in pool.map(one, [(s, k) for s in seeds for k in SETTINGS]):
            if fault:
                print(fault)
                return None
            said += lines
    return said


# What a firing takes is found before what it puts in its place has a space to go to.
MOVED = """!(import! &self (library lib_transform))
!(bind! &s (new-space))
(= (fill $n) (if (== $n 0) done (let $_ (add-atom &s (row $n)) (fill (- $n 1)))))
!(add-atom &s (v $x $x))
!(add-atom &s (v $x $x))
!(fill 24)
!(add-atom &s (v $x 4))
!(transaction (collapse (transform &s (take (v $y $y)) (moved $y) &s)))
!(println! (now (length (collapse (match &s $x $x))) (length (collapse (match &s (moved $x) $x)))))
"""


# A constrained removal crosses from base positions to positions added by
# the transaction. The next removal must find the remaining new occurrence.
ADDED = """!(bind! &s (new-space))
(= (fill $n) (if (== $n 0) done (let $_ (add-atom &s (row $n)) (fill (- $n 1)))))
!(fill 45)
!(add-atom &s (target 99 first))
!(println! (transaction
   (let* (($_1 (add-atom &s (target 99 second)))
          ($_2 (add-atom &s (target 99 third)))
          ($_3 (remove-atom &s (target 99 $x) 2))
          ($left (collapse (match &s (target 99 $y) $y)))
          ($gone (remove-atom &s (target 99 $z))))
      (seen $left $gone))))
!(println! (after (collapse (match &s (target 99 $w) $w))))
"""


def check_added(binary, directory):
    path = os.path.join(directory, "added.metta")
    with open(path, "w") as out:
        out.write(ADDED)
    for copies in (False, True):
        code, output = run(binary, path, {}, copies)
        if code or output.splitlines() != ["(seen (third) true)", "(after ())"]:
            print(f"FAIL: removal across layers, copies={copies}: exit {code}, {output[:300]}")
            return False
    return True


def check_renewals(binary):
    """Ordinary reads remember each job, even when a commit preserves the count."""
    base = os.path.join(ROOT, "tests", "waiting", "petta", "renewals")
    with open(base + ".expected") as source:
        expected = source.read()
    for copies, env in [(True, {}), (False, {})] + [
            (False, {"CETTA_LAYER_DETOURS": str(limit)}) for limit in range(8)]:
        code, output = run(binary, base + ".metta", {"env": env}, copies)
        if code or output != expected:
            print("FAIL: renewals with copies=%s, %s: exit %d\n%s" % (copies, env, code, output))
            return False
    return True


def check_midway(binary, directory):
    """A layer may go over to a copy at any moment, also between those two."""
    path = os.path.join(directory, "moved.metta")
    with open(path, "w") as out:
        out.write(MOVED)
    for detours in range(24):
        code, output = run(binary, path, {"env": {"CETTA_LAYER_DETOURS": str(detours)}}, False)
        if code or output.strip() != "(now 27 3)":
            print("FAIL: a copy after %d detours: exit %d, %s" % (
                detours, code, output.strip()[:300]))
            return False
    return True


# A version of a space that was noted before a transaction, or within it, is that of no
# other content, whatever it lays over the space.
VERSIONS = """!(let* (($s (new-space)) ($_1 (add-atom $s (a 1)))
        ($before (_minimal-space-revision $s))
        ($within (transaction (let* (($_2 (add-atom $s (a 2)))
                                     ($version (_minimal-space-revision $s))
                                     ($_3 (add-atom $s (a 3)))) $version)))
        ($after (_minimal-space-revision $s)))
   (println! (the-same (== $before $within) (== $within $after) (== $before $after))))
"""

# A library that goes through the rows by itself finds them, also those of a space that
# stands within what it is given.
WITHIN = """!(import! &self (library postings))
!(let* (($s (new-space)) ($_1 (add-atom $s (Block ("a") 1 2))) ($_2 (add-atom $s (Other x))))
   (transaction
     (let* (($_3 (remove-atom $s (Other x))) ($_4 (add-atom $s (Block ("b") 2 3)))
            ($blocks (postings:prepare-space-blocks-attempt $s
                       (Postings:BlockLayout Block 4 1 2 3 ("base") (Overlay)))))
       (println! (case $blocks (((NativeHandle $kind $id) (found (postings:inspect-table $blocks)))
                                ($other (found $other))))))))
"""


def check_spaces(binary, directory):
    """What the random programs do not ask: versions, and spaces that libraries read."""
    path = os.path.join(directory, "spaces.metta")
    right = True
    for program, answer in (
            (VERSIONS, "(the-same false false false)"),
            (WITHIN, '(found (("base" ((1 (2)) (2 (3)))) ("a" ((1 (2)))) ("b" ((2 (3))))))')):
        with open(path, "w") as out:
            out.write(program)
        for copies in (False, True):
            code, output = run(binary, path, {}, copies)
            if code or output.strip() != answer:
                print("FAIL: %s: exit %d, %s in place of %s" % (
                    "copied" if copies else "laid over", code, output.strip()[:300], answer))
                right = False
    return right


COST = """!(bind! &s (new-space))
(= (fill $n) (if (== $n 0) done (let $_ (add-atom &s (row $n 7)) (fill (- $n 1)))))
(= (turn $k) (transaction (let $_ (remove-atom &s (row $k 7)) (add-atom &s (row $k 8)))))
(= (turns $k) (if (== $k 0) done (let $_ (turn $k) (turns (- $k 1)))))
!(fill 60000)
!(turns %d)
!(println! (changed (length (collapse (match &s (row $x 8) $x)))))
"""


# Which of the rows is taken next is asked each time, so that all that are gone lie before it.
EMPTIED = """!(bind! &s (new-space))
(= (fill $n) (if (== $n 0) done (let $_ (add-atom &s (row $n 7)) (fill (- $n 1)))))
(= (drain $n) (if (== $n 0) done
  (let $x (once (match &s (row $x 7) $x)) (let $_ (remove-atom &s (row $x 7)) (drain (- $n 1))))))
!(fill 12000)
!(transaction (drain 12000))
!(println! (left (length (collapse (match &s $x $x)))))
"""

# A queue of the transaction's own rows, whose terms get deeper: each is found by what it
# is, not by comparing it with all that begin alike.
DEEPENED = """!(bind! &s (new-space))
!(add-atom &s (other 1))
(= (fill $n) (if (== $n 0) done (let $m (- $n 1) (let $_ (add-atom &s (row $m)) (fill $m)))))
(= (work $n) (if (== $n 0) done
  (let* (($m (- $n 1)) ($x (once (match &s (row $x) $x))) ($_1 (remove-atom &s (row $x)))
         ($_2 (add-atom &s (row (new $x)))))
    (work $m))))
!(transaction (progn (fill 200) (work 16000)))
!(println! (left (length (collapse (match &s $x $x)))))
"""

# There are faster ways to join and to count, but none of them for a layer.
JOINED = """!(bind! &s (new-space))
(= (fill $n) (if (== $n 0) done
  (let* (($m (% $n 100)) ($_1 (add-atom &s (p $n $m))) ($_2 (add-atom &s (q $m $n))))
    (fill (- $n 1)))))
(= (ask $n $sum) (if (== $n 0) $sum
  (let $c (size-atom (collapse (match &s (, (p $x 7) (q 7 $y)) $x))) (ask (- $n 1) (+ $sum $c)))))
!(fill 5000)
!(println! (joined (transaction (let $_ (add-atom &s (other 1)) (ask 2000 0)))))
"""


def seconds(binary, path, program, copies, answer):
    """The processor time of PROGRAM, which must say ANSWER; None where it does not."""
    with open(path, "w") as out:
        out.write(program)
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    code, output = run(binary, path, {}, copies)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if code or output.strip() != answer:
        print("FAIL: exit %d, %s in place of %s" % (code, output.strip()[:300], answer))
        return None
    return after.ru_utime - before.ru_utime


def check_cost(binary, directory):
    """The processor time that 400 transactions add to a program with 60,000 rows."""
    path = os.path.join(directory, "cost.metta")
    for does, program, answer in (("takes 12,000 rows away", EMPTIED, "(left 0)"),
                                  ("works through 16,000 rows", DEEPENED, "(left 201)"),
                                  ("joins 5,000 rows 2,000 times", JOINED,
                                   "(joined 5000000)")):
        laid, copied = (seconds(binary, path, program, copies, answer)
                        for copies in (False, True))
        if laid is None or copied is None:
            return None
        if laid > 2 * copied + 1:
            print("FAIL: a transaction that %s takes %.2f s of processor time, and on a "
                  "copy of the space %.2f s" % (does, laid, copied))
            return None
    spent = [seconds(binary, path, COST % turns, False, "(changed %d)" % turns)
             for turns in (0, 400)]
    if None in spent:
        return None
    if spent[1] > 4 * spent[0] + 1:
        print("FAIL: 60,000 rows take %.2f s of processor time, and with 400 transactions "
              "on them %.2f s: a transaction costs as much as its space is long" % tuple(spent))
        return None
    return spent


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("binary")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--programs", type=int, default=6)
    parser.add_argument("--blocks", type=int, default=40)
    parser.add_argument("--jobs", type=int, default=4)
    options = parser.parse_args()
    binary = os.path.abspath(options.binary)
    with tempfile.TemporaryDirectory() as directory:
        if not check_added(binary, directory):
            return 1
        spent, midway = check_cost(binary, directory), check_midway(binary, directory)
        midway = check_spaces(binary, directory) and midway
        midway = check_renewals(binary) and midway
        seeds = range(options.seed, options.seed + options.programs)
        said = check_answers(binary, directory, seeds, options.blocks, options.jobs)
    if spent is None or said is None or not midway:
        return 1
    print("PASS: transactions laid over a space answer as transactions that copy it: %d lines "
          "of %d random programs, %d ways each; 400 on 60,000 rows add %.2f s to %.2f s" % (
              said, options.programs, len(SETTINGS), max(0, spent[1] - spent[0]), spent[0]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
