#!/usr/bin/env python3
"""A file that fails takes back what it has written itself, and nothing else.

Two files, F and G, are being loaded into one space, and beside them another branch, T,
writes there.  Every history of a few writes has an atom of its own, so that one program
plays them all, a write of each at a time.  Then the files end, one after the other, whole
or by a fault.  What the space holds then must be what these models say:

- a set, a map: as if a file that has failed had done nothing; so also where each writes
  the atom of a set with a variable of its own;
- a bag: each file that fails takes back so many copies as it has brought itself, or brings
  back those that it has taken (PeTTa's remove-atom takes every copy there is).  Who adds an
  atom only if it is new there has brought nothing where it is not.

A removal that has found nothing is no change, and has no part in this.  And it is all the same
if what one writes, until another writes, is done in a transaction: that a file has brought what
the transaction wanted, or that this has put back what it had taken, must not be lost."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import itertools
import os
from pathlib import Path
import random
import re
import resource
import subprocess
import tempfile

SPACES = {"bag": "(new-space)", "bag of new ones": "(new-space)", "set": "(new-space set)", "open set": "(new-space set)", "map": "(new-space map replace)"}
SIGNS = """!(import! &self (library fs))
!(import! &self (library io))
(= (until $sign $left)
   (if (== $left 0) (never)
       (if (fs:exists $sign) seen (progn (io:sleep 3) (until $sign (- $left 1))))))
(= (gives $sign) (fs:append-text $sign "x"))
(= (does $space ($what $atom))
   (case $what ((put (add-atom $space $atom)) (put-new (add-atom-nodup $space $atom))
                (put-all (add-atoms $space ($atom))) (cut (remove-atom $space $atom)))))
(= (step $space $acts) (transaction (let $_ (collapse (let $what (superpose $acts) (does $space $what))) done)))
"""
# A map holds one atom that begins with `=`, so what is loaded into one has one function.
SIGNS_IN_A_MAP = """(= (go $what $x $y) (case $what (
   (until (if (== $y 0) (never)
              (if (__cetta_lib_fs_exists $x) seen
                  (let $_ (__cetta_lib_io_wait_ready 3) (go until $x (- $y 1))))))
   (does (let ($how $atom) $y (if (== $how put) (add-atom $x $atom) (remove-atom $x $atom))))
   (step (transaction (let $_ (collapse (let $one (superpose $y) (go does $x $one))) done)))
   (gives (__cetta_lib_fs_append_text $x "x")))))
"""


def histories(kind, length, sample, seed):
    values = (1, 2, 3) if sample else (1, 2)
    writes = [(who, sign, value) for who in "FGT" for sign in "+-" for value in (values if kind == "map" else (1,))]
    starts = [(), (1,), (2,)] if kind == "map" else [(), (1,)]
    if not sample:
        return list(itertools.product(starts, itertools.product(writes, repeat=length)))
    chance = random.Random(seed)
    return [(chance.choice(starts), tuple(chance.choice(writes) for _ in range(length))) for _ in range(sample)]


def left(kind, start, writes, ends):
    """The values that are left, where ENDS says who ends first, and whether each has failed."""
    if kind.startswith("bag"):
        copies, own = len(start), {"F": 0, "G": 0}
        for who, sign, _ in writes:
            more = -copies if sign == "-" else int(kind == "bag" or not copies)
            copies += more
            if who in own:
                own[who] += more
        for who, fails in ends:
            other = "G" if who == "F" else "F"
            if fails and own[who] > 0:
                there = min(own[who], copies)
                copies -= there
                # What the other has taken of them does not come back if that fails, too.
                own[other] += max(0, min(own[who] - there, -own[other]))
            elif fails:
                copies -= own[who]
            own[who] = 0
        return (1,) * copies

    def last(played):
        now = None
        for _, sign, value in played:
            now = value if sign == "+" else None if now == value else now
        return now
    played = [("T", "+", value) for value in start]
    for write in writes:
        if write[1] == "+" or last(played) == write[2]:
            played.append(write)
    failed = {who for who, fails in ends if fails}
    now = last(write for write in played if write[0] not in failed)
    return () if now is None else (now,)


def program(folder, kind, as_text, steps, cases, length, ends):
    """The files and the program.  F, G and T take their turns by signs outside: 0F says that F
    has done its part of the first write, and so on."""
    def sign(name):
        return f'"{folder}/{name}"'

    def atom(number, value, who="S"):
        return f"(h{number} {value})" if kind == "map" else f"(h {number} {f'${who}' if kind == 'open set' else value})"

    def part(who, step, space):
        """What WHO does as the write STEP of all histories, as lines."""
        after = {"F": f"{step - 1}T", "G": f"{step}F", "T": f"{step}G"}[who]
        put = "put-new" if kind == "bag of new ones" else \
            {"set": "put-new", "open set": "put-all"}.get(kind, "put") if as_text and who == "T" else "put"
        rows, acts = [], []
        for number, (_, writes) in enumerate(cases):
            at = step
            if writes[at][0] != who or steps and at and writes[at - 1][0] == who:
                continue
            while steps and at + 1 < length and writes[at + 1][0] == who:
                at += 1
            run = [(sign_, atom(number, value, who)) for _, sign_, value in writes[step:at + 1]]
            if as_text and who != "T" and run[0][0] == "+":
                rows.append(run[0][1])
            else:
                run = " ".join(f"({put if sign_ == '+' else 'cut'} {row})" for sign_, row in run)
                acts.append(f"({run})" if steps else run)
        lines = [f"!(until {sign(after)} 9000)", *rows]
        if acts:
            lines.append(f"!(let $_ (collapse (let $what (superpose ({' '.join(acts)})) ({'step' if steps else 'does'} {space} $what))) done)")
        return [*lines, f"!(gives {sign(f'{step}{who}')})"]

    order = [who for who, _ in ends]
    for who, fails in ends:
        lines = [line for step in range(length) for line in part(who, step, "&self")]
        lines.append(f"!(until {sign(f'{length - 1}T' if who == order[0] else 'end')} 9000)")
        if fails:
            lines.append("!(/ 1 0)")
        if kind == "map":
            lines = [re.sub(r"\(gives (\S+)\)", r"(go gives \1 1)", re.sub(r"\((until|does|step) (?=[\"&])", r"(go \1 ", line)) for line in lines]
        head = SIGNS_IN_A_MAP if kind == "map" else "!(import! &self signs)\n"
        Path(folder, f"{who}.metta").write_text(head + "\n".join(lines) + "\n")
    Path(folder, "signs.metta").write_text(SIGNS)
    loads = {who: f"(case (catch (import! &s {who})) (((Error $_ (ImportUndoIncomplete $_ $_ $_)) half-undone) ((Error $_ $_) fails) ($_ loaded)))" for who in order}
    loads[order[0]] = f"(let $how {loads[order[0]]} (let $_ (gives {sign('end')}) $how))"
    # In the half where G ends first T is a file, too, that is loaded into another space.
    others = "(progn (import! &t T) other)" if order[0] == "G" else \
        f"(progn {' '.join(line.removeprefix('!') for step in range(length) for line in part('T', step, '&s'))} other)"
    Path(folder, "T.metta").write_text("\n".join([
        "!(import! &self signs)", *[line for step in range(length) for line in part("T", step, "&s")]]) + "\n")
    Path(folder, "program.metta").write_text("\n".join([
        "!(import! &self signs)", f"!(bind! &s {SPACES[kind]})",
        *[f"!(add-atom &s {atom(number, value)})" for number, (start, _) in enumerate(cases) for value in start],
        f"!(gives {sign('-1T')})",
        f"!(println! (did (collapse (hyperpose ({loads['F']} {loads['G']} {others})))))",
        "!(println! (left (collapse (get-atoms &s))))"]) + "\n")


def run(binary, workers, kind, as_text, steps, cases, length, ends):
    with tempfile.TemporaryDirectory(prefix="cetta-failed-", dir=os.environ.get("TMPDIR")) as folder:
        program(folder, kind, as_text, steps, cases, length, ends)
        done = subprocess.run([binary, "--lang", "petta", *([] if kind == "bag" else ["--profile", "extended"]), "--num-threads", str(workers),
                               "--no-results", f"{folder}/program.metta"], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, timeout=120,
                              preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CPU, (60, 60)))
    name = (f"{kind}, {'rows of the text' if as_text else 'forms'}{', in transactions' if steps else ''}, "
            + ", then ".join(f"{who} {'fails' if fails else 'is whole'}" for who, fails in ends))
    said = dict(ends)
    wanted = f"(did ({' '.join('fails' if said[who] else 'loaded' for who in 'FG')} other))"
    if done.returncode or wanted not in done.stdout or not (rows := re.search(r"^\(left \((.*)\)\)$", done.stdout, re.M)):
        return [f"{name}: status {done.returncode}\n{done.stdout[-600:]}"]
    found = {}
    for number, value in re.findall(r"\(h ?(\d+) (\d+|\$[^ ()]+)\)", rows[1]):
        found.setdefault(int(number), []).append(int(value) if value.isdigit() else 1)
    return [f"{name}: from {start}, {' '.join(who + sign + str(value) for who, sign, value in writes)}: wanted {wants}, found {has}"
            for number, (start, writes) in enumerate(cases)
            for wants, has in [(left(kind, start, writes, ends), tuple(sorted(found.get(number, []))))] if wants != has]


def check_order(binary, workers):
    """F takes the first job, G the second. A third writer adds the last.
    Neither failure order may put a returned job behind a later one."""
    idle = ("T", "-", 2)
    cases = [((1,), (("F", "-", 1), idle, idle)),
             ((1,), (idle, ("G", "-", 1), idle)),
             ((1,), (idle, idle, idle)),
             ((), (idle, idle, ("T", "+", 1)))]
    for steps, order in itertools.product((False, True), ("FG", "GF")):
        with tempfile.TemporaryDirectory(prefix="cetta-order-") as folder:
            program(folder, "bag", False, steps, cases, 3, [(who, True) for who in order])
            path = Path(folder, "program.metta")
            path.write_text("!(import! &self waiting)\n" + path.read_text() +
                            "!(println! (order (collapse (transform &s (take (h $x 1)) $x))))\n")
            done = subprocess.run([binary, "--lang", "petta", "--num-threads", str(workers),
                                   "--no-results", str(path)], stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
            lines = done.stdout.splitlines()
            if done.returncode or "(did (fails fails other))" not in lines or "(order (0 1 2 3))" not in lines:
                raise AssertionError(f"rollback order {order}, transactions={steps}: {done.stdout[-600:]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--workers", type=int, default=4, help="at least 3")
    parser.add_argument("--kind", choices=SPACES)
    parser.add_argument("--length", type=int, default=3, help="every history of up to so many writes")
    parser.add_argument("--sample", type=int, default=2000, help="and so many longer ones by chance")
    parser.add_argument("--seed", type=int, default=1)
    options = parser.parse_args()
    binary = str(options.binary.resolve())
    if options.kind in (None, "bag"):
        check_order(binary, options.workers)
    plays, played = [], 0
    for kind in [options.kind] if options.kind else SPACES:
        lengths = [(length, 0) for length in range(1, options.length + 1)] + ([(options.length + 2, options.sample)] if options.sample else [])
        for length, sample in lengths:
            cases = histories(kind, length, sample, options.seed)
            for as_text, steps in ((False, False), (True, False), (False, True)):
                if as_text and kind == "bag of new ones":
                    continue        # a text adds its rows in any case
                for order in ("FG", "GF"):
                    for fails in itertools.product((False, True), repeat=2):
                        plays.append((kind, as_text, steps, cases, length, tuple(zip(order, fails))))
                        played += len(cases)
    with ThreadPoolExecutor(options.jobs) as pool:
        failures = [text for texts in pool.map(lambda play: run(binary, options.workers, *play), plays) for text in texts]
    assert not failures, "\n".join(failures[:int(os.environ.get("SHOW", 8))]) + f"\n{len(failures)} of {played} histories"
    print(f"PASS: a file that fails takes back what it has written itself, in {played} histories")


if __name__ == "__main__":
    main()
