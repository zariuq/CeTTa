#!/usr/bin/env python3
"""A question drops the terms that it does not need any more while it is still open, and nothing else changes by it.

A session has a room for the terms that a question has made and that nobody needs. With CETTA_TCALC_SESSION_ROOM=0 there is
none, so they go as often as they can, and new terms get their numbers. With a small room some of them stay.

The pages that are written here have each something that has to stay, or that others have to be told about. They also show
what it costs that terms go: at most a few times as much time, and a memory that does not grow with it. The budget pays for
each question once, but turns can come at other times. So a budget that is hardly enough can end a question in one room and
not in another. What is decided is the same in each of them.

All questions of the fixtures beside this file, and the operations of check_sessions.py, are asked in sessions with several
budgets. What is decided there where all terms stay is decided in the same way, with the same words, where they go. Random
pages and derivations have a large budget, and nothing at all differs.

A session keeps answers for later questions, and forgets them when terms go. These answers make a question cheaper. So with
a small budget, or with an allowance for an inference, one that was asked behind others is compared once more alone.

usage: check_question_terms.py RUNNER [--pages | --numbers | FIXTURE ...]
where RUNNER is tests/tcalc/tcalc_session_main.c, compiled. With --pages nothing but the pages here, with --numbers those of
them that have something with a number of its own, and with names of fixtures only these."""
import os
import random
import re
import subprocess
import sys
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from check_first_answers import page_text, random_page
from check_random_circles import generate_program, generate_waiting_circle, render_program
from check_sessions import LOGIC, TYPES, commands_of, derivations, operations
from check_sorts_of_steps import Page
from fixture_jobs import fixture_jobs

HERE = Path(__file__).resolve().parent
ALL_STAY, NO_ROOM, LITTLE_ROOM, MIDDLE_ROOMS = str(2**64 - 1), "0", "2000", ("100000", "200000")     # bytes
BUDGETS = (*(25 * 2**n for n in range(12)), 200000)
SEEDS = 160
QUESTIONS = ("query", "derive", "derive-sequent", "form-term", "form-judgment")
TOKEN = re.compile(r'\s+|;[^\n]*|"(?:[^"\\]|\\.)*"|\(|\)|[^\s()";]+')


def forms(text):
    """The outermost forms, each in one line."""
    depth, form, found = 0, "", []
    for token in TOKEN.finditer(text):
        token = token[0]
        depth += (token == "(") - (token == ")")
        if token[0] == ";" or token.isspace(): token = " "
        form += token
        if not depth:
            if form.strip(): found.append(form.strip())
            form = ""
    return found


def head(form):
    return re.match(r"\(?([^\s()]*)", form)[1]


def questions_of(text):
    """A program without its budget and its questions, and these as the commands of a session."""
    program, commands = [], []
    for form in forms(text):
        if head(form) not in QUESTIONS:
            if head(form) != "budget": program.append(form)
            continue
        commands.append(form)
        if head(form) == "query":
            asked = form[len("(query"):-1].strip()
            commands.append(f"(ask t{len(commands)} {asked if asked[0] == '(' else f'({asked})'})")
    return "\n".join(program), commands


def session(runner, folder, program, commands, room, budget):
    """What each command answers, and how often terms were dropped while one was carried out. Before each operation they are
    dropped as well where there is no room."""
    text, asked = folder / f"{room}.tcalc", folder / f"{room}.commands"
    text.write_text(f"(budget {budget})\n{program}\n")
    asked.write_text("\n".join(f"{command}\n(line end-{place})" for place, command in enumerate(commands)) + "\n")
    done = subprocess.run([runner, text, asked], capture_output=True, text=True, timeout=600,
                          env={**os.environ, "CETTA_TCALC_SESSION_ROOM": room, "CETTA_TCALC_POOL_STATS": "1"})
    if done.returncode == 2 and re.fullmatch(r"error: .*\n", done.stdout): return None, 0     # it is no program with judgments
    dropped = re.search(r"\(TransformPool .* collections=(\d+)\)\n$", done.stderr)
    assert dropped, (program[:200], done.returncode, done.stdout[-300:], done.stderr[-600:])
    said, rest = [], done.stdout
    for place in range(len(commands)):
        answer, end, rest = rest.partition(f"(line end-{place} none)\n")
        assert end, (commands[place], answer[-300:])
        said.append(answer)
    return said, max(0, int(dropped[1]) - 2 * len(commands))


def open_answer(said):
    return re.search(r"\b(?:incomplete|undecided)\b|the budget is too small", said)


def alike(runner, folder, program, command, room, budget, before, now):
    """Whether a command says the same where all terms stay and with this room, or says something where the other is open:
    behind the commands before it, or else alone."""
    if before == now or open_answer(before): return True
    before, now = (session(runner, folder, program, [command], which, budget)[0][0] for which in (ALL_STAY, room))
    return before == now or open_answer(before)


def fixture_questions(runner, fixture):
    program, commands = questions_of(fixture.read_text())
    if not commands: return 0, 0, 0
    decided = dropped = 0
    with tempfile.TemporaryDirectory() as folder:
        for budget in BUDGETS:
            kept, _ = session(runner, Path(folder), program, commands, ALL_STAY, budget)
            if kept is None: return 0, 0, 0
            for room in (NO_ROOM, LITTLE_ROOM):
                said, times = session(runner, Path(folder), program, commands, room, budget)
                dropped += times
                for command, before, now in zip(commands, kept, said):
                    assert alike(runner, Path(folder), program, command, room, budget, before, now), (
                        fixture.name, budget, room, command[:400], before[:600], now[:600])
            decided += sum(not open_answer(answer) and not answer.startswith("error") for answer in kept)
    return len(commands) if decided else 0, decided, dropped


def random_sessions(seed):
    """Programs with commands, each with its budget."""
    rng = random.Random(seed)
    circle = (generate_waiting_circle if rng.random() < 0.2 else generate_program)(rng, 1000000)
    yield 1000000, *questions_of(render_program(circle))
    returns, rules = random_page(rng)
    first = {judgment: " (first)" for judgment in range(len(returns)) if rng.random() < 0.6}
    yield "1000000 (again 1000000)", *questions_of(page_text(returns, rules, first)[1])
    page = Page(seed)
    yield 1000000, *questions_of(page.text() + page.queries())
    if seed % 8 == 0:
        yield 1000000, questions_of(LOGIC)[0], [text for _, text in commands_of(derivations(seed)[0])]


def random_answers(runner, seed):
    asked = dropped = 0
    with tempfile.TemporaryDirectory() as folder:
        for budget, program, commands in random_sessions(seed):
            kept, _ = session(runner, Path(folder), program, commands, ALL_STAY, budget)
            for room in (NO_ROOM, LITTLE_ROOM, "20000"):
                said, times = session(runner, Path(folder), program, commands, room, budget)
                dropped += times
                for command, before, now in zip(commands, kept, said):
                    assert before == now, (seed, room, command[:400], before[:600], now[:600], program)
            asked += len(commands)
    return asked, dropped


def small_budgets(runner, budget):
    """Operations that have nothing to do with each other, most of them no questions. Which number a new term of the
    session gets says how many of those before it had an end."""
    program, commands = questions_of(TYPES)[0], [command for command, _ in operations()]
    with tempfile.TemporaryDirectory() as folder:
        kept, _ = session(runner, Path(folder), program, commands, ALL_STAY, budget)
        for room in (NO_ROOM, "1000", LITTLE_ROOM, "10000"):
            for command, before, now in zip(commands, kept, session(runner, Path(folder), program, commands, room, budget)[0]):
                before, now = (re.sub(r" \(terms q \d+", " (terms q", said) for said in (before, now))
                assert alike(runner, Path(folder), program, command, room, budget, before, now), (budget, room, command, before, now)
    return len(commands)


# Where neither side of an equation is known yet, only the queue can go on. It asks each premise behind that one by a call of
# its own, and so it does for the questions that have asked for this one. When such a call ends, the terms go that nobody
# needs any more. So `loop` holds, and what has asked it makes many calls. The premises NEVER do not hold, and the queue has
# found that out.
CALLS = """(mode loop (in $n)) (mode top (in $n)) (mode costly (in $n $of) (out $m))
(infer loop (= $x $y) (= $x $n) (= $y $n) --- (loop $n))
(infer zero --- (costly (z) $of (z)))
(infer more (costly $n $of $m) --- (costly (s $n) $of (t $m)))
(infer none --- (top (z)))
"""
NEVER, NEVER_OF_S = '(= $x $y) (= $x (z)) (= $y (a))', '(= $x $y) (= $x ("a")) (= $y ("s" ("a")))'


def number(count):
    return "(s " * count + "(z)" + ")" * count


def same_questions(calls, questions, steps):
    """Each call asks questions that all the others ask as well."""
    return CALLS + f"""(mode all (in $call $n))
(infer nothing --- (all $call (z)))
(infer each (costly {number(steps)} $n $m) (all $call $n) --- (all $call (s $n)))
(infer call (loop $n) (all $n {number(questions)}) (top $n) --- (top (s $n)))""", [f"(ask t (top {number(calls)}))"]


def other_questions(calls, steps):
    """Each call has a question of its own beside one that all the others ask as well."""
    return CALLS + f"""(mode both (in $n))
(infer both (costly {number(steps)} (own $n) $m) (costly {number(steps)} (all) $k) --- (both $n))
(infer call (loop $n) (both $n) (top $n) --- (top (s $n)))""", [f"(ask t (top {number(calls)}))"]


def large_answers(calls):
    """Each call asks the same questions, whose answers are found at once and are large terms. Those of the first three are
    others, so that these fill the room."""
    return CALLS + f"""(mode large (in $n $of) (out $m)) (infer large --- (large $n $of {"(t " * 2000}(pair $n $of){")" * 2000}))
(mode all (in $call $of $n)) (infer nothing --- (all $call $of (z)))
(infer each (large $n $of $m) (all $call $of $n) --- (all $call $of (s $n)))
(infer first (loop $n) (all $n $n {number(20)}) (top $n) --- (top (first $n)))
(infer call (loop $n) (all $n (same) {number(20)}) (top $n) --- (top (s $n)))""", [f"(ask t (top (first (first (first {number(calls)})))))"]


def small_questions(calls):
    """Two calls leave much behind, and then each one has a small question of its own."""
    return CALLS + f"""(infer first (costly {number(5000)} $n $m) (top $n) --- (top (first $n)))
(infer call (loop $n) (costly {number(10)} $n $m) (top $n) --- (top (s $n)))""", [f"(ask t (top (first (first {number(calls)}))))"]


# A call that has many small questions, one after the other. Nobody needs them any more when they have ended.
MANY = f"""(mode many (in $n $of)) (infer many-end --- (many (z) $of))
(infer many (costly {number(50)} (many $n $of) $m) (many $n $of) --- (many (s $n) $of))"""


def long_and_short(rounds, size=2500):
    """In each round some long calls make much more than they need, and then shorter ones leave what they have made."""
    long = " ".join(f"(many {number(length)} ({which} $n))" for which, length in (("a", size), ("b", size * 5 // 4), ("c", size * 8 // 5)))
    short = " ".join(f"(costly {number(10 * size)} ({which} $n) $m{which})" for which in "def")
    return CALLS + MANY + f"""(infer round (loop $n) {long} {short} (top $n) --- (top (s $n)))""", [f"(ask t (top {number(rounds)}))"]


def endless_question(steps):
    """Each call ends, and then there is another one."""
    return CALLS + f"""(mode next (in $n))
(infer next (loop $n) (costly {number(steps)} $n $m) (next (s $n)) --- (next $n))""", ["(ask t (next (a)))"]


def endless_try(way, allowance, steps, calls, cases=0):
    """The first inference has an allowance and comes to no end: it asks one question below the other, or one call follows the
    other, or in each of them something is absent. What has ended in between leaves its terms. The second one answers after
    some calls. For each of them all inferences but the last find the same question refused, one after the other in the queue,
    so they have many turns and make no terms."""
    return CALLS + f"""(mode below (in $n)) (infer below (costly {number(steps)} $n $m) (below (s $n)) --- (below $n))
(mode next (in $n)) (infer next (loop $n) (costly {number(steps)} $n $m) (next (s $n)) --- (next $n))
(mode gap (in $n)) (infer gap (loop $n) (absent (never $n)) (gap (s $n)) --- (gap $n))
(mode never (in $n)) (infer never (costly {number(steps)} $n $m) (nowhere $n) --- (never $n))
(mode nowhere (in $n)) (infer nowhere --- (nowhere (nowhere)))
(mode case (in $n)) (infer case-first {NEVER} --- (case $n))
{" ".join(f"(infer case-{place} (nowhere (case)) --- (case $n))" for place in range(cases))} (infer case-last --- (case $n))
(mode some (in $n)) (infer some-end --- (some (z))) (infer some (case $n) (some $n) --- (some (s $n)))
(mode one (in $n) (first (endless {allowance})))
(infer endless ({way} $n) --- (one $n)) (infer answer (some {number(calls)}) --- (one $n))""", ["(ask t (one (a)))"]


def in_one_call(page):
    """The same, and all of it is asked by one call that goes on until everything has ended."""
    return page[0].replace("(loop $n) ", ""), page[1]


def circles(depth, steps):
    """At each level three questions come back to one that is open: the second one asks the first, and the third one asks the
    second, which waits. Behind each there is much that nobody needs. No level has an answer, but the last one has."""
    return CALLS + f"""(mode level (in $n)) (mode back (in $n)) (mode again (in $n))
(infer level (costly {number(steps)} (first $n) $m) (back $n) --- (level $n))
(infer level-again (costly {number(steps)} (second $n) $m) (again $n) --- (level $n))
(infer back (costly {number(steps)} (third $n) $m) (level $n) --- (back $n))
(infer again (costly {number(steps)} (fourth $n) $m) (back $n) --- (again $n))
(infer level-down (level $n) --- (level (s $n)))
(mode none (in $n)) (infer none (absent (level $n)) (absent (back $n)) (absent (again $n)) --- (none $n))
(infer level-end --- (level (end)))""", [f"(ask t (level {number(depth)}))", f"(ask t (none {number(depth)}))",
                                          f"(ask t (level {number(depth).replace('(z)', '(end)')}))", f"(ask t (none {number(depth).replace('(z)', '(end)')}))"]


def back_to_answers(count, steps):
    """A goal goes through the answers of a question, another one through those of the next. Behind each pair there is much
    that nobody needs. Only the last one of all holds."""
    values = "".join(f'(infer {k}-{place} --- (value ("{k}") {number(place)}))' for k in "ab" for place in range(count))
    return CALLS + f"""(mode value (in $k) (out $x)) {values} (mode last (in $x $y)) (infer last --- (last {number(count - 1)} {number(count - 1)}))
(mode pair (in $n) (out $x)) (infer pair (value ("a") $x) (value ("b") $y) (costly {number(steps)} (own $n $x $y) $m) (last $x $y) --- (pair $n (both $x $y)))
(mode pairs (in $n)) (infer no-pair --- (pairs (z))) (infer pairs (pair $n (both $x $x)) (pairs $n) --- (pairs (s $n)))""", [f"(ask t (pairs {number(3)}))"]


def answers_that_move(before, count, steps):
    """A goal goes through the answers of a question, with much behind it that nobody needs. It has another one before it, which
    has found a term and which nobody asks again. So the answers of that one go, and those that the goal goes through get
    other numbers. One of them holds, each time another one. With the first answer all is over, so that this is one call."""
    others = " ".join(f"(infer before-{place} --- (before $n {number(place)} (pair $n (t $n))))" for place in range(before))
    values = " ".join(f"(infer value-{place} --- (value $n (pair $n {number(place)})))" for place in range(count))
    behind = " ".join(f"(costly {number(steps)} (own-{place} $n) $m{place})" for place in range(6))
    return CALLS + f"""(mode before (in $n) (out $x $found)) {others} (mode value (in $n) (out $x)) {values}
(mode holds (in $n $found $x $k)) (infer holds --- (holds $n (pair $n (t $n)) (pair $n $k) $k)) (mode one (in $n $k) (first))
(infer one (before $n {number(before - 1)} $found) (value $n $x) {behind} (holds $n $found $x $k) --- (one $n $k))""", [
        f"(ask t (one (a) {number(place)}))" for place in range(count)]


def answers_about_names(count, steps):
    """The same for answers about the second one of two names. In the question that has them it is the only name."""
    values = " ".join(f"(infer value-{place} --- (value $n (pair $n {number(place)})))" for place in range(count))
    return "(native-binder lam)\n" + CALLS + f"""(mode value (in $n) (out $x)) {values}
(mode holds (in $n $x $k)) (infer holds --- (holds $n (pair $n $k) $k)) (mode one (in $n $m $k) (first)) (mode all (in $k) (first))
(infer one (value $m $x) (costly {number(steps)} (own $n) $l) (holds $m $x $k) --- (one $n $m $k))
(infer all (fresh $n (fresh $m (one $n $m $k))) --- (all $k))""", [f"(ask t (all {number(place)}))" for place in range(count)]


def assumed_in_turn():
    """The same question under an assumption about one judgment, and then about another one. Between them all terms go, and with
    them the table of contexts. In the next one the judgments that something is assumed about have the number of those before."""
    return """(mode a (in $n)) (family a a) (mode b (in $n)) (family b b) (mode goal (in $n)) (mode with-a (in $n)) (mode with-b (in $n))
(infer goal (b $n) --- (goal $n))
(infer with-a (with (a $n) (goal $n)) --- (with-a $n))
(infer with-b (with (b $n) (goal $n)) --- (with-b $n))""", ["(ask t (with-a (z)))", "(ask t (with-b (z)))", "(ask t (with-a (z)))"]


def answers_found_twice(depth, count):
    """At each level two inferences find the same answers, and there is something behind each one that nobody needs. A level
    that forgot which answers it has would have them twice. The first question is about the last answer, the second one about
    one that is not there, and the third one has all of them."""
    ends = " ".join(f"(infer twice-{place} --- (twice (z) {number(place)}))" for place in range(count))
    return CALLS + f"""(mode twice (in $n) (out $x)) {ends}
(infer left (twice $n $x) (costly (s (z)) (left $n $x) $m) --- (twice (s $n) $x))
(infer right (twice $n $x) (costly (s (z)) (right $n $x) $m) --- (twice (s $n) $x))
(infer all (twice $n $x) --- (top (all $n $x)))""", [*(f"(ask t (top (all {number(depth)} {number(asked)})))" for asked in (count - 1, count)),
                                                      f"(ask t (twice {number(depth)}))"]


def many_answers(calls):
    """Each call asks for all answers of some questions, for more or fewer than the call before."""
    counts = {"a": 10, "b": 40, "c": 25}
    page = CALLS + "(mode value (in $k) (out $x)) (mode up (in $n)) (mode down (in $n))\n"
    page += "\n".join(f'(infer {k}-{place} --- (value ("{k}" $n) (pair $n ("{place}"))))' for k in counts for place in range(counts[k]))
    for way, order in (("up", "abc"), ("down", "cba")):
        asked = " ".join(f'(value ("{k}" $n) (pair $n ("{place}")))' for k in order for place in range(counts[k]))
        page += f"\n(infer {way} {asked} --- ({way} $n))"
    return page + "\n(infer call (loop $n) (up $n) (down (s $n)) (top $n) --- (top (s $n)))", [f"(ask t (top {number(calls)}))"]


def from_the_queue(sort):
    """The queue has answered `plain`. The next call takes that from there, behind eighty questions of its own, and nothing
    else stays of it. The one behind it asks more questions, all of them below an assumption. At last a step makes the same
    assumption about a name of this sort, and asks `plain` again. That does not need the assumption, so the step has to
    find out whether it is formed, which rests on the context of the answer."""
    def number(count): return '("s" ' * count + '("a")' + ")" * count
    return f"""(native-binder lam) (telescope "a" (result "S")) (telescope "s" (Pi "S" (x. (result "S"))))
(mode told (in 0) (out 1) (sorts "S" "T")) (family Told told)
(mode plain (in 0) (sorts "S")) (infer plain-never (($k "S") ($x "S") ($y "S")) {NEVER_OF_S} --- (plain $k)) (infer plain (($k "S")) --- (plain $k))
(mode chain (in 0) (sorts "S")) (infer chain-end --- (chain ("a"))) (infer chain (($k "S")) (chain $k) --- (chain ("s" $k)))
(mode behind (in 0) (sorts "S")) (infer behind (($k "S")) (chain {number(80)}) (plain $k) --- (behind $k))
(mode below (in 0 1 2) (sorts "S" "S" "T")) (infer below-end (($k "S") ($n "T")) (told $k $n) --- (below ("a") $k $n))
(infer below (($i "S") ($k "S") ($n "T")) (below $i $k $n) --- (below ("s" $i) $k $n))
(mode last (in 0) (sorts "S")) (infer last-never (($k "S") ($x "S") ($y "S")) {NEVER_OF_S} --- (last $k))
(infer last (($k "S")) (fresh ($n "{sort}") (with (Told $k $n) (plain $k))) --- (last $k))
(mode all (in 0) (sorts "S")) (infer all-never (($k "S") ($x "S") ($y "S")) {NEVER_OF_S} --- (all $k))
(infer all (($k "S")) (plain $k) (behind $k) (fresh ($n "T") (with (Told $k $n) (below {number(120)} $k $n))) (last $k) --- (all $k))
""", ['(ask t (all ("a")))']


def behind_an_absence(steps):
    """The queue has not looked at the answer about `part` when a run of its own finds the absence. That one drops its terms,
    and what was read of the inferences goes with them. Then the step of that answer is written."""
    return CALLS + f"""(mode nothing (in $n)) (infer nothing (nothing $n) --- (nothing (none $n)))
(mode part (in $n)) (infer part (absent (nothing $n)) (costly $n (a) $m) --- (part $n))
(mode whole (in $n)) (infer whole-not (part $n) (nothing $n) --- (whole $n)) (infer whole --- (whole $n))
(mode never (in $n)) (infer never (costly $n (b) $m) (nothing $m) --- (never $n))
(mode all (in $n)) (infer all-never {NEVER} --- (all $n))
(infer all (whole $n) (absent (never $n)) (part $n) --- (all $n))""", [f"(query all {number(steps)})"]


def digits(count):
    text = '("one")'
    for digit in f"{count:b}"[1:]: text = f'("{"odd" if digit == "1" else "even"}" {text})'
    return text


def assumptions(seed, calls=24, apart=False):
    """Each call assumes something for each term of a list. Its contexts stay, and they are found by the numbers of the terms
    in them. So if such a term went a later context could be taken for this one. Here that would be one whose assumption is
    not formed, or one with a name of another sort. The calls are those of one question, or each is some questions of its own."""
    rng, commands = random.Random(seed), []

    def premises():
        """They make some terms, so that nobody can tell which numbers the next ones get."""
        terms = ["$k", *(f"$k{place}" for place in range(rng.randrange(4)))]
        return " ".join(f'({term} "S")' for term in terms), " ".join(map("(twice {} {})".format, terms, terms[1:]))

    page = f"""(native-binder lam) (telescope "one" (result "S")) (telescope "other" (result "R"))
(telescope "odd" (Pi "S" (x. (result "S")))) (telescope "even" (Pi "S" (x. (result "S"))))
(telescope "pair" (Pi "S" (x. (Pi "S" (y. (result "S"))))))
(mode loop (in 0) (sorts "S")) (infer loop (($k "S") ($x "S") ($y "S")) (= $x $y) (= $x $k) (= $y $k) --- (loop $k))
(mode twice (in 0) (out 1) (sorts "S" "S")) (infer twice (($k "S")) --- (twice $k ("pair" $k $k)))
(mode never (in 0) (sorts "S")) (mode calls (in 0) (sorts "S")) (infer calls --- (calls {digits(calls + 1)}))
"""
    for kind, places in (("input", "(in 0) (out)"), ("output", "(in) (out 0)")):
        page += f"""(mode {kind} {places} (sorts "S")) (family of-{kind} {kind})
(mode asks-{kind} (in 0) (sorts "S")) (infer asks-{kind} (($k "S")) ({kind} ("pair" $k $k)) --- (asks-{kind} $k))
"""
    for call in range(calls):
        (some, making), (others, before) = premises(), premises()
        kind = rng.choice(("input", "output", "name"))
        page += f"""(mode one-{call} (in 0) (sorts "S")) (mode first-{call} (in 0) (sorts "S")) (mode all-{call} (in 0) (sorts "S"))
(infer all-{call} --- (all-{call} ("one")))
(infer all-more-{call} (($k "S") ($rest "S")) (one-{call} $k) (all-{call} $rest) --- (all-{call} ("pair" $k $rest)))
"""
        if kind != "name":
            page += f"""(infer first-{call} (($k "S")) --- (first-{call} $k))
(infer unformed-{call} ({some}) {making} (with (of-{kind} ("pair" ("other") $k)) (asks-{kind} $k)) --- (one-{call} $k))
(infer formed-{call} ({others}) {before} (with (of-{kind} ("pair" $k $k)) (asks-{kind} $k)) --- (one-{call} $k))
"""
        else:     # the sort of the name is asked in a context that this call makes, or in one that is older
            page += f"""(mode told-{call} (in 0) (out 1) (sorts "S" "T{call}")) (family Told-{call} told-{call})
(mode more-{call} (in 0) (out 1 2) (sorts "S" "T{call}" "U")) (family More-{call} more-{call})
(mode asks-{call} (in 0) (out 1) (sorts "S" "T{call}")) (infer asks-{call} (($n "T{call}") {some}) {making} (told-{call} $k $n) --- (asks-{call} $k $n))
(mode any-{call} (in 0) (sorts "T{call}")) (infer any-{call} (($n "T{call}")) --- (any-{call} $n))
(infer one-{call} ({others}) {before} (fresh $n (with (Told-{call} $k $n) (asks-{call} $k $n) (any-{call} $n))) --- (one-{call} $k))
(mode both-{call} (in 0 1 2) (sorts "S" "T{call}" "U"))
(infer both-{call} (($k "S") ($n "T{call}") ($m "U")) (more-{call} $k $n $m) --- (both-{call} $k $n $m))
(infer both-never-{call} (($k "S") ($n "T{call}") ($m "U")) (never $k) (told-{call} $k $n) --- (both-{call} $k $n $m))
(infer first-{call} (($k "S")) (fresh $n (fresh $m (with (More-{call} $k $n $m) (with (Told-{call} $k $n) (both-{call} $k $n $m))))) --- (first-{call} $k))
"""
        terms = [digits(rng.randrange(1, 10000)) for _ in range(rng.randrange(1, 6))]
        asked = [*(f"(first-{call} {term})" for term in terms),
                 f"(all-{call} " + "".join(f'("pair" {term} ' for term in terms) + '("one")' + ")" * len(terms) + ")"]
        page += f'(infer calls-{call} (loop {digits(call + 1)}) {" ".join(asked)} (calls {digits(call + 2)}) --- (calls {digits(call + 1)}))\n'
        commands += [f"(ask t {question})" for question in asked]
    return page, commands if apart else ['(ask t (calls ("one")))']


def contexts_of_before(count=8):
    """The contexts of a session stay, too. The first questions assume something of a term, each of another one, and the later
    ones of a name that they open. If such a question found a context by the number of a term that is gone it would seem to
    have no names, and the next name that it opens could be the one of the assumption."""
    def term(size): return '("s" ' * size + '("a")' + ")" * size
    page = """(native-binder lam) (telescope "a" (result "S")) (telescope "s" (Pi "S" (x. (result "S"))))
(mode knows (in 0) (sorts "S")) (family Knows knows)
(mode term (in 0) (sorts "S")) (infer term (($k "S")) (with (Knows $k) (knows $k)) --- (term $k))
(mode same (in 0) (sorts "S")) (infer same (($k "S")) (fresh ($n "S") (with (Knows $n) (knows $n))) --- (same $k))
(mode new (in 0) (sorts "S")) (infer new (($k "S")) (fresh ($n "S") (knows $n)) --- (new $k))
(mode other (in 0) (sorts "S")) (infer other (($k "S")) (fresh ($n "S") (with (Knows $n) (new $k))) --- (other $k))
"""
    return ((page, [f"(ask t ({which} {term(size)}))" for which in ("term", "same", "other") for size in range(count)]),
            2 * count * ANSWERED + count * REFUSED)


def kept_answers(small=20, size=30):
    """Pages with what is expected of them. A call asks small questions about terms of its own, or one whose answer is such a
    term. The session keeps each answer for the next questions until these terms go, and then other terms have their numbers."""
    def ask(*names): return f'(ask t (calls {"".join(f"({name} " for name in names)}(z){")" * len(names)}))'
    page = CALLS + f"""(step one) (space multiset) (admit put (read (put $x)) --- $x)
(mode colour (in $x) (out $c)) (infer red --- (colour (pair (a $k) $n) (red))) (infer blue --- (colour (pair (b $k) $n) (blue)))
(mode shade (in $x) (out $c)) (infer shade (colour $x $c) --- (shade $x $c))
(mode shades (in $k $n $c)) (infer shades-end --- (shades $k (z) $c))
(infer shades (shade (pair $k $n) $c) (shades $k $n $c) --- (shades $k (s $n) $c))
(mode marked (in $x)) (infer marked (read (mark $x)) --- (marked $x)) (mode seen (in $x)) (infer seen (marked $x) --- (seen $x))
(mode unseen (in $k $n)) (infer unseen-end --- (unseen $k (z)))
(infer unseen (absent (seen (pair $k $n))) (unseen $k $n) --- (unseen $k (s $n)))
(mode build (in $k) (out $t)) (infer build --- (build $k (pair (t $k) (t (t $k)))))
(mode built (in $k $n)) (infer built (build $k (pair (t $k) (t (t $k)))) --- (built $k $n))
(mode many (in $n)) (infer many-end --- (many (z)))
(infer many (shades (a $n) {number(size)} (red)) (unseen (c $n) {number(size)}) (many $n) --- (many (s $n)))
(mode calls (in $l)) (infer calls-end --- (calls (z)))
(infer call-red (loop $l) (shades (a (z)) {number(size)} (red)) (calls $l) --- (calls (red $l)))
(infer call-blue (loop $l) (shades (b (z)) {number(size)} (blue)) (calls $l) --- (calls (blue $l)))
(infer call-wrong (loop $l) (shades (b (z)) {number(size)} (red)) (calls $l) --- (calls (wrong $l)))
(infer call-build (loop $l) (built (a (z)) $l) (calls $l) --- (calls (build $l)))
(infer call-small (loop $l) (costly {number(10)} (small $l) $m) (calls $l) --- (calls (small $l)))
(infer call-many (loop $l) (many {number(size)}) (calls $l) --- (calls (many $l)))
"""
    for count in range(4):     # small calls make a few terms each, so that some later ones have the numbers of the first call
        for one, other, expected in ("red", "blue", ANSWERED), ("red", "wrong", REFUSED), ("build", "build", ANSWERED):
            yield (page, [ask(one, *["small"] * count, other)]), expected
    # The small calls leave enough behind that the terms of the large one do go in a room of a middle size, and there the
    # next operation begins without another collection.
    first = ask(*["small"] * small, "many")
    for colour, expected in ("blue", ANSWERED), ("red", REFUSED):
        yield (page, [first, *(f"(ask t (shades (b (z)) {number(n)} ({colour})))" for n in range(1, 13))]), ANSWERED + 12 * expected
    # A line and an atom come for something that the large call has asked. The rest of it stays as it was.
    changes = f"(given l (marked (pair (c (z)) {number(3)})))", f"(ask-command change (put (mark (pair (c (z)) {number(5)}))))"
    yield ((page, [first, *changes, *(f"(ask t (seen (pair (c (z)) {number(n)})))" for n in range(12))]),
           "".join(ANSWERED if n in (3, 5) else REFUSED for n in range(12)))


def small_after_large(count):
    """The calls of the first question leave much. Each of the others is about a number of its own and needs what holds for
    its half, which the questions before it have asked as well."""
    page = CALLS + f"""(mode half (in $n) (out $m)) (infer half-odd --- (half ("odd" $n) $n)) (infer half-even --- (half ("even" $n) $n))
(mode good (in $n)) (infer good-one --- (good ("one"))) (infer good (half $n $m) (good $m) (costly {number(12)} $m $k) --- (good $n))
(mode large (in $l)) (infer large-end --- (large (z)))
(infer large (loop $l) (costly {number(5000)} $l $m) (large $l) --- (large (s $l)))"""
    return page, [f"(ask t (large {number(6)}))", *(f"(ask t (good {digits(100000 + 7 * place)}))" for place in range(count))]


def one_by_one(terms, size):
    """There is a question about each of these terms, and then one about all of them."""
    asked = [f"$k{place}" for place in range(terms)]
    page = f"""(telescope "s" (Pi "S" (x. (result "S")))) (mode is (in 0) (sorts "S")) (infer is (($k "S")) --- (is $k))
(mode are (in {" ".join(map(str, range(terms)))}) (sorts {'"S" ' * terms})) (infer are ({" ".join(f'({k} "S")' for k in asked)}) --- (are {" ".join(asked)}))
"""
    commands, last = [], 0
    for place in range(terms):
        page += f'(telescope "a{place}" (result "S"))'
        first, last = last + 1, last + size
        commands += [f'(terms t {first} (construct "a{place}") {" ".join(f"""(construct "s" {number})""" for number in range(first, last))})',
                     f"(ask t (is (of t {last})))"]
    return page, [*commands, f"(ask t (are {' '.join(f'(of t {(place + 1) * size})' for place in range(terms))}))"]


def measured(runner, program, commands, room, budget=10**9):
    """The answers, the seconds of the processor, and the kilobytes that were taken."""
    with tempfile.TemporaryDirectory() as folder:
        text, asked = Path(folder) / "page.tcalc", Path(folder) / "page.commands"
        text.write_text(f"(budget {budget})\n{program}\n")
        asked.write_text("\n".join(commands) + "\n")
        run = subprocess.Popen([runner, text, asked], stdout=subprocess.PIPE, text=True, env={**os.environ, "CETTA_TCALC_SESSION_ROOM": room})
        ends = threading.Timer(300, run.kill)
        ends.start()
        said = run.stdout.read()
        _, status, used = os.wait4(run.pid, 0)
        run.returncode = os.waitstatus_to_exitcode(status)
        ends.cancel()
    assert run.returncode in (0, 2), (room, run.returncode, said[-600:])     # 2: an operation was an error
    return said, used.ru_utime, used.ru_maxrss


ANSWERED, REFUSED = "(asked answered (terms t 1))\n", "(asked refused (terms t 1))\n"


def numbers(runner):
    """What has a number of its own stays, or its number means something else. Here that would be a wrong answer."""
    pages = [(many_answers(10), ANSWERED), (in_one_call(many_answers(10)), ANSWERED), (back_to_answers(6, 30), ANSWERED), (circles(5, 20), ANSWERED + REFUSED),
             (answers_that_move(10, 6, 200), 6 * ANSWERED), (answers_about_names(6, 400), 6 * ANSWERED), (answers_found_twice(1, 12), " (11) (12))\n"),
             (assumed_in_turn(), REFUSED + ANSWERED + REFUSED), (from_the_queue("T"), ANSWERED), (from_the_queue("U"), REFUSED),
             (behind_an_absence(20), "(queried all answered)\n"), contexts_of_before(), *kept_answers(),
             *((assumptions(seed, apart=apart), ANSWERED) for apart in (False, True) for seed in range(40))]
    for place, (page, expected) in enumerate(pages):
        kept, _, _ = measured(runner, *page, ALL_STAY)
        assert kept.endswith(expected), (place, kept)
        for room in (NO_ROOM, LITTLE_ROOM, *MIDDLE_ROOMS):
            said, _, _ = measured(runner, *page, room)
            assert said == kept, ("a number means something else than before", place, room, said, kept)
    print(f"PASS: {len(pages)} pages with many answers, with contexts of their own, with answers of the queue, with steps or with kept "
          "answers say the same where the terms go that they do not need")


def retained_work(runner):
    """The equation sends the question to the queue. Both facts stay
    available to it, so there is no discarded work to refund."""
    page = """(mode fact (in $n)) (mode top (in $n))
(infer first --- (fact (a)))
(infer other --- (fact (b)))
(infer top (= $x $y) (= $x $n) (= $y $n) (fact (a)) (fact (b)) --- (top $n))"""
    commands = ["(ask t (top (a)))"]

    def answer(room, budget):
        return measured(runner, page, commands, room, budget)[0]

    # Find the boundary from the ordinary run, independently of unit prices.
    low, high = 0, 32
    assert answer(ALL_STAY, high) == ANSWERED
    while high - low > 1:
        mid = (low + high) // 2
        if answer(ALL_STAY, mid) == ANSWERED:
            high = mid
        else:
            low = mid
    assert answer(NO_ROOM, high) == ANSWERED
    before = answer(ALL_STAY, low)
    assert open_answer(before) and answer(NO_ROOM, low) == before, ("refunded work kept by the queue", low)


def budgets(runner):
    """The smallest budget that is enough where all terms stay is enough for these pages where they go. An inference with an
    allowance pays for what it asks again, and with an endless one beside it twice as much is enough."""
    tries = [endless_try(way, *sizes) for way in ("below", "next", "gap") for sizes in ((30, 0, 1), (30, 5, 5), (100, 1, 1), (400, 3, 10))]
    pages = [*(as_it_is for page in (same_questions(20, 10, 20), other_questions(20, 50), many_answers(5)) for as_it_is in (page, in_one_call(page))),
             back_to_answers(4, 20), from_the_queue("T"), *((page, [command]) for page, commands in [circles(3, 20)] for command in commands[1:3]),
             one_by_one(5, 100), *map(assumptions, range(12)), *tries]
    for place, page in enumerate(pages):
        expected, _, _ = measured(runner, *page, ALL_STAY)
        assert "(asked answered" in expected, (place, expected)
        few, enough = 0, 2**20
        while enough - few > 1:
            budget = (few + enough) // 2
            if measured(runner, *page, ALL_STAY, budget)[0] == expected: enough = budget
            else: few = budget
        for room in (NO_ROOM, LITTLE_ROOM):
            said, _, _ = measured(runner, *page, room, enough * (2 if page in tries else 1))
            assert said == expected, ("a budget is met earlier", place, room, enough, said)
    print(f"PASS: for {len(pages)} questions the smallest budget that is enough where all terms stay is enough where they go, "
          f"or twice as much for {len(tries)} of them where an inference without an end has an allowance")


def hardly_enough(runner):
    """With a budget that is hardly enough a question is open in one room and decided in another. It is never decided in two
    ways, and with twice as much it is decided in each. These need somewhat more than the stack may take at once."""
    sizes, open_in_some = ((3, 28), (2, 30), (6, 10), (4, 20)), 0
    for size in sizes:
        page, commands = answers_found_twice(*size)
        for command, expected in zip(commands, ("answered", "refused")):
            def verdicts(budget, rooms=(ALL_STAY, NO_ROOM, "500", LITTLE_ROOM)):
                return [measured(runner, page, [command], room, budget)[0].split()[1] for room in rooms]
            few, enough = 0, 2**16
            while enough - few > 1:
                budget = (few + enough) // 2
                if verdicts(budget, [ALL_STAY]) == [expected]: enough = budget
                else: few = budget
            for budget in (*(enough * part // 16 for part in range(8, 24)), 2 * enough, 16 * enough):
                said = verdicts(budget)
                assert {*said} <= {expected, *(["incomplete"] if budget < 2 * enough else [])}, (size, command, budget, enough, said)
                open_in_some += len({*said}) > 1
    print(f"PASS: {2 * len(sizes)} questions with budgets that are hardly enough: {open_in_some} times one room leaves open what "
          "another one decides, none decides it in another way, and twice the budget is enough in each")


def repeated_answer_work(runner):
    """Building a large term is part of the work a repeated answer saves."""
    def collections(folder, calls):
        replies, dropped = session(runner, folder, *large_answers(calls), "1", 10**6)
        assert replies == [ANSWERED], (calls, replies)
        return dropped

    # Three distinct calls fill the room. Reusing the same large answers
    # after that must not keep dropping them and building them again.
    with tempfile.TemporaryDirectory() as folder:
        first, later = (collections(Path(folder), calls) for calls in (6, 24))
    assert 0 < first and 0 < later <= 2 * first, (first, later)


def costs(runner):
    """What it costs that terms go: at most a few times as much time, and the memory does not grow with it."""
    repeated_answer_work(runner)
    for name, page in (("the same questions are answered again and again", same_questions(400, 100, 200)),
                       ("the same terms are made again and again", large_answers(6000)),
                       ("each small question has to pay for the whole table", small_questions(12000)),
                       ("an inference that is laid aside makes many terms", endless_try("next", 100, 2000, 4000, 20)),
                       ("an inference with an allowance looks for what is absent", endless_try("gap", 300000, 300, 1)),
                       ("an inference with an allowance has a try on the stack", endless_try("below", 10**6, 1000, 1)),
                       ("one call asks the same questions again and again", in_one_call(same_questions(400, 100, 200))),
                       ("one call makes the same terms again and again", in_one_call(large_answers(3000))),
                       ("one call has many small questions", in_one_call(small_questions(12000))),
                       ("one call goes back to answers again and again", back_to_answers(30, 100))):
        said, seconds, _ = measured(runner, *page, ALL_STAY)
        assert said == ANSWERED, said
        for room in ("500", "5000", "50000", "200000"):
            said, now, _ = measured(runner, *page, room)
            assert said == ANSWERED and now < 5 * seconds + 0.5, (name, room, seconds, now, said)
    with tempfile.TemporaryDirectory() as folder:
        said, dropped = session(runner, Path(folder), *large_answers(6000), "50000", 10**9)
        assert said == [ANSWERED] and dropped <= 64, ("the room did not grow for large repeated terms", dropped)
    _, whole, _ = measured(runner, *endless_question(1000), ALL_STAY, 300000)
    for room in (LITTLE_ROOM, "200000"):
        for form in (tuple, in_one_call):
            (said, _, few), (more, _, many) = (measured(runner, *form(other_questions(calls, 1000)), room) for calls in (300, 1200))
            assert said == more == ANSWERED and many < 2 * few, ("the memory of a question grows with its time", form, room, few, many, said, more)
        for form in (tuple, in_one_call):
            said, now, _ = measured(runner, *form(endless_question(1000)), room, 300000)
            assert said.startswith("(asked incomplete") and now < 5 * whole + 0.5, ("a question without an end takes more than its budget", form, room, whole, now, said)
    (said, _, few), (more, _, many) = (measured(runner, *long_and_short(rounds), LITTLE_ROOM) for rounds in (1, 4))
    assert said == more == ANSWERED and many < 2 * few, ("what calls leave makes more room for the next ones", few, many, said, more)
    for form in (tuple, in_one_call):
        program, commands = form(other_questions(1200, 1000))
        (first, _, once), (said, _, twice) = (measured(runner, program, times * commands, LITTLE_ROOM, 3000000) for times in (1, 2))
        assert said == 2 * first == 2 * ANSWERED and twice < 2 * once, ("a question takes from the next one what it may drop", form, once, twice, said)
    for room in (LITTLE_ROOM, "200000"):
        (said, short, few), (more, long, many) = (measured(runner, *small_after_large(count), room) for count in (3000, 12000))
        assert said == 3001 * ANSWERED and more == 12001 * ANSWERED, (said[-300:], more[-300:])
        assert many < 2 * few and long < 5 * short + 0.5, ("small questions after a large one", room, short, long, few, many)
    print("PASS: calls that ask the same questions, that make large terms or that make few of them take at most a few times as long "
          "as where all terms stay, four times as many calls take less than twice the memory, and so do four times as many small "
          "questions after a large one, in proportion to their time, and a question without an end comes to the end of its budget")


def main():
    runner, names = Path(sys.argv[1]).resolve(), sys.argv[2:]
    if names in ([], ["--pages"]): retained_work(runner)
    if names in ([], ["--pages"], ["--numbers"]): numbers(runner)
    if names in ([], ["--pages"]):
        budgets(runner)
        hardly_enough(runner)
        costs(runner)
    if names and names[0].startswith("--"): return
    fixtures = [HERE / f"{name}.tcalc" for name in names] or [f for f in sorted(HERE.glob("*.tcalc")) if "(query" in f.read_text()]
    with ThreadPoolExecutor(fixture_jobs(os.cpu_count() or 1)) as threads:
        try:
            found = list(threads.map(lambda fixture: fixture_questions(runner, fixture), fixtures))
            others = [] if names else list(threads.map(lambda seed: random_answers(runner, seed), range(SEEDS)))
            small = 0 if names else sum(threads.map(lambda budget: small_budgets(runner, budget), range(1, 160)))
        except BaseException:
            threads.shutdown(wait=False, cancel_futures=True)     # one of them says enough
            raise
    print(f"PASS: {sum(f[0] for f in found)} questions of {sum(f[0] > 0 for f in found)} fixtures have the same answers where their terms go "
          f"({sum(f[1] for f in found)} answers, {sum(f[2] for f in found)} times while a question was open)")
    if others:
        print(f"PASS: so have {sum(asked for asked, _ in others)} commands of random pages ({sum(times for _, times in others)} times), "
              f"and {small} operations with small budgets")


if __name__ == "__main__":
    main()
