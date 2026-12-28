#!/usr/bin/env python3
"""Rules that wait at a space, in PeTTa and in HE.

Every program under tests/waiting and examples/waiting, and the examples of
docs/waiting.txt, is run by each language that has it, under each of its profiles and on
several workers, and must print the same: who was served, which messages are left and how
many rules still wait.  Programs in petta/ or he/ say what only that language can.  PeTTa's
rules have their turns on all workers at once, HE's on one.  PeTTa's programs also run
where a space keeps relations from its first atom on (CETTA_SPACE_DENSE=eager)."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1] / "waiting"
EXAMPLES = ROOT.parents[1] / "examples" / "waiting"
PAGE = ROOT.parents[1] / "docs" / "waiting.txt"
PROFILES = {
    "petta": ("", "extended", "ai"),
    "he": ("", "he-compat", "he-dtt", "extended", "ai"),
}
# Only these profiles have HE's branches, stacks and queues, snapshots, and a bind! in PeTTa
# that gives a name that has a space another.  And only there a table goes when something is written.
ONLY = {program: ("extended", "ai")
        for program in ("he/branches", "petta/renamed", "petta/kept_in_order", "petta/tabled", "emptied",
                        "laid_together", "waiting/heartbeat")}
# Thousands of them: once is enough.
ONLY["petta/many_that_wait"] = ("extended",)
# In these what metta answers is evaluated to its end.
ONLY["he/written_elsewhere"] = ("", "extended", "ai")
# In the others an include ends at an error as upstream's does: what stands before it stays.
ONLY["he/undone"] = ("", "extended", "ai")
# An uncaught error of PeTTa's ends the run with status 2.
STATUS = {"petta/failing": 2}
# In HE the error answer itself is hidden by --no-results. The CLI
# reports that the unread print following the turn was skipped.
HIDDEN_ERROR = "warning: an Error answer ended the run; the rest of the program was not run\n"


def programs(language):
    return [PAGE] + [program for folder in (ROOT, EXAMPLES) for place in (folder, folder / language)
                     for program in sorted(place.glob("*.metta"))]


def name_of(program):
    if program == PAGE:
        return "page"
    folder = EXAMPLES.parent if program.is_relative_to(EXAMPLES) else ROOT
    return str(program.relative_to(folder).with_suffix(""))


def text_of(program):
    """The program's text; of the page, its examples, which are one program."""
    text = program.read_text()
    if program != PAGE:
        return text
    lines, example = [], False
    for line in text.splitlines():
        example = line.startswith(("    !(", "    (= ")) or example and line.startswith("     ")
        if example:
            lines.append(line)
    return "\n".join(lines) + "\n"


def run(binary, language, profile, workers, program, relations=None):
    name = name_of(program)
    hidden_error = name in ("he/failing", "he/questions")
    expected = (ROOT / "page" if program == PAGE else program).with_suffix(".expected").read_text()
    with tempfile.TemporaryDirectory(prefix="cetta-waiting-", dir=os.environ.get("TMPDIR")) as folder:
        text = text_of(program)
        if program == PAGE or "STORE_PATH" in text:
            (Path(folder) / "store").mkdir(mode=0o700)
            program = Path(folder) / "program.metta"
            program.write_text(text.replace("STORE_PATH", str(Path(folder) / "store")))
        command = [binary, "--lang", language, "--num-threads", str(workers), "--no-results"]
        if profile:
            command[3:3] = ["--profile", profile]
        for _ in range(3):
            done = subprocess.run(command + [str(program)], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE if hidden_error else subprocess.STDOUT,
                                  text=True, timeout=120,
                                  env=dict(os.environ, CETTA_SPACE_DENSE=relations) if relations else None)
            if name != "outside_order" or done.returncode:
                break
            # A pause can give a 100 ms timer a later deadline than
            # a 150 ms timer submitted first. Require a fresh sample
            # only when the measured precondition failed, regardless of
            # order. A lost event or failed second check always fails.
            late = re.fullmatch(r"\(submission-age (\d+)\)\n\(due \(([\d ]+)\)\)\n"
                                r"\(together in-their-order\)\n", done.stdout)
            if not late or int(late[1]) < 50 or sorted(map(int, late[2].split())) != [50, 100, 150, 200]:
                break
    if hidden_error and done.stderr != HIDDEN_ERROR:
        return f"FAIL: {name} in {profile or 'default'}: expected {HIDDEN_ERROR!r}, got {done.stderr!r}"
    if done.returncode == STATUS.get(name, 0) and done.stdout == expected:
        return None
    return (f"FAIL: {name} in {language} {profile or 'default'} on {workers} worker(s)"
            f"{', relations ' + relations if relations else ''}, status {done.returncode}\n"
            f"expected:\n{expected}got:\n{done.stdout}")


def prompt(binary, language):
    """At the prompt a rule gets its turn before the next line is read, and one
    that fails costs neither the session nor what others do, or it itself does with
    the other atoms it has read."""
    lines = """!(import! &self waiting)
!(bind! &q (new-space))
!(await (transform &q (take (a $x)) (println! (one $x))))
!(add-atom &q (a 1))
!(println! after-the-first)
!(await (transform &q (take (b $x)) (let $tenth (/ 10 $x) (println! (tenth $tenth)))))
!(add-atom &q (b 0))
!(println! after-the-failure)
!(await (transform &q (take (c $x)) (println! (three $x))))
!(add-atom &q (c 1))
!(whenever (transform &q (read (d $x)) (let $tenth (/ 10 $x) (println! (tenth $tenth)))))
!(superpose ((add-atom &q (d 5)) (add-atom &q (d 0)) (add-atom &q (d 2))))
!(println! after-the-three)
:quit
"""
    done = subprocess.run([binary, "--repl", "--lang", language], input=lines, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True, timeout=120)
    said = [line for line in done.stdout.splitlines()
            if line.startswith(("(one", "after", "(three", "(tenth", "(WaitingRuleFailedV1", "(Error"))]
    said = ["zero" if "zero" in line.lower() else line for line in said]
    order = ["(one 1)", "after-the-first", "zero", "after-the-failure", "(three 1)"]
    if done.returncode == 0 and said[:5] == order and \
            sorted(said[5:-1]) == ["(tenth 2)", "(tenth 5)", "zero"] and said[-1] == "after-the-three":
        return None
    return f"FAIL: rules at the prompt in {language}, status {done.returncode}\n{done.stdout}{done.stderr}"


def refused(binary, language):
    """An answer from outside that its space refuses is an error of the turn in which it
    came.  It costs neither the session nor the other answers, and can be read once.
    The prompt's own library writes the first atom, and the rule is the second."""
    lines = """!(import! &self waiting)
!(import! &self io)
!(bind! &door (new-space))
!(whenever (transform &door (take (io:event $id $_)) (println! (came $id))))
!(io:submit (timer:after 0) &door)
!(io:sleep 1)
!(io:submit (timer:after 0) &door)
!(io:sleep 1)
!(println! (still-there (io:wait 1 0)))
!(println! (read (io:wait 1 0)))
:quit
"""
    done = subprocess.run([binary, "--repl", "--lang", language], input=lines, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True, timeout=120,
                          env=dict(os.environ, CETTA_DIAG_SPACE_WRITE_REFUSE_AT="3"))
    said = ["refused" if "DiagnosticWriteRefused" in line else line for line in done.stdout.splitlines()
            if line.startswith(("(came", "(still-there", "(read", "(WaitingRuleFailedV1"))]
    if done.returncode == 0 and said == ["refused", "(came 2)", "(still-there (io:event 1 (timer:fired 0)))",
                                         "(read (io:unknown 1))"]:
        return None
    return f"FAIL: an answer that is refused in {language}, status {done.returncode}\n{done.stdout}{done.stderr}"


def evaluated(binary, workers, text):
    """The program TEXT in PeTTa on so many WORKERS."""
    with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=os.environ.get("TMPDIR")) as program:
        program.write(text)
        program.flush()
        return subprocess.run([binary, "--lang", "petta", "--no-results", "--num-threads", str(workers), program.name],
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)


def together(binary, workers):
    """Two rules that are ready have their turns at the same time, and so has one that
    another makes ready while it runs, and so is what follows from two firings of one
    rule: here each goes on only once it has seen a sign of the other.  And one whose
    question waits for something outside does not keep those who stand behind it."""
    text = """!(import! &self waiting)
(: start (-> Atom %Undefined%))
(= (start $process) (add-atom (waiting &q) (await (transform &q () $process))))
(= (until $sign $end)
   (if (== (collapse (match &signs $sign seen)) ())
       (let $now (current-time) (if (> $now $end) (never $sign) (until $sign $end)))
       (saw $sign)))
(= (meet $mine $other)
   (let* (($a (add-atom &signs $mine)) ($now (current-time)) ($end (+ $now 60)) ($saw (until $other $end)))
     (println! $saw)))
!(length (collapse (superpose ((start (meet one two)) (start (meet two one))))))
!(println! next)
!(start (progn (start (meet late early)) (meet early late)))
!(println! next)
!(whenever (transform &pairs (read (pair $mine $other)) (meet $mine $other)))
!(progn (add-atom &pairs (pair left right)) (add-atom &pairs (pair right left)))
!(println! next)
!(import! &self io)
(= (answer $end)
   (if (== (collapse (match &signs answered yes)) ())
       (let* (($slept (io:sleep 5)) ($now (current-time))) (if (> $now $end) (never answered) (answer $end)))
       (saw answered)))
(= (ask) (let* (($now (current-time)) ($end (+ $now 60))) (answer $end)))
!(await (transform &asks (, (take (first)) (let $saw (ask))) (println! $saw)))
!(await (transform &asks (take (second)) (add-atom &signs answered)))
!(progn (add-atom &asks (first)) (add-atom &asks (second)))
"""
    done = evaluated(binary, workers, text)
    groups = [sorted(group.split("\n")) for group in done.stdout.strip("\n").split("\nnext\n")]
    if done.returncode == 0 and groups == [["(saw one)", "(saw two)"], ["(saw early)", "(saw late)"],
                                           ["(saw left)", "(saw right)"], ["(saw answered)"]]:
        return None
    return f"FAIL: rules that meet on {workers} workers, status {done.returncode}\n{done.stdout}"


def started_again(binary, workers):
    """What a try of a transaction has said about an answer counts for nothing once the
    transaction starts again or is cut off, and what it has begun is answered where it said."""
    text = """!(import! &self waiting)
!(import! &self io)
!(bind! &old (new-space))
!(bind! &new (new-space))
!(bind! &flag (new-space))
!(add-atom &flag (way there))
(= (process) (proc:request ("sleep" "60") "." (("PATH" "/usr/bin:/bin")) 600000 "/dev/null" "/dev/null"))
(= (asked) (let (io:pending $id) (io:submit (process) &old) $id))
(= (until-told) (let $slept (io:sleep 1) (until-told)))
(= (sent-on $id) (transaction (let $said (io:forward $id &new) (until-told))))
; The next try goes another way, on which nothing is sent on.
(= (one-way-or-other $id) (transaction (if (== (match &flag (way $w) $w) there) (sent-on $id) went-back)))
(= (turned) (let $slept (io:sleep 20) (transform &flag (take (way there)) (way back) &flag)))
(= (in-time $answer) (let $slept (io:sleep 20) $answer))
(= (until-begun $id) (if (== (io:status $id) (io:unknown $id)) (until-begun $id) cut-off))
; The next try names another place, and then it fails.
(= (one-place-or-other)
   (transaction (if (== (match &flag (way $w) $w) there) (let $asked (io:submit (process) &old) (until-told))
                                                         (let $asked (io:submit (process) &new) (/ 1 0)))))
(= (failed) (let (Error $what $_) (catch (one-place-or-other)) failed))
(= (comes $id $label)
   (await (choose (transform &old (take (io:event $id $_)) (println! ($label old)))
                  (transform &new (take (io:event $id $_)) (println! ($label new))))))
!(let* (($id (asked)) ($all (collapse (hyperpose ((one-way-or-other $id) (turned))))) ($said (io:signal $id 15)))
   (comes $id (msort $all)))
!(let* (($id (asked)) ($first (once (hyperpose ((sent-on $id) (in-time cut-off))))) ($said (io:signal $id 15)))
   (comes $id $first))
!(let* (($last (asked)) ($id (+ $last 1)) ($ended (io:cancel $last &old))
        ($first (once (hyperpose ((transaction (let $asked (io:submit (timer:after 0) &new) (until-told))) (until-begun $id))))))
   (comes $id ($first after-it-has-begun)))
; This is the first half of io:submit, which begins the request, without the second.
!(let* (($last (asked)) ($id (+ $last 1)) ($ended (io:cancel $last &old))
        ($first (once (hyperpose ((transaction (let $asked (__cetta_lib_io_submit (timer:after 0) &new) (until-told)))
                                  (until-begun $id))))))
   (comes $id ($first between-the-halves)))
!(transform &flag (take (way back)) (way there) &flag)
!(let* (($last (asked)) ($id (+ $last 1)) ($ended (io:cancel $last &old))
        ($all (collapse (hyperpose ((failed) (turned))))) ($said (io:signal $id 15)))
   (comes $id (msort $all)))
"""
    done = evaluated(binary, workers, text)
    # Each says so when its request has ended, and these end in any order.
    if done.returncode == 0 and set(done.stdout.splitlines()) == {
            "((1 went-back) old)", "(cut-off old)", "((cut-off after-it-has-begun) new)",
            "((cut-off between-the-halves) new)", "((1 failed) new)"}:
        return None
    return f"FAIL: transactions that start again on {workers} workers, status {done.returncode}\n{done.stdout}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    options = parser.parse_args()
    binary = str(options.binary.resolve())
    runs = []
    for language, profiles in PROFILES.items():
        for program in programs(language):
            name = name_of(program)
            workers = (1, 2, 4, 8) if language == "petta" or name.endswith("branches") else (1, 4)
            runs += [(binary, language, profile, count, program)
                     for profile in ONLY.get(name, profiles) for count in workers]
            if language == "petta":
                runs += [(binary, language, "extended", count, program, "eager") for count in (1, 4)]
    with ThreadPoolExecutor(options.jobs) as pool:
        failures = [text for text in pool.map(lambda case: run(*case), runs) if text]
        for session in (prompt, refused):
            failures += [text for text in pool.map(lambda language: session(binary, language), PROFILES) if text]
        for meeting in (together, started_again):
            failures += [text for text in pool.map(lambda count: meeting(binary, count), (2, 4, 8)) if text]
    assert not failures, "\n".join(failures[:int(os.environ.get("SHOW", 4))]) + f"\n{len(failures)} of {len(runs) + 2 * len(PROFILES) + 6} runs"
    print(f"PASS: waiting rules fire once, in order, with what they left, in {len(runs)} runs of PeTTa and HE")


if __name__ == "__main__":
    main()
