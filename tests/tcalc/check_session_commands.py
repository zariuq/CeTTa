#!/usr/bin/env python3
"""The commands of a session: what a program answers, a session answers, and what is refused changes nothing.

Each program of these tests that has questions or commands is taken apart. A session on its declarations gets the
commands one after the other, and answers what the program answers. Wrong texts between them change no answer, and a
question has the same answer again, and after any other questions. It has the same answers where nobody asks for the
steps on which they rest. Derivations with a few characters changed are wrong texts as well. The last part has terms
that are nested deeply, and terms with very many equal parts.

usage: check_session_commands.py TCALC RUNNER
where TCALC is tests/tcalc/tcalc_main.c and RUNNER tests/tcalc/tcalc_session_main.c, compiled."""
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

from ask_in_session import Answers, Question, forms as session_forms, nameless, output_widths
from check_sessions import LOGIC, commands_of, derivations

HERE = Path(__file__).resolve().parent
QUESTIONS = {"query", "derive", "form-judgment", "derive-sequent", "form-sequent", "form-term", "read-judgment", "read-sequent"}
WRONG = ["(query", "(fact d)", "(no-such-word 1)", "(query (no-such-judgment-here a))", "symbol", "", "(infer late --- (late a))",
         ")", "(query (a)) (query (a))", '"text"', "(lemma)", "(terms t)", "(terms t 0 (name))", "(line)", "(given a)"]


def forms(text):
    """The forms of a program, each with its head, None for another notation."""
    found, start, depth = [], 0, 0
    for token in re.finditer(r'"(?:[^"\\]|\\.)*"|;[^\n]*|[()]|[^\s();"]+', text, re.S):
        if token[0] == "(":
            start = start if depth else token.start()
            depth += 1
        elif token[0] == ")":
            depth -= 1
            if not depth:
                form = text[start:token.end()]
                found.append((re.match(r'\(\s*([^\s()"]*)', form)[1], form))
        elif not depth and token[0][0] != ";":
            return None
    return found


class Runner:
    def __init__(self, runner, folder):
        self.runner, self.program, self.commands = runner, Path(folder) / "program.tcalc", Path(folder) / "commands"

    def __call__(self, program, texts):
        """What a session on the program writes for these texts, and its exit status. Each text has its length before
        it, since not all of them are forms."""
        self.program.write_text(program)
        self.commands.write_bytes(b"".join(b"#%d\n%s\n" % (len(text.encode()), text.encode()) for text in texts))
        done = subprocess.run([self.runner, self.program, self.commands], capture_output=True, text=True, timeout=600)
        assert done.returncode in (0, 1, 2, 3) and not done.stderr, (done.returncode, done.stderr[-2000:], texts[-1:])
        return done.stdout, done.returncode


def without_errors(text):
    return "".join(line for line in text.splitlines(True) if not line.startswith("error: "))


def without_steps(ask, page, forms):
    """These questions have the answers and verdicts with which the program answers them when the steps are not asked for.
    With an allowance the units say which of several answers comes first, and after other questions one can need fewer.
    Then only the verdicts are the same after others, and the answers in a session that has just begun."""
    if not forms:
        return 0
    widths = output_widths(session_forms(page))
    questions, answers = [Question(form, widths) for form in forms], Answers()

    def replies(lines):
        """The answers and the verdict of each question. In which order the answers stand says nothing."""
        found, reply = [], []
        for line in lines:
            if line.startswith("(answer "):
                reply.append(nameless(line[:line.rindex(" (evidence ")] + ")"))
            elif line.startswith("(queried "):
                found.append((sorted(reply), line))
                reply = []
        return found

    def session(questions):
        asked = ask(page, [question.command for question in questions])[0].splitlines()[-len(questions):]
        return replies(line for question, said in zip(questions, asked) for line in answers.write(question, said))

    whole, said = replies(ask(page, forms)[0].splitlines()), session(questions)
    if "(first (" in page:
        assert [verdict for _, verdict in said] == [verdict for _, verdict in whole], (page, said, whole)
        said = [reply for question in questions for reply in session([question])]
    assert said == whole and len(whole) == len(forms), next((q.command, a, b) for q, a, b in zip(questions, said, whole) if a != b)
    return len(forms)


def programs(tcalc, ask):
    """The laws on every program of these tests."""
    count = {"programs": 0, "commands": 0, "questions without steps": 0, "wrong texts": 0}
    for path in sorted(HERE.rglob("*.tcalc")):
        text = path.read_text()
        found = forms(text)
        commands = [form for head, form in found or [] if head in QUESTIONS or head == "fire"]
        if not commands:
            continue
        page = "\n".join(form for head, form in found if head not in QUESTIONS and head != "fire")
        said, status = ask(page, commands)
        if "error: a session is opened on a program with judgments and without questions" in said:
            continue
        done = subprocess.run([tcalc, path], capture_output=True, text=True, timeout=600)
        if done.returncode == 2 and not done.stdout:   # a program with an error answers nothing at all
            assert status == 2, (path, said)
            continue
        assert (said, status) == (done.stdout, done.returncode), (path, status, done.returncode, said[:400], done.stdout[:400])
        count["questions without steps"] += without_steps(ask, page, [form for head, form in found if head == "query"])
        few = commands[:40]
        said = ask(page, few)[0]
        mixed = [text for i, one in enumerate(few) for text in (WRONG[i % len(WRONG)], one + " " + one, one)]
        got = ask(page, mixed)[0]
        assert without_errors(got) == said and got.count("error: ") >= 2 * len(few), (path, got[:400], said[:400])
        if not any(form.startswith("(fire") for form in few):
            opening = ask(page, [])[0]   # what it says about its lemmas
            each = [ask(page, [one])[0][len(opening):] for one in few]
            assert ask(page, [one for one in few for _ in range(2)])[0] == opening + "".join(2 * one for one in each), path
            assert ask(page, few[::-1])[0] == opening + "".join(each[::-1]), path
        count["programs"] += 1
        count["commands"] += len(commands)
        count["wrong texts"] += 2 * len(few)
    return count


def changed_texts(ask, seeds):
    """Texts of derivations with a few characters changed, between the right ones."""
    rng, count = random.Random(1), 0
    for seed in range(seeds):
        commands = [text for _, text in commands_of(derivations(seed)[0])]
        mixed, right = [], []
        for text in commands:
            theirs = re.sub(r"^\(terms t ", "(terms theirs ", re.sub(r"^\(lemma ", "(lemma theirs-", text))
            for _ in range(rng.randrange(1, 4)):
                at = rng.randrange(len(theirs))
                theirs = theirs[:at] + rng.choice(["", "(", ")", " ", '"', ";", "@", "1", "99999999999", "\\", "\x01", theirs[at] * 2]) + theirs[at + 1:]
            right += [False, True]
            mixed += [theirs, text]
        # a text that is no form at all, or two of them, has one answer like any other
        said = ask(LOGIC, mixed)[0].splitlines()
        assert len(said) == len(mixed), (seed, len(said), len(mixed))
        assert [line for line, own in zip(said, right) if own] == ask(LOGIC, commands)[0].splitlines(), seed
        count += len(commands)
    return {"changed texts": count}


def large_terms(ask):
    """A statement about the name @0 that is nested deeply, and one in which every part stands twice in the next. It is
    said for all values of the name and cited at some of them, each time beside a statement with another part far below."""
    program = LOGIC.replace("(budget 1000000)", "(budget 100000000)")
    for what, levels, step, end in (("deep", 100000, '(app "@tuple" "s" {0})', '(app "@tuple" "p" {0})'),
                                    ("equal parts", 64, '(app "@tuple" "imp" {0} {0})', '(app "@tuple" "imp" {0} {0})')):
        def table(name, leaf):
            """1 is the leaf and 2 what the first step begins with. The last entry is the statement."""
            first = '(app "@tuple" "p" 1)' if what == "equal parts" else '(app "@tuple" "s" 1)'
            return f"(terms {name} 1 {leaf} {first} " + " ".join(step.format(k) for k in range(2, levels + 1)) + f" {end.format(levels + 1)})"

        last = levels + 2
        at = f'(context (binding 1 {last + 1}))'
        cited = "(derivation (terms {0}) (inference (sequent 0 (arguments {1}) (context)) (line every {2})))"
        expected = [
            (table("named", "(name 0)"), f"(terms named {last + 1})"),
            (table("right", '(app "@tuple" "a")'), f"(terms right {last + 1})"),
            (table("other", '(app "@tuple" "s" (app "@tuple" "a"))'), f"(terms other {last + 1})"),
            (f'(terms named {last + 1} (app "@tuple" "P") (abstract 1 {last}) (app "@tuple" "all" {last + 2}))', f"(terms named {last + 4})"),
            (f'(given every (sequent (context (binding @0 ("P"))) (ok (of named {last}))))', "(given every)"),
            # at a value, and at another one than the statement has
            (f"(proof (ok (of right {last})) {cited.format('right', last, 1)})", "(proof checked)"),
            (f"(proof (ok (of other {last})) {cited.format('other', last, 1)})", "(proof checked)"),
            (f"(proof (ok (of other {last})) {cited.format('other', last, '(of right 1)')})", "(proof invalid)"),
            (f"(proof (ok (of right {last})) {cited.format('other', last, 1)})", "(proof invalid)"),
            # at the name itself, and below the name
            (f"(lemma again (derivation (terms named) (inference (sequent 0 (arguments {last}) {at}) (line every 1))))", "(lemma again checked)"),
            (f"(lemma below (derivation (terms named) (inference (sequent 0 (arguments {last}) {at}) (line every (app \"@tuple\" \"s\" 1)))))",
             "(lemma below invalid)"),
            (f"(proof (ok (of named {last + 3})) (derivation (terms named) (inference (sequent 0 (arguments {last}) {at}) (line every 1))"
             f" (inference (sequent 0 (arguments {last + 3}) (context)) 5 (fresh 0 1) (parents 1))))", "(proof checked)"),
            # the statement at a value, made from the abstraction
            (f"(terms right {last + 1} (at (of named {last + 2}) 1) (at (of named {last + 2}) (of other 1)))", f"(terms right {last + 3})"),
            (f"(proof (ok (of right {last + 1})) {cited.format('right', last, 1)})", "(proof checked)"),
            (f"(proof (ok (of right {last + 2})) {cited.format('right', last, 1)})", "(proof invalid)"),
            (f"(proof (ok (of right {last + 2})) {cited.format('other', last, 1)})", "(proof checked)"),
            (f"(ask found (ok (of right {last})))", "(asked answered (terms found 1))"),
        ]
        if what == "deep":
            text = '(app "@tuple" "p" ' + '(app "@tuple" "s" ' * levels + '(app "@tuple" "a")' + ")" * (levels + 1)
            expected += [(f"(terms place 1 {text})", "(terms place 2)"),
                         (f"(proof (ok (of place 1)) {cited.format('right', last, 1)})", "(proof checked)"),
                         (f"(proof (ok (of place 1)) {cited.format('other', last, 1)})", "(proof invalid)"),
                         ("(" * 1000000, "error: 1:1000000: this list is never closed"),
                         ("(" * 1000000 + ")" * 1000000, "error: 1:1: expected a question or a command"),
                         ("(line nobody)", "(line nobody none)")]
        said = ask(program, [text for text, _ in expected])[0].splitlines()
        assert len(said) == len(expected), (what, len(said), len(expected))
        for (text, right), got in zip(expected, said):
            assert got == right, (what, text[:150], got[:300], right)
    return {"large terms": 2}


def unread_atoms(ask):
    """An atom with an unknown is not read, and what stands behind it is not either. However often a question comes, it is
    not answered then, and nothing is taken to be absent."""
    program = """(budget 10000) (step one)
(mode marked (in $x) (out)) (infer marked (read (mark $x)) --- (marked $x))
(mode lacks (in $x) (out)) (infer lacks (absent (marked $x)) --- (lacks $x))
(admit put (read (put $x)) --- (mark $x))
(mark ("a")) %s (mark ("b"))
"""
    proof = '(proof (lacks ("b")) (derivation (inference (sequent 1 (arguments ("b")) (arguments) (context)) 1)))'
    commands = ['(ask t (marked ("a")))', '(ask t (marked ("b")))', '(ask t (lacks ("b")))', proof, '(query lacks ("b"))',
                '(ask-command t (put ("c")))'] * 2
    for atom in ("(mark $x)", '(mark ("s" $x))', "$x"):
        said = ask(program % atom, commands)[0].splitlines()
        expected = "error: could not read the entry store as closed terms"
        assert said == ["(proof undecided)" if command == proof else expected for command in commands], (atom, said)
    said = ask(program % "", commands[:4])[0].splitlines()
    assert [line.rstrip(")").split(" (terms")[0] for line in said] == ["(asked answered", "(asked answered", "(asked refused", "(proof invalid"], said
    return {"stores with an atom that is not read": 3}


def open_answers(ask):
    program = """(step one)
(result-sort "a" "T") (result-sort "b" "T")
(object-signature)
(mode pair (in $v) (out $w) (sorts "T" "T"))
(infer Pair (($x "T")) --- (pair $x $x))
(mode edge (in $v) (out $w) (sorts "T" "T"))
(infer Edge --- (edge ("a") ("b")))
"""
    questions = ['(pair $x)', '(pair $x $x)', '(edge $x)', '(edge $x $x)', '(edge $x ("b"))']
    ordinary = ['(ask t (edge ("a")))', '(ask t (pair ("a")))', '(ask t (edge ("b")))']
    output, status = ask(program, [f"(ask t {q})" for q in questions] + ordinary)
    assert status == 0, output
    known = '(asked answered (terms t 1) (open (arguments ("b")) (instance ($x ("a")))))'
    general = '(asked answered (terms t 1) (open (arguments @0) (instance ($x @0)) (context (binding @0 "T"))))'
    assert output.splitlines()[:5] == [general, general, known, '(asked refused (terms t 1))', known], output
    # No answer-local name or component has been published in t.
    assert output.splitlines()[5:] == ask(program, ordinary)[0].splitlines()
    return {"questions with unknowns followed by closed calls": len(questions)}


def main():
    tcalc, runner = sys.argv[1:3]
    with tempfile.TemporaryDirectory() as folder:
        ask = Runner(runner, folder)
        count = {**programs(tcalc, ask), **changed_texts(ask, 6), **large_terms(ask), **unread_atoms(ask),
                 **open_answers(ask)}
    print("PASS: the commands of a session: " + ", ".join(f"{n} {what}" for what, n in count.items()))


if __name__ == "__main__":
    main()
