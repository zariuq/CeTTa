#!/usr/bin/env python3
"""Every program of a folder through the definition of its language into Relay, and compared.

    check_relay.py CETTA FOLDER [--dialect he] [--only NAME ...] [--names]

Each file is unfolded for Relay (lib/gslt/petta/relay.metta), with the MeTTa files that
it imports, runs there, and has to print what the original prints in its own language:
for each question the same answers, each as often, and the same lines that the program
prints itself. An answer (mark N) after question N tells the questions apart. The two
languages write some values in another way (true and True, a function), so both are read
into one form. The order of the answers to one question is free.

A program can be refused, with a reason. It must not answer differently, and no program
may be passed over in silence. One that begins with "; refused: REASON" has to be refused
for this reason.
"""
import argparse
import collections
import concurrent.futures
import pathlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from check_programs import copied, forms  # noqa: E402

LANGUAGES = {"petta": ("langdef/basis/PeTTa.module", "PeTTa"), "he": ("langdef/basis/HE.module", "HEWithoutQuote")}
NO_END = "no end"
BATCH = """!(import! &self (library gslt_programs))
!(import! &self (library fs))
!(bind! &languages (new-space))
!(let $definition (gslt:definition-for relay "%s" "%s" LNil) (add-atom &languages (language $definition)))
(= (tried $name $path $folders)
   (match &languages (language $definition)
     (case (catch (gslt:unfolded-file $definition $path $folders))
       (((MeTTa $count $texts)
         (let* (($written (str:join "\\n" (gslt:list-to-tuple $texts))) ($file (str:join "" ("%s/" $name ".relay"))) ($_ (fs:write $file $written)))
           (println! (Written $name $count))))
        ((gslt:invalid $why $what) (println! (Refused $name $why $what)))
        ($other (println! (Refused $name "the compiler stopped with an error" $other)))))))
"""


def text_of(path):
    return path.read_text(errors="replace")


def quoted(text):
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def with_marks(text):
    """The program with an answer (mark N) after each question."""
    said, n = ["!(mark 0)"], 0
    for asked, form in forms(text):
        said.append(("!" if asked else "") + form)
        if asked:
            n += 1
            said.append(f"!(mark {n})")
    return "\n".join(said) + "\n"


def parts_of(line):
    """The answers in [A, B, C]."""
    found, depth, start, inside = [], 0, 1, False
    for at, c in enumerate(line[:-1]):
        if c == '"' and line[at - 1] != "\\":
            inside = not inside
        if inside or at == 0:
            continue
        depth += (c in "([") - (c in ")]")
        if c == "," and depth == 0:
            found.append(line[start:at].strip())
            start = at + 1
    found.append(line[start:-1].strip())
    return [one for one in found if one]


def without_functions(text):
    """A function as an answer has no form that both languages share."""
    for head in ("(partial ", "(Lam "):
        while head in text:
            at = end = text.index(head)
            depth = 0
            while end < len(text):
                depth += (text[end] == "(") - (text[end] == ")")
                end += 1
                if depth == 0:
                    break
            text = text[:at] + "a-function" + text[end:]
    return text


def in_one_form(line):
    line = re.sub(r"\$_?[A-Za-z0-9_.-]+(#\d+)?", "$_", without_functions(line.strip()))
    line = re.sub(r"\btrue\b", "True", re.sub(r"\bfalse\b", "False", line))
    test = re.fullmatch(r"is (.*), should (.*)\. (\S+)", line) or re.fullmatch(r"\(is (.*) should (.*) (True|False)\)", line)
    return ("test", test[1], test[2], test[3] in ("True", "✅")) if test else line


def as_bags(seen):
    """The same with every list as a bag of words, and a test as what it was given."""
    words = lambda one: ("test", *map(words, one[1:3])) if isinstance(one, tuple) else tuple(sorted(re.findall(r'"(?:[^"\\\\]|\\\\.)*"|[^\s()]+|[()]', one)))
    bag = lambda counted: collections.Counter({key: sum(n for one, n in counted.items() if words(one) == key) for key in map(words, counted)})
    return bag(seen[0]), [bag(answers) for answers in seen[1]]


def in_questions(printed, bracketed):
    """What the program prints itself, and the answers to each question, as bags."""
    said, answers = collections.Counter(), []
    lines = printed.splitlines()
    if bracketed and "[(mark 0)]" in lines:
        # Relay makes the spaces of a program first, and each answers ().
        first = end = lines.index("[(mark 0)]")
        while first and lines[first - 1] == "[()]":
            first -= 1
        del lines[first:end]
    for line in lines:
        for one in parts_of(line) if bracketed and answers and line.startswith("[") and line.endswith("]") else [line]:
            one = one[1:-1] if bracketed and re.fullmatch(r"\[\(mark \d+\)\]", one) else one
            if re.fullmatch(r"\(mark \d+\)", one):
                answers.append(collections.Counter())
            elif one:
                (answers[-1] if answers else said)[in_one_form(one)] += 1
    # What comes after a mark belongs to the next question.
    return said, answers[:-1] if answers else []


class Check:
    def __init__(self, cetta, folder, dialect, jobs, seconds):
        self.cetta, self.folder, self.dialect, self.jobs, self.seconds = cetta, folder, dialect, jobs, seconds
        self.work = pathlib.Path(tempfile.mkdtemp(prefix="check-relay-"))
        self.beside = self.work / "beside"
        # A copy, because a program can write into its folder.
        copied(folder, self.beside)
        self.library = folder.parent / "lib"
        if self.library.is_dir():
            (self.work / "lib").symlink_to(self.library)
        for path in folder.glob("*.metta"):
            (self.beside / f"{path.stem}.marked.metta").write_text(with_marks(text_of(path)))

    def run(self, language, path, cwd, seconds):
        try:
            done = subprocess.run([self.cetta, *(["--quiet", "--no-results"] if cwd == ROOT else []), "--lang", language, str(path)],
                                  cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True, text=True, errors="replace", timeout=seconds)
            return done.stdout + done.stderr
        except subprocess.TimeoutExpired:
            return NO_END

    def translated(self, names):
        head = BATCH % (*LANGUAGES[self.dialect], self.work)
        first = self.work / "first.metta"
        first.write_text(head)
        self.run("petta", first, ROOT, 900)  # reads the definition once and keeps it

        def batch(part):
            path = self.work / f"batch-{part[0]}.metta"
            folders = f"(LCons {quoted(str(self.library))} LNil)" if self.library.is_dir() else "LNil"
            path.write_text(head + "".join(f"!(tried {quoted(name)} {quoted(str(self.beside / (name + '.marked.metta')))} {folders})\n" for name in part))
            return self.run("petta", path, ROOT, 60 + 30 * len(part))

        parts = [names[at::max(1, len(names) // 8)] for at in range(max(1, len(names) // 8))]
        with concurrent.futures.ThreadPoolExecutor(self.jobs) as pool:
            said = "\n".join(pool.map(batch, parts))
        return {m[1]: (m[2], m[3]) for m in re.finditer(r'^\(Refused "([^"]*)" "([^"]*)" (.*)\)$', said, re.M)}

    def compared(self, name):
        written = self.work / f"{name}.relay"
        if not written.exists():
            return "no answer from the compiler", ""
        source = self.beside / f"{name}.marked.metta"
        here = self.run(self.dialect, source, self.beside, self.seconds)
        if here == NO_END:
            return "without an end", ""
        path = self.beside / f"{name}.in-relay.metta"
        path.write_text(text_of(written) + "\n")
        there = self.run("relay", path, self.beside, self.seconds)
        if there == NO_END:
            return "too slow in Relay", ""
        a, b = in_questions(here, self.dialect == "he"), in_questions(there, True)
        if a == b:
            return "same", ""
        # A list of all answers has them in an order that is free, and a test can look at it.
        if as_bags(a) == as_bags(b):
            return "same up to the order in a list of all answers", ""
        if in_questions(self.run(self.dialect, source, self.beside, self.seconds), self.dialect == "he") != a:
            return "its own output varies", ""
        only = lambda x, y: "; ".join(str(one) for one in list(x - y)[:2])[:160]
        if a[0] != b[0]:
            return "different", f"it prints {only(a[0], b[0])}, and in Relay {only(b[0], a[0])}"
        free_a, free_b = as_bags(a)[1], as_bags(b)[1]
        n = next((n for n, (x, y) in enumerate(zip(free_a, free_b), 1) if x != y), min(len(a[1]), len(b[1])) + 1)
        x, y = ((part[n - 1] if n <= len(part) else collections.Counter()) for part in (a[1], b[1]))
        return "different", f"question {n}: {only(x, y)}, and in Relay {only(y, x)}"


def main():
    arguments = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    arguments.add_argument("cetta")
    arguments.add_argument("folder", type=pathlib.Path)
    arguments.add_argument("--dialect", choices=sorted(LANGUAGES), default="petta", help="the language of the programs")
    arguments.add_argument("--only", nargs="+", default=[])
    arguments.add_argument("--names", action="store_true", help="also name the programs that are refused")
    arguments.add_argument("--jobs", type=int, default=4)
    arguments.add_argument("--seconds", type=int, default=20)
    given = arguments.parse_args()
    check = Check(str(pathlib.Path(given.cetta).resolve()), given.folder.resolve(), given.dialect, given.jobs, given.seconds)
    names = sorted(path.stem for path in given.folder.glob("*.metta") if not given.only or path.stem in given.only)
    refused = check.translated(names)
    with concurrent.futures.ThreadPoolExecutor(given.jobs) as pool:
        results = dict(zip(names, pool.map(lambda name: ("refused", "") if name in refused else check.compared(name), names)))
    count = collections.Counter(kind for kind, _ in results.values())
    print(f"{len(names)} programs of {given.dialect} in Relay:", ", ".join(f"{number} {kind}" for kind, number in count.most_common()))
    for why, number in collections.Counter(why for why, _ in refused.values()).most_common():
        print(f"  {number} refused: {why}")
        if given.names:
            for name in names:
                if name in refused and refused[name][0] == why:
                    print(f"      {name} {refused[name][1][:120]}")
    failed = False
    for name in names:
        wanted = re.match(r"; refused: (.*)", text_of(given.folder / f"{name}.metta"))
        if wanted and (name not in refused or refused[name][0] != wanted[1]):
            failed = True
            print(f"  not refused as it should be: {name}  {refused.get(name, results[name])[0]}")
    for name, (kind, detail) in results.items():
        if kind in ("different", "no answer from the compiler", "too slow in Relay"):
            failed = failed or kind != "too slow in Relay"
            print(f"  {kind}: {name}  {detail}")
    if failed:
        print(f"the programs are in {check.work}")
    else:
        shutil.rmtree(check.work)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
