#!/usr/bin/env python3
"""The definition of PeTTa beside the engine.

    check_petta_definition.py CETTA WORK [--jobs N] [--generated N] [--every-clause] [PROGRAM ...]

Compiles langdef/definitions/ho/PeTTa.module, gives its program the prelude and
the atoms of each PROGRAM (without one, those of tests/definitions/petta and of
tests/definitions/beyond, which only this definition states), and compares with
`cetta --lang petta --run-observation`, query by query: the answers up to the names
of their variables and their order, the text that is printed, and whether the query
ends in an error.  Of the programs under a folder `open`, whose meaning a definition
may leave open, one can have no run at all.  The derivation of each program
is replayed, if it is no longer than --longest steps.  --generated takes programs
from lib/definition_programs.metta; --every-clause takes one clause away at a time
and asks that a program notices.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
PAGE = ROOT / "langdef/definitions/ho/PeTTa.module"
PRELUDE = PAGE.with_name("PeTTa.prelude.metta")
PROGRAMS = [ROOT / "tests/definitions" / folder for folder in ("petta", "beyond", "beyond/open", "open/petta")]
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+')


def trees(text):
    stack = [[]]
    for token in TOKEN.findall(text):
        if token == "(":
            stack.append([])
        elif token == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(token)
    return stack[0]


def call(command, limit, **options):
    return subprocess.run(command, capture_output=True, text=True, cwd=ROOT, timeout=limit, **options)


# ── The definition as a program of the calculus ──────────────────────────────

def compiled(cetta, work):
    out = work / "petta.tcalc"
    source = work / "compile.metta"
    source.write_text(f'''!(import! &self "{ROOT}/lib/tcalc_gslt_transform.metta")
!(import! &self (library fs))
!(case (gslt:compile-transform "{PAGE}" "Language" LNil)
  (((Compiled $rules $frames $text) (fs:write "{out}" $text))
   ($refused (println! $refused))))
''')
    out.unlink(missing_ok=True)
    ran = call([cetta, "--quiet", "--lang", "petta", "--profile", "extended", source], 1200)
    if not out.exists():
        sys.exit(f"FAIL: the definition does not compile: {ran.stdout[-2000:]}{ran.stderr[-1000:]}")
    return out.read_text()


# ── Programs as terms ────────────────────────────────────────────────────────

class NoSuchAtom(Exception):
    pass


class Writer:
    """Atoms as terms.  A word that the definition does not name is a constant of its own."""

    def __init__(self, known):
        self.known, self.new = known, set()

    def name(self, text):
        if text in self.known:
            return f'("{text}")'
        code = "'" + text.encode("utf-8").hex()
        self.new.add(code)
        return f'("{code}")'

    @staticmethod
    def number(value):
        def digits(n):
            return '("Zero")' if n == 0 else f'("{"Odd" if n & 1 else "Even"}" {digits(n >> 1)})'
        if value == 0:
            return '("zZero")'
        return f'("{"zPos" if value > 0 else "zNeg"}" {digits(abs(value))})'

    def atom(self, tree, names):
        head = tree[0] if tree else None
        if head == "sym":
            return f'("Basic" ("Word" {self.name(json.loads(tree[1]))}))'
        if head == "gnd":
            text = json.loads(tree[1])
            if not re.fullmatch(r"-?[0-9]+", text):
                raise NoSuchAtom(text)
            return f'("Basic" ("Numeral" {self.number(int(text))}))'
        if head == "str":
            return f'("Basic" ("Text" {self.name("text " + json.loads(tree[1]))}))'
        if head == "var":
            return names.setdefault((tree[1], tree[2]), f"v{len(names)}")
        term = '("Basic" ("Nil"))'
        for part in reversed([self.atom(part, names) for part in tree]):
            term = f'("Cons" {part} {term})'
        return term

    def entry(self, tree):
        names = {}
        term = f'("One" {self.atom(tree, names)})'
        for name in reversed(list(names.values())):
            term = f'("Any" ({name}. {term}))'
        return term


def atoms_of(cetta, path):
    ran = call([cetta, "--lang", "petta", "--print-syntax", "atoms", path], 60)
    if ran.returncode:
        raise RuntimeError(ran.stderr[-300:])
    return trees(ran.stdout)


def question(cetta, program, prelude, path):
    writer = Writer(set(re.findall(r'\(result-sort "([^"]+)" "Name"\)', program)))
    world = '("Void")'
    for tree in prelude:
        world = f'("Holds" {world} ("Word" ("&prelude")) {writer.entry(tree)})'
    forms = '("Done")'
    for tree in reversed(atoms_of(cetta, path)):
        asks = bool(tree) and tree[0] == "run"
        forms = f'("{"Query" if asks else "Fact"}" {writer.entry(tree[1] if asks else tree)} {forms})'
    names = "".join(f'(result-sort "{name}" "Name")\n' for name in sorted(writer.new))
    return names + program + "\n", f'(derive runs {world} ("Do" {forms}) (shared))\n'


# ── What a derivation says ───────────────────────────────────────────────────

def conclusion(derivation, root):
    parts = trees(derivation)[0]
    terms, memo = parts[1][1:], {}

    def full(index):
        if index not in memo:
            entry = terms[index - 1]
            if isinstance(entry, str):
                memo[index] = (entry.strip('"'),)
            elif entry[0] == "app":
                fields = tuple(full(int(field)) for field in entry[2:])
                memo[index] = (fields[0][0], *fields[1:]) if entry[1] == '"@tuple"' else (entry[1].strip('"'), *fields)
            elif entry[0] == "lam":
                memo[index] = ("lam", full(int(entry[1])))
            else:
                memo[index] = tuple(entry)
        return memo[index]

    steps = [part for part in parts[2:] if part[0] in ("inference", "computed")]
    return full(int(steps[root - 1][1][3]))[1:]


def value_of(number):
    def digits(term):
        value, weight = 0, 1
        while term[0] != "Zero":
            value += weight * (term[0] == "Odd")
            term, weight = term[1], 2 * weight
        return value
    return 0 if number[0] == "zZero" else digits(number[1]) * (1 if number[0] == "zPos" else -1)


def word_of(name):
    return bytes.fromhex(name[1:]).decode("utf-8") if name.startswith("'") else name


def tokens(term, names, bound):
    """An atom as the engine observes it; variables are numbered as they come."""
    kind = term[0]
    if kind == "bound":
        return [("variable", names.setdefault(bound[-1 - int(term[1])], len(names)))]
    if kind == "Basic":
        basic = term[1]
        if basic[0] == "Nil":
            return [("expression", 0)]
        if basic[0] == "Numeral":
            return [("integer", str(value_of(basic[1])))]
        if basic[0] == "Space":
            return [("space", value_of(basic[1]))]
        text = word_of(basic[1][0])
        return [("string", text[5:])] if basic[0] == "Text" else [("symbol", text)]
    if term[0] == "Partial":
        return [("expression", 3), ("internal-tag", 10)] + tokens(term[1], names, bound) + tokens(term[2], names, bound)
    items = []
    while term[0] == "Cons":
        items.append(tokens(term[1], names, bound))
        term = term[2]
    if term == ("Basic", ("Nil",)):
        return [("expression", len(items))] + sum(items, [])
    # A list without an end: each atom is put before what follows.
    rest = tokens(term, names, bound)
    for item in reversed(items):
        rest = [("expression", 3), ("internal-tag", 5)] + item + rest
    return rest


def opened(entry):
    bound = []
    while entry[0] == "Any":
        bound.append(len(bound))
        entry = entry[1][1]
    return entry[1], bound


def members(term):
    while term[0] == "Cons":
        yield term[1]
        term = term[2]


def shown(parts):
    """The text of an atom."""
    kind, value = parts.pop(0)
    if kind == "expression":
        return "(" + " ".join(shown(parts) for _ in range(value)) + ")"
    if kind == "string":
        return json.dumps(value, ensure_ascii=False)
    tag = {5: "cons", 10: "partial"}
    return {"variable": f"$V{value}", "space": f"&space({value})", "internal-tag": tag.get(value)}.get(kind, value)


def printed(term, bound):
    if term[0] == "Cons" and term[1] == ("Basic", ("Word", ("test!",))):
        given, expected, same = list(members(term))[1:]
        mark = "✅" if same == ("Basic", ("Word", ("true",))) else "❌"
        return f"is {shown(tokens(given, {}, bound))}, should {shown(tokens(expected, {}, bound))}. {mark} \n"
    return shown(tokens(term, {}, bound)) + "\n"


def blind(parts):
    """A space is observed as a space, and not by its number."""
    return tuple(("space", "") if kind == "space" else (kind, value) for kind, value in parts)


NO_RUN = "(queried runs refused)"


def by_definition(cetta, text, asked, budget):
    ran = call([cetta, "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"], 600, input=text + asked)
    lines = ran.stdout.splitlines()
    if not lines or lines[-1] != "(queried runs answered)":
        return None, (lines[-1] if lines else "no answer") + ran.stderr[-200:]
    root = int(re.match(r"\(answer runs \(root (\d+)\)\)", lines[0])[1])
    derivations = [line for line in lines if line.startswith("(derivation ")]
    if len(derivations) != 1:
        return None, f"{len(derivations)} results of one run"
    world, end = conclusion(derivations[0], root)
    log = []
    while world[0] == "Holds":
        log.append((word_of(world[2][1][0]) if world[2][0] == "Word" else "", world[3]))
        world = world[1]
    queries, output = [], ""
    for space, entry in reversed(log):
        term, bound = opened(entry)
        if space == "&out":
            output += printed(term, bound)
        elif space == "&answers":
            queries.append((True, Counter(blind(tokens(answer, {}, bound)) for answer in members(term)), output))
            output = ""
    if end[0] == "Stop":
        queries.append((False, Counter(), output))
    return queries, derivations[0]


# ── What the engine does ─────────────────────────────────────────────────────

def by_engine(cetta, path, log):
    call([cetta, "--lang", "petta", "--run-observation", log, path], 60)
    queries, answers, output = [], Counter(), b""
    for line in log.read_text().splitlines():
        event = json.loads(line)
        if event["event"] == "begin":
            answers, output = Counter(), b""
        elif event["event"] == "effect":
            output += bytes.fromhex(event["bytes"])
        elif event["event"] == "answer":
            names, parts = {}, []
            for kind, value in event["value"]:
                if kind in ("symbol", "string"):
                    value = bytes.fromhex(value).decode("utf-8")
                elif kind == "big-integer":
                    kind, value = "integer", bytes.fromhex(value).decode("ascii")
                elif kind == "variable":
                    value = names.setdefault(value, len(names))
                elif kind in ("space", "unobserved-grounded"):
                    kind, value = "space", ""
                parts.append((kind, value))
            answers[tuple(parts)] += 1
        elif event["event"] == "end":
            fine = event["stop"] == 0
            queries.append((fine, answers if fine else Counter(), output.decode("utf-8")))
    return queries


def compared(cetta, program, prelude, path, work, budget, longest):
    try:
        text, asked = question(cetta, program, prelude, path)
        said, proof = by_definition(cetta, text, asked, budget)
    except NoSuchAtom as atom:
        said, proof = None, f"{NO_RUN}: it has no {atom}"
    if said is None and "open" in path.parts and proof.startswith(NO_RUN):
        return ""
    if said is None:
        return f"the definition: {proof}"
    seen = by_engine(cetta, path, work / f"{path.stem}.jsonl")
    if len(said) != len(seen):
        return f"{len(said)} queries by the definition, {len(seen)} by the engine"
    for number, (ours, theirs) in enumerate(zip(said, seen), 1):
        if ours != theirs:
            return f"query {number}: the definition {ours}, the engine {theirs}"
    if proof.count("(inference ") <= longest:
        ran = call([cetta, "--lang", "tcalc", "--profile", f"budget={1000 * budget}", "/dev/stdin"], 600,
                   input=text + f"(read-judgment {proof})\n")
        if ran.stdout.count("(judgment-proof checked ") != 1:
            return f"its derivation is not accepted: {ran.stdout[:300]}{ran.stderr[-200:]}"
    return ""


def generated(cetta, work, count):
    source = work / "generate.metta"
    source.write_text(f'''!(import! &self (library fs))
!(import! &self "{ROOT}/lib/definition_programs.metta")
!(import! &self "{ROOT}/langdef/definitions/PeTTa.forms.metta")
(= (each $n) (if (== $n 0) done (let* (($name (format-args "{work}/generated-{{}}.metta" ($n)))
   ($_ (fs:write $name (programs:text (petta:forms) $n 4)))) (each (- $n 1)))))
!(each {count})
''')
    ran = call([cetta, "--quiet", "--lang", "petta", "--profile", "extended", source], 300)
    paths = [work / f"generated-{n}.metta" for n in range(1, count + 1)]
    if not all(path.exists() for path in paths):
        sys.exit(f"FAIL: no generated programs: {ran.stdout[-500:]}{ran.stderr[-500:]}")
    return paths


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("cetta")
    parser.add_argument("work", type=Path)
    parser.add_argument("programs", nargs="*", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--budget", type=int, default=60000000)
    parser.add_argument("--longest", type=int, default=100000)
    parser.add_argument("--generated", type=int, default=0)
    parser.add_argument("--every-clause", action="store_true")
    options = parser.parse_args()
    cetta, work = str(Path(options.cetta).resolve()), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    program = compiled(cetta, work)
    prelude = atoms_of(cetta, PRELUDE)
    paths = [path.resolve() for path in options.programs] or [
        path for folder in PROGRAMS for path in sorted(folder.glob("*.metta"))]
    if options.generated:
        paths += generated(cetta, work, options.generated)
    failed = 0
    with ThreadPoolExecutor(options.jobs) as pool:
        def one(path):
            return compared(cetta, program, prelude, path, work, options.budget, options.longest)
        for path, fault in zip(paths, pool.map(one, paths)):
            if fault:
                failed += 1
                print(f"FAIL {path.name}: {fault}"[:1500])
        if options.every_clause and not failed:
            lines = program.split("\n")
            own = lines.index(next(line for line in lines if line.startswith("(infer EndRuns ")))
            places = [n for n, line in enumerate(lines) if n >= own and line.startswith("(infer ")]
            # What takes long says nothing within the allowance of this part.
            few = options.budget // 10
            paths = [path for path, fault in zip(paths, pool.map(
                lambda path: compared(cetta, program, prelude, path, work, few, 0), paths)) if not fault]

            def without(place):
                rest = "\n".join(lines[:place] + lines[place + 1:])
                return any(compared(cetta, rest, prelude, path, work / f"without-{place}", few, 0) for path in paths)
            for place in places:
                (work / f"without-{place}").mkdir(exist_ok=True)
            for place, noticed in zip(places, pool.map(without, places)):
                if not noticed:
                    failed += 1
                    print(f"FAIL: nothing notices that {lines[place].split()[1]} is gone")
            print(f"{len(places)} clauses, one gone at a time")
    if failed:
        sys.exit(f"FAIL: {failed} differences")
    print(f"PASS: {len(paths)} programs answer, print and end by the definition as in the engine")


if __name__ == "__main__":
    main()
