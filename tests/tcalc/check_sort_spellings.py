#!/usr/bin/env python3
"""A sort without arguments has two spellings, "S" and ("S"), and one meaning.

Every way by which a sort enters the calculus has a program in
sort_spellings.txt. Its answers, and the verdict on each proof that it
returns, are the same whatever spelling each place uses. An index of a
declared family is a term, so there the two spellings remain different.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess

from guest_derivations import display, forms


PROLOGUE = "(budget 200000)\n(step one)\n(native-binder lam)\n"
UNIVERSE = """(result-sort "S" "Sort")
(result-sort "T" "Sort")
(result-sort Arrow "Sort")
(congruence Arrow 0 "Sort")
(congruence Arrow 1 "Sort")
(result-sort HashBag "Sort")
(congruence HashBag 0 "Sort")
"""
PLACE = re.compile(r"<([ST])>")
NAME, APPLIED = 0, 1


def programs(path):
    """The title, the heads of the answers, the profile, whether names can be bare, and the text."""
    for block in path.read_text().split("\n== ")[1:]:
        title, text = block.split("\n", 1)
        name, heads = title.split(": ")
        profile, bare = (), True
        while not text.startswith("("):
            line, text = text.split("\n", 1)
            if line == "quoted names only":
                bare = False
            else:
                profile = ("--profile", line.removeprefix("profile "))
        yield name, heads.split("; "), profile, bare, PROLOGUE + text.replace("(universe)\n", UNIVERSE).strip()


def spelled(text, choice, quoted):
    """The program with its places written as the choice says, all names quoted or bare."""
    places = iter(choice)
    text = PLACE.sub(lambda place: ('"%s"', '("%s")')[next(places)] % place[1], text)
    return text if quoted else re.sub(r'"([ST])"', r"\1", text)


def applied(receipt):
    """The receipt with every name of a sort, but no term, spelled as an application."""
    return re.sub(r'\("[ST]"\)|"[ST]"', lambda name: name[0] if name[0][0] == "(" else f"({name[0]})", receipt)


def choices(count):
    """All places alike, and each place alone different from all others."""
    alike = [(NAME,) * count, (APPLIED,) * count]
    single = [tuple(int((i == j) == bool(one)) for i in range(count)) for j in range(count) for one in (0, 1)]
    return list(dict.fromkeys(alike + single))


def answers(binary, profile, program):
    done = subprocess.run([binary, "--lang", "tcalc", *profile, "/dev/stdin"], input=program,
                          text=True, capture_output=True, timeout=600)
    return done.stdout.splitlines() or [done.stderr]


def meaning(lines):
    """What is answered, without the count of the work."""
    return re.sub(r"\(work \d+\)", "(work)", "\n".join(lines))


def answered(lines, heads):
    found = iter(lines)
    return all(any(line.startswith(f"({head}") for line in found) for head in heads)


def receipts(lines, question):
    """Every proof among the answers as a question, with the head of its verdict."""
    [*_, tree] = forms(question)
    for line in lines:
        if line.startswith("(derivation ") and tree[0] == "derive-sequent":
            yield f"(read-sequent {display(tree[1])} {line})", "sequent-proof checked"
        elif line.startswith("(derivation "):
            yield f"(read-judgment {line})", "judgment-proof checked"
        elif line.startswith("(edge (compatible "):
            yield f"(check-proof {line.removeprefix('(edge ')[:-1]})", "compatible-proof checked"
        elif line.startswith(("(edge ", "(reached ")):
            yield f"(check-proof {line[line.index(' ') + 1:-1]})", "proof checked"
        elif line.startswith("(witness"):
            [witness] = forms(line)
            if tree[0] == "under":
                yield display((*tree[:-1], (*tree[-1][:5], witness))), "conditional-proof checked"
            else:
                yield display((*tree[:5], witness)), "proof checked"


def check(binary, name, heads, profile, bare, text):
    count = len(PLACE.findall(text))
    for quoted in (True, False) if bare else (True,):
        first = None
        for choice in choices(count):
            program = spelled(text, choice, quoted)
            lines = answers(binary, profile, program)
            assert answered(lines, heads), (name, choice, quoted, lines)
            first = first or meaning(lines)
            assert meaning(lines) == first, (name, choice, quoted, lines, first)
            # Read each receipt in both spellings under the declarations of both uniform choices.
            question = program[program.rindex("\n(") + 1:]
            for receipt, verdict in receipts(lines, question):
                for spelling in (NAME, APPLIED):
                    reader = spelled(text, (spelling,) * count, quoted)
                    for written in (receipt, applied(receipt)) if quoted else (receipt,):
                        result = answers(binary, profile, reader[:reader.rindex("\n(") + 1] + written)
                        assert answered(result, [verdict]), (name, choice, quoted, spelling, written, result)
    if any(head.endswith(("refused", "unfinished", "invalid-witness", "invalid")) for head in heads):
        return
    # Another sort at the last place gives no answer in either spelling.
    end = [*PLACE.finditer(text)][-1]
    for other in ('"U"', '("U")'):
        changed = text[:end.start()] + other + text[end.end():]
        for spelling in (NAME, APPLIED):
            lines = answers(binary, profile, spelled(changed, (spelling,) * (count - 1), True))
            assert not answered(lines, heads), (name, other, spelling, lines)


def check_family_indices(binary):
    """The arguments of a declared family are terms and keep their spelling."""
    for written, asked, same in [
        ('("At" ("Z"))', '("At" ("Z"))', True),
        ('("At" ("Z"))', '("At" "Z")', False),
        ('("At" "Z")', '("At" ("Z"))', False),
        ('(HashSet ("At" ("Z")))', '(HashSet ("At" "Z"))', False),
        ('(Arrow "S" ("At" ("Z")))', '(Arrow ("S") ("At" ("Z")))', True),
        ('(Arrow ("At" ("Z")) "S")', '(Arrow ("At" "Z") "S")', False),
    ]:
        for operation, declaration in (("=", "equation"), ("~>", "rewrite")):
            program = PROLOGUE + f"""(result-sort "a" {written})
(result-sort "b" {written})
({declaration} "R" (at {written} ("a") {operation} ("b")))
(prove {asked} ("a") {operation} ("b"))"""
            lines = answers(binary, (), program)
            assert answered(lines, ["proof proved" if same else "proof refused"]), (written, asked, lines)


def check_shared_receipts(binary):
    """A table of terms gives a sort by its number, also the one in the tag of a typed name."""
    declarations = PROLOGUE + UNIVERSE + """(telescope "Name" (Pi "Sort" (A. (result A))))
(rewrite "R" (at $A ("Name" $A) ~> ((Free $A) "x")))
(mode Named (in 0 1) (telescope (Pi "Sort" (A. (Pi A (x. (result Claim)))))))
(infer N (($A "Sort")) --- (Named $A ((Free $A) "x")))
"""
    closed = PROLOGUE + """(mode Named (in 0) (sorts "S"))
(infer N --- (Named ((Free "S") "x")))
"""
    for sort, verdict in ((['"S"'], "checked"), (['"S"', '(app "@tuple" 1)'], "checked"), (['"T"'], "invalid")):
        n = len(sort)
        name = [*sort, f'(app "Free" {n})', '"x"', f'(app "@tuple" {n + 1} {n + 2})']
        terms = " ".join([*name, '"S"', f'(app "@tuple" {n + 4})'])
        derivation = f"""(read-judgment (derivation (terms {terms}) (inference
          (sequent 0 (arguments {n + 5} {n + 3}) (context)) (instance 0 ("A" {n + 5})) (fresh 0 0) (parents) (reads) (members))))"""
        lines = answers(binary, (), declarations + derivation)
        assert answered(lines, [f"judgment-proof {verdict}"]), (sort, lines)
        derivation = f"""(read-judgment (derivation (terms {" ".join(name)}) (inference
          (sequent 0 (arguments {n + 3}) (context)) 0 (fresh 0 0) (parents) (reads) (members))))"""
        lines = answers(binary, (), closed + derivation)
        assert answered(lines, [f"judgment-proof {verdict}"]), (sort, lines)
        terms = " ".join([*name, '"R"', '(app "at")', f'(app "@tuple" {n + 5})', f'(app "rewrite" {n + 4} {n + 6} {n + 3})',
                          f'(app "witness" {n + 7})'])
        question = f'(prove "S" ("Name" ("S")) ~> ((Free "S") "x") (shared (terms {terms}) {n + 8}))'
        lines = answers(binary, (), declarations + question)
        assert answered(lines, [f"proof {verdict}"]), (sort, lines)


def check_growth(binary):
    """A sort of N shared parts takes N steps to compare, whatever its tree or depth."""
    def claim(levels, applied, step):
        """(prove SORT x ~>* x (witness)) for a free name x whose tag spells SORT otherwise."""
        table = ['"S"', '(app "@tuple" 1)'] if applied else ['"S"']
        base = len(table)
        def sort(leaf):
            top = leaf
            for _ in range(levels):
                table.append(step.format(top))
                top = len(table)
            return top
        written, tagged = sort(1), sort(base)
        for entry in (f'(app "Free" {tagged})', '"x"'):
            table.append(entry)
        at = len(table)
        table += [f'(app "@tuple" {at - 1} {at})', '(app "~>*")', '(app "witness")', f'(app "@tuple" {at + 3})',
                  f'(app "prove" {written} {at + 1} {at + 2} {at + 1} {at + 4})']
        return f"(check-proof (shared (terms {' '.join(table)}) {len(table)}))"

    for levels, step in ((200, '(app "Arrow" {0} {0})'), (20000, '(app "HashSet" {0})')):
        for applied in (False, True):
            lines = answers(binary, (), "(budget 10000000)\n(native-binder lam)\n" + claim(levels, applied, step))
            assert answered(lines, ["proof checked"]), (levels, applied, lines[0][:300])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("--only", default="", help="programs whose title contains this text")
    parser.add_argument("--jobs", type=int, default=4)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    chosen = [p for p in programs(Path(__file__).with_name("sort_spellings.txt")) if options.only in p[0]]
    with ThreadPoolExecutor(options.jobs) as pool:
        for done in [pool.submit(check, binary, *program) for program in chosen]:
            done.result()
    check_family_indices(binary)
    check_shared_receipts(binary)
    check_growth(binary)
    print(f"{len(chosen)} programs answer alike for both spellings of a sort without arguments.")


if __name__ == "__main__":
    main()
