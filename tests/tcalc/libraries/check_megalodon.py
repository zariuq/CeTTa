#!/usr/bin/env python3
"""Megalodon's documents, checked by the calculus with the definition of Megalodon's kernel.

    check_megalodon.py RUNNER PROGRAM [DOCUMENT]

RUNNER is tests/tcalc/tcalc_session_main.c, compiled, and PROGRAM the compiled page MegalodonComputation. A DOCUMENT is
what `megalodon -sexprinfo` prints. It adds to the logic, one record after the other: a definition or a parameter is a
new constant, an axiom is a new proof of what it says, and so is a theorem, once the question whether its proof shows it
is answered. The heights of definitions, which this reader counts, only say which of two definitions is opened first.

Without a DOCUMENT the small one of this directory is checked, then the same with one change that makes it wrong, for each of the
changes below. With a DOCUMENT it is checked whole, then once more with wrong operations between the right ones."""
from pathlib import Path
import re
import sys

from session import ACCEPTED, Refused, Table, answers, for_all_sorts, outcome, tally

HERE = Path(__file__).resolve().parent
SMALL = HERE / "megalodon/small.sexpr"
TOKEN = re.compile(r'\(|\)|"[^"]*"|[^\s()"]+')
KINDS = {"DEF", "PRIM", "PARAM", "AXIOM", "THM", "PROOF", "QED", "DELTA", "USESKNOWN"}
BUDGET = 30000000


def read(line):
    """The form on a line: a tuple for each list, a string, or a number."""
    stack = [[]]
    for token in TOKEN.findall(line):
        if token == "(": stack.append([])
        elif token == ")" and len(stack) > 1: stack[-2].append(tuple(stack.pop()))
        else: stack[-1].append(int(token) if token.isdigit() else token.strip('"'))
    if len(stack) != 1 or len(stack[0]) != 1: raise Refused("this line is not one form")
    return stack[0][0]


class Document:
    """The records of a document as items (KIND, LABEL, ...) in their order. A constant or a theorem is known by its
    label, so the same one can have several names, and it is declared once."""

    def __init__(self, text):
        self.items, self.primitives, self.values = [], {}, {}
        self.constant("Eps", 1, ("AR", ("AR", ("TPVAR", 0), ("PROP",)), ("TPVAR", 0)), None)
        open_theorem = None
        for line in text.splitlines():
            if not line.strip(): continue
            record = read(line)
            kind, *rest = record
            if kind not in KINDS: raise Refused(f"a record {kind}")
            if open_theorem and kind in ("DEF", "PRIM", "PARAM", "AXIOM", "THM", "QED"):
                raise Refused(f"the theorem {open_theorem[0]} has no proof")
            if kind == "PRIM":
                number, _, label, type_ = rest[:4]
                self.primitives[number] = label
                self.constant(label, 0, type_, None)
            elif kind == "PARAM": self.constant(rest[1], rest[2], rest[3], None)
            elif kind == "DEF": self.constant(rest[1], rest[2], rest[3], rest[4])
            elif kind == "AXIOM": self.item("known", rest[1], rest[2], rest[3])
            elif kind == "THM": open_theorem = rest
            elif kind == "PROOF":
                if not open_theorem or open_theorem[0] != rest[0]: raise Refused(f"a proof of {rest[0]} without the theorem")
                name, label, _, count, formula = open_theorem[:5]
                self.items.append(("theorem", name, count, formula, rest[1]))
                self.item("known", label, count, formula)
                open_theorem = None
        if open_theorem: raise Refused(f"the theorem {open_theorem[0]} has no proof")

    def item(self, kind, label, *what):
        """Says WHAT of a new label. An earlier one can only say the same again."""
        key = "k" + label if kind == "known" else label
        if self.values.setdefault(key, what) != what: raise Refused(f"{label} is there already, as something else")
        if self.values[key] is what: self.items.append((kind, label, *what))

    def constant(self, label, count, type_, value): self.item("constant", label, count, type_, value)

    def count(self, kind): return sum(item[0] == kind for item in self.items)


class Writer:
    """Writes the terms and proofs of a document as entries. A term leaves out the sorts that its parts show; an index of
    a binder comes with its sort."""

    def __init__(self, document, table): self.document, self.table = document, table

    def put(self, *parts): return self.table.put(f"({' '.join(map(str, parts))})")

    def type(self, t):
        if t[0] == "TPVAR": return self.table.name_of_sort(t[1])
        if t[0] == "AR": return self.put("construct", '"Fun"', self.type(t[1]), self.type(t[2]))
        if t[0] in ("SET", "PROP"): return self.put("construct", f'"{t[0].capitalize()}"')
        raise Refused(f"a type {t[0]}")

    def at_types(self, head, types): return self.put("construct", f'"{head}"', *map(self.type, types))

    def index(self, i, scope, depth):
        """The entry for the variable of the I-th binder outwards, of which SCOPE has (depth, sort)."""
        if i >= len(scope): raise Refused(f"the index {i} without a binder")
        opened, sort = scope[-1 - i]
        return self.put("bound", depth - opened - 1, sort)

    def binder(self, head, depth, sort, body):
        return self.put("construct", f'"{head}"', self.put("lam", sort, body((depth, sort))))

    def constant(self, t):
        """(label, types) of a constant at its types, or None."""
        types = []
        while t[0] == "TPAP": types.insert(0, t[2]); t = t[1]
        if t[0] == "TMH": return t[1], types
        if t[0] == "PRIM":
            label = "Eps" if t[1] == 0 else self.document.primitives.get(t[1])
            if label is None: raise Refused(f"no primitive has the number {t[1]}")
            return label, types
        return None

    def term(self, t, scope=(), depth=0):
        kind, constant = t[0], self.constant(t)
        if constant: return self.at_types(*constant)
        if kind == "DB": return self.index(t[1], scope, depth)
        if kind in ("AP", "IMP"):
            return self.put("construct", f'"{kind.capitalize()}"', self.term(t[1], scope, depth), self.term(t[2], scope, depth))
        if kind in ("LAM", "ALL"):
            return self.binder(kind.capitalize(), depth, self.type(t[1]), lambda x: self.term(t[2], (*scope, x), depth + 1))
        raise Refused(f"a term {kind}")

    def proof(self, d, scope=(), assumed=(), depth=0):
        kind, types, cited = d[0], [], d
        while cited[0] == "PTPAP": types.insert(0, cited[2]); cited = cited[1]
        if cited[0] == "KNOWN": return self.at_types("k" + cited[1], types)
        if kind == "HYP": return self.index(d[1], assumed, depth)
        if kind == "PTMAP":
            return self.put("construct", '"PTmAp"', self.proof(d[1], scope, assumed, depth), self.term(d[2], scope, depth))
        if kind == "PPFAP":
            return self.put("construct", '"PPfAp"', self.proof(d[1], scope, assumed, depth), self.proof(d[2], scope, assumed, depth))
        if kind == "PLAM":
            formula, sort = self.term(d[1], scope, depth), self.put("construct", '"Proof"')
            body = self.proof(d[2], scope, (*assumed, (depth, sort)), depth + 1)
            return self.put("construct", '"PLam"', formula, self.put("lam", sort, body))
        if kind == "TLAM":
            return self.binder("TLam", depth, self.type(d[1]), lambda x: self.proof(d[2], (*scope, x), assumed, depth + 1))
        raise Refused(f"a proof {kind}")


class Commands:
    """The commands for a document, each as (what it is, the command)."""

    def __init__(self, document):
        self.document, self.table = document, Table("doc")
        self.writer, self.heights = Writer(document, self.table), {}

    def height(self, value):
        """How many definitions stand above one another in a value."""
        constant = isinstance(value, tuple) and value and self.writer.constant(value)
        if constant: return self.heights.get(constant[0], 0)
        return max((self.height(part) for part in value), default=0) if isinstance(value, tuple) else 0

    def extension(self, label, count, sort, *says):
        """A constructor with what is said about it, given as (judgment, entries before it, entries after it)."""
        of, itself = self.table.of, f'("{label}"' + "".join(f" @{i}" for i in range(count)) + ")"
        said = [for_all_sorts(count, f"({' '.join([judgment, *map(of, before), itself, *map(of, after)])})")
                for judgment, before, after in says]
        return f"(extend {self.table.constructor(label, count, sort)} ({' '.join(said)}))"

    def proposition(self, label, count, formula):
        return self.extension("k" + label, count, self.writer.put("construct", '"Proof"'), ("shown", [], [formula]))

    def definition(self, label, count, sort, value):
        height = self.writer.put("construct", '"Ground"')
        for _ in range(self.heights[label]): height = self.writer.put("construct", '"Above"', height)
        return self.extension(label, count, sort, ("stands", [sort], [value]), ("height", [sort], [height]))

    def question(self, count, proof, formula):
        of = self.table.of
        return f"(ask answers {for_all_sorts(count, f'(checks {of(proof)} {of(formula)})')})"

    def of(self, item):
        """The command for an item."""
        kind, label, count, *what = item
        if kind == "known": return self.proposition(label, count, self.writer.term(what[0]))
        if kind == "theorem": return self.question(count, self.writer.proof(what[1]), self.writer.term(what[0]))
        sort = self.writer.type(what[0])
        if what[1] is None: return self.extension(label, count, sort)
        self.heights[label] = 1 + self.height(what[1])
        return self.definition(label, count, sort, self.writer.term(what[1]))

    def right(self):
        for item in self.document.items:
            command = self.of(item)
            yield from (("terms", entries) for entries in self.table.command())
            yield item[0], command

    def with_wrong_ones(self):
        """The same with what a file could do wrong beside each right command."""
        items, table, later = self.document.items, self.table, 0
        declared = [("k" if kind == "known" else "") + label for kind, label, *_ in items if kind != "theorem"]

        def use(label): return f'(terms {table.name} {len(table.number) + 1} (construct "{label}"))'
        for place, item in enumerate(items):
            kind, label, count, *what = item
            command = self.of(item)
            yield from (("terms", entries) for entries in table.command())
            if kind == "theorem":
                yield "wrong: its own theorem, or a later one", use(declared[later])
                yield kind, command
                other = next((o for o in reversed(items[:place]) if o[0] == kind and o[2] == count and o[3] != what[0]), None)
                if other:       # not always wrong: the proof that 2 * 2 is 4 shows that 2 + 2 is 4, too, since both compute to 4
                    question = self.question(count, self.writer.proof(what[1]), self.writer.term(other[3]))
                    yield f"exchanged: the proof of {label} for the statement of {other[1]}", question
                continue
            later += 1
            yield "wrong: itself, before it is there", use(declared[later - 1])
            if kind == "known":
                wrong = self.proposition(label, count, self.writer.put("construct", '"Proof"'))
                yield from (("terms", entries) for entries in table.command())
                yield "wrong: no proposition", wrong
            elif what[1] is not None:
                sort = self.writer.type(("PROP",) if what[0] == ("SET",) else ("SET",))
                wrong = self.definition(label, count, sort, self.writer.term(what[1]))
                yield from (("terms", entries) for entries in table.command())
                yield "wrong: a definition at another type", wrong
            yield kind, command
            yield "wrong: declared already", command


def verdict(runner, program, text):
    """None if a document is accepted, otherwise what stops it."""
    try:
        commands = list(Commands(Document(text)).right())
    except Refused as why:
        return str(why)
    said = answers(runner, program, [command for _, command in commands], BUDGET)
    return next((f"{kind}: {answer[:200]}" for (kind, _), answer in zip(commands, said) if outcome(answer) not in ACCEPTED), None)


# what is wrong with the changed document, the text of the small one, and what stands in its place
CHANGES = [
    ("a theorem says something else than its proof shows",
     '(AP (AP (TMH "Subq") (PRIM 2)) (PRIM 2)) 10)', '(AP (AP (TPAP (TMH "eq") (SET)) (PRIM 2)) (PRIM 2)) 10)'),
    ("a theorem says more than its proof shows",
     '"eq_ref_formula" 1 (AP (TPAP (TMH "reflexive") (TPVAR 0)) (TPAP (TMH "eq") (TPVAR 0)))', '"eq_ref_formula" 1 (ALL (PROP) (DB 0))'),
    ("a proof cites its own theorem", '(PROOF "Subq_Empty" (PTMAP (KNOWN "Subq_ref") (PRIM 2)))', '(PROOF "Subq_Empty" (KNOWN "Subq_Empty"))'),
    ("a proof cites a later theorem", '(PROOF "Empty_Empty" (PTMAP (PTPAP (KNOWN "eq_ref") (SET)) (PRIM 2)))',
     '(PROOF "Empty_Empty" (KNOWN "Subq_Empty"))'),
    ("a theorem has no proof", '(PROOF "Subq_Empty" (PTMAP (KNOWN "Subq_ref") (PRIM 2)))\n', ""),
    ("a proof stands without its theorem", '(PROOF "Subq_Empty"', '(PROOF "Empty_Empty"'),
    ("a proof applies a theorem to a value of another type", '(PTMAP (KNOWN "Subq_ref") (PRIM 2))', '(PTMAP (KNOWN "Subq_ref") (TMH "Subq"))'),
    ("a proof uses what it does not assume", '(DB 1)) (HYP 0))', '(DB 1)) (HYP 1))'),
    ("a proof assumes something else", '(PLAM (AP (AP (TPAP (TMH "eq") (TPVAR 0)) (DB 1)) (DB 0))', '(PLAM (AP (AP (TPAP (TMH "eq") (TPVAR 0)) (DB 0)) (DB 1))'),
    ("a proof is over another type", '(PROOF "eq_sym" (TLAM (TPVAR 0)', '(PROOF "eq_sym" (TLAM (SET)'),
    ("a theorem is taken at no type", '(PTPAP (KNOWN "eq_ref") (SET))', '(KNOWN "eq_ref")'),
    ("a definition mentions itself", '(LAM (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (ALL (TPVAR 0) (AP (AP (DB 1) (DB 0)) (DB 0)))) 5)',
     '(TPAP (TMH "reflexive") (TPVAR 0)) 5)'),
    ("a definition has a value of another type", '(DEF "reflexive" "reflexive" 1 (AR (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (PROP))',
     '(DEF "reflexive" "reflexive" 1 (AR (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (SET))'),
    ("a definition has a type variable that its type does not have", '(DEF "reflexive" "reflexive" 1', '(DEF "reflexive" "reflexive" 0'),
    ("a value has an index without a binder", '(ALL (TPVAR 0) (AP (AP (DB 1) (DB 0)) (DB 0)))) 5)', '(ALL (TPVAR 0) (AP (AP (DB 2) (DB 0)) (DB 0)))) 5)'),
    ("a constant is defined a second time, otherwise", '(DEF "same" "eq" 1 (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (LAM (TPVAR 0) (LAM (TPVAR 0) (ALL (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (IMP (AP (AP (DB 0) (DB 2))',
     '(DEF "same" "eq" 1 (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (LAM (TPVAR 0) (LAM (TPVAR 0) (ALL (AR (TPVAR 0) (AR (TPVAR 0) (PROP))) (IMP (AP (AP (DB 0) (DB 1))'),
    ("an axiom is no proposition", '(AP (TPAP (TMH "reflexive") (SET)) (TMH "Subq")) 6)', '(PRIM 2) 6)'),
    ("an axiom mentions a constant that is not there", '(TMH "Subq")) 6)', '(TMH "Sub")) 6)'),
]


def check_small(runner, program):
    text = SMALL.read_text()
    if why := verdict(runner, program, text): sys.exit(f"FAIL: the right document is not accepted: {why}")
    for what, old, new in CHANGES:
        if text.count(old) != 1: sys.exit(f"FAIL: {text.count(old)} places for the change: {what}")
        why = verdict(runner, program, text.replace(old, new))
        if why is None: sys.exit(f"FAIL: accepted although {what}")
        print(f"  not accepted, because {what}: {why}")
    print(f"PASS: Megalodon: a right document is accepted, and {len(CHANGES)} with one change are not")


def check_document(runner, program, path):
    document = Document(Path(path).read_text(encoding="utf-8"))
    right = list(Commands(document).right())
    said = answers(runner, program, [command for _, command in right], BUDGET)
    bad = [f"{kind}: {answer[:200]}" for (kind, _), answer in zip(right, said) if outcome(answer) not in ACCEPTED]
    if bad: sys.exit(f"FAIL: {len(bad)} commands are not accepted, the first one is {bad[0]}")
    assumed = document.count("known") - document.count("theorem")
    print(f"PASS: Megalodon: {document.count('theorem')} theorems are proved, from {assumed} axioms of the document")

    mixed = list(Commands(document).with_wrong_ones())
    got = list(zip((kind for kind, _ in mixed), answers(runner, program, [command for _, command in mixed], BUDGET)))
    wrong = [(kind, outcome(answer)) for kind, answer in got if kind.startswith("wrong")]
    accepted = [kind for kind, o in wrong if o in ACCEPTED]
    if accepted: sys.exit(f"FAIL: {len(accepted)} wrong operations are accepted, the first one is {accepted[0]}")
    beside = [a for kind, a in got if kind in ("constant", "known", "theorem")]
    if beside != [a for (kind, _), a in zip(right, said) if kind != "terms"]:
        sys.exit("FAIL: wrong operations change what the right ones answer")
    print(f"PASS: Megalodon: wrong operations between them are not accepted and change nothing: {tally(wrong)}")
    exchanged = [(kind, outcome(answer)) for kind, answer in got if kind.startswith("exchanged")]
    print(f"{len(exchanged)} proofs with another statement: {tally(('answers', o) for _, o in exchanged)}")
    for kind, o in exchanged:
        if o in ACCEPTED: print(f"  accepted, please look at it: {kind.partition(': ')[2]}")


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    if len(sys.argv) == 3: check_small(*sys.argv[1:])
    elif len(sys.argv) == 4:
        try: check_document(*sys.argv[1:])
        except Refused as why: sys.exit(f"FAIL: the document is not accepted: {why}")
    else: sys.exit(__doc__)
