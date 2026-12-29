#!/usr/bin/env python3
"""The definition of PeTTa beside the engine.

    check_petta_definition.py CETTA WORK [--jobs N] [--generated N] [--every-clause] [--float-controls] [--import-controls] [PROGRAM ...]

Compiles langdef/definitions/ho/PeTTa.module, gives its program the prelude and
the atoms of each PROGRAM (without one, those of tests/definitions/petta,
tests/definitions/beyond, tests/definitions/beyond/open and tests/definitions/open/petta),
and compares with `cetta --lang petta --run-observation`, query by query: the answers
up to the names of their variables and their order, the text that is printed, and
whether the query ends in an error. Each authored fixture must agree. Generated
questions outside the definition are reported separately. Replay the native
choice paths of enough agreed programs to cover each used clause, shortest
paths first. --generated draws from lib/definition_programs.metta. The
--every-clause test removes each source clause and asks that a program notice.
Use --probe for a foreground witness without an exhaustive comparison, and
--record to save and check every observed path.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

from check_petta_ho import enc_text
from guest_transform import Fact, NO_RUN, Result, dispatch, provide, read_signature, run, verify, without
from transform_program import ROOT, TOKEN, check_program, compile_module, trees

LANG = "petta"
ORACLE_NAME = "the engine"
PAGE = ROOT / "langdef/definitions/ho/PeTTa.module"
PRELUDE = PAGE.with_name("PeTTa.prelude.metta")
FIXTURES = ROOT / "tests/definitions"
PROGRAMS = (FIXTURES / "petta", FIXTURES / "beyond", FIXTURES / "beyond/open", FIXTURES / "open/petta")
FORMS = ["langdef/definitions/PeTTa.forms.metta", "langdef/definitions/ho/PeTTa.forms.metta"]
ALL_FORMS = "(let ($a $b) ((petta:forms) (petta:more-forms)) (union-atom $a $b))"
FLOAT = re.compile(r"-?[0-9]+(?:\.[0-9]+(?:[eE][+-]?[0-9]+)?|[eE][+-]?[0-9]+)")


def call(command, limit, **options):
    return subprocess.run(command, capture_output=True, text=True, cwd=ROOT, timeout=limit, **options)


# ── The definition as a program of the calculus ──────────────────────────────

def compiled(cetta, work):
    return compile_module(cetta, work, PAGE, "Language", destination=work / f"{LANG}.tcalc", limit=1200)


def check_source_labels(program, interface):
    clauses = interface.clauses
    labels = dispatch(program).sites.keys()
    if not clauses or labels != clauses:
        raise ValueError(f"{LANG} source clause inventory mismatch, "
                         f"missing {sorted(clauses - labels)}, extra {sorted(labels - clauses)}")


def load_program(cetta, work, path=None, *, interface_for=None):
    if path:
        program = path.read_text()
        check_program(program, PAGE, "Language")
    else:
        program = compiled(cetta, work)
    interface = interface_for(program) if interface_for else read_signature(cetta, PAGE)
    check_source_labels(program, interface)
    return program


# ── Programs as terms ────────────────────────────────────────────────────────

class NoSuchAtom(Exception):
    pass


def float_bits(text):
    """The binary64 encoding of a decimal spelling from the reader or the reference."""
    return struct.pack(">d", float(text)).hex()


class Writer:
    """Atoms as terms.  A word that the definition does not name is a constant of its own."""

    def __init__(self, known):
        self.known, self.new = known, set()

    def name(self, text):
        if text in self.known:
            return f'({json.dumps(text, ensure_ascii=False)})'
        code = "'" + text.encode("utf-8").hex()
        self.new.add(code)
        return f'("{code}")'

    def spelling_facts(self):
        """Include the words the definition can produce as well as the ones it reads."""
        for i, code in enumerate(sorted(self.known | self.new)):
            yield Fact(f"Spelling{i}", "spelling", (f"({json.dumps(code, ensure_ascii=False)})",),
                       (enc_text(word_of(code)),))

    @staticmethod
    def number(value):
        def digits(n):
            return '("Zero")' if n == 0 else f'("{"Odd" if n & 1 else "Even"}" {digits(n >> 1)})'
        if value == 0:
            return '("zZero")'
        return f'("{"zPos" if value > 0 else "zNeg"}" {digits(abs(value))})'

    @classmethod
    def floating(cls, text):
        """Split a finite input into its odd significand and power of two."""
        bits = int(float_bits(text), 16)
        sign, exponent = bits >> 63, (bits >> 52) & 2047
        if exponent == 2047:
            raise NoSuchAtom(text)
        magnitude = bits & ((1 << 52) - 1)
        if exponent:
            magnitude |= 1 << 52
        if not magnitude:
            return f'("zero" ("{"On" if sign else "Off"}"))'
        trailing = (magnitude & -magnitude).bit_length() - 1
        mantissa = magnitude >> trailing
        power = max(1, exponent) - 1075 + trailing
        return f'("dyadic" {cls.number(-mantissa if sign else mantissa)} {cls.number(power)})'

    def atom(self, tree, names):
        head = tree[0] if tree else None
        if head == "sym":
            return f'("Basic" ("Place" ("Word" {self.name(json.loads(tree[1]))})))'
        if head == "gnd":
            text = json.loads(tree[1])
            if text in ("True", "False"):
                return self.atom(["sym", tree[1]], names)
            if FLOAT.fullmatch(text):
                return f'("Basic" ("Floating" {self.floating(text)}))'
            if not re.fullmatch(r"-?[0-9]+", text):
                raise NoSuchAtom(text)
            return f'("Basic" ("Numeral" {self.number(int(text))}))'
        if head == "str":
            # The atom printer emits backspace and form feed literally.
            text = json.loads(tree[1], strict=False)
            return f'("Basic" ("Text" ("StringBytes" {enc_text(text)})))'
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

    def forms(self, rows):
        body = '("Done")'
        for tree in reversed(rows):
            asks = bool(tree) and tree[0] == "run"
            body = f'("{"Query" if asks else "Fact"}" {self.entry(tree[1] if asks else tree)} {body})'
        return body


def atoms_of(cetta, path, *, dialect=None):
    # The compiler can run in either language. Parse the guest in its own dialect.
    ran = call([os.environ.get("CETTA_ENGINE", cetta), "--lang", dialect or LANG, "--print-syntax", "atoms", path], 60)
    if ran.returncode:
        raise RuntimeError(ran.stderr[-300:])
    return trees(ran.stdout)


def import_requests(rows):
    """Literal requests for which the reader can supply file observations."""
    pending = list(rows)
    while pending:
        node = pending.pop()
        if not isinstance(node, list) or not node:
            continue
        pending.extend(node)
        if len(node) != 3 or node[0] != ["sym", '"import!"'] or node[1] != ["sym", '"&self"']:
            continue
        request = node[2]
        library = len(request) == 2 and request[0] == ["sym", '"library"']
        part = request[1] if library else request
        if len(part) == 2 and part[0] in ("sym", "str"):
            yield library, part


MISSING_SOURCE = object()


def source_file(parent, name, library):
    """A regular MeTTa source, definite absence, or no observation for a different loader."""
    if not name or "\0" in name or ":" in name or name.endswith(".py"):
        return None
    member = name if name.endswith(".metta") else name + ".metta"
    if library:
        if Path(name).is_absolute():
            return None
        bases = (ROOT / "lib/petta", ROOT / "lib")
    else:
        # An unqualified native library name can activate a capability. A
        # negative filesystem observation alone says nothing about that call.
        if "/" not in name and not name.endswith(".metta") and (ROOT / "lib" / member.lower()).exists():
            return None
        bases = (parent,)
    for base in bases:
        try:
            path = (base / member).resolve(strict=True)
        except FileNotFoundError:
            continue
        except (OSError, RuntimeError):
            return None
        return path if path.is_file() else None
    return MISSING_SOURCE


def source_facts(writer, cetta, path):
    """Read inputs only. The guest decides when and how often the forms run."""
    root = path.resolve()
    files = {root: '("MainFile")'}
    pending = [(root, writer.inputs)]
    facts, observed = [], set()
    while pending:
        source, rows = pending.pop()
        for library, operand in import_requests(rows):
            name = json.loads(operand[1])
            question = (None if library else source, operand[0], name)
            if question in observed:
                continue
            observed.add(question)
            target = source_file(source.parent, name, library)
            if target is None:
                continue
            request = "libraryFile" if library else "localFile"
            arg = writer.atom(operand, {})
            inputs = (arg,) if library else (files[source], arg)
            if target is MISSING_SOURCE:
                reply = '("MissingSource")'
            else:
                if target not in files:
                    key = f'("SourceKey" {writer.number(len(files))})'
                    files[target] = key
                    try:
                        imported = atoms_of(cetta, target)
                        forms = writer.forms(imported)
                    except (NoSuchAtom, RuntimeError, OSError, UnicodeError):
                        # Unreadable code is not an absent file. Leave its
                        # forms unknown even if the request sits in dead code.
                        pass
                    else:
                        facts.append(Fact(f"FileBody{len(files)}", "sourceForms", (key,), (forms,)))
                        pending.append((target, imported))
                reply = f'("FoundSource" {files[target]})'
            facts.append(Fact(f"FileLookup{len(observed)}", request, inputs, (reply,)))
    yield from facts
    yield from writer.spelling_facts()


def prepare(cetta, prelude, path, *, interface=None):
    if interface is None:
        interface = read_signature(cetta, PAGE)
    writer = Writer(interface.words)
    world = '("Void")'
    for tree in prelude:
        world = f'("Holds" {world} ("Word" ("&prelude")) {writer.entry(tree)})'
    writer.inputs = atoms_of(cetta, path)
    forms = writer.forms(writer.inputs)
    facts = tuple(source_facts(writer, cetta, path))
    goal = f'(goal (runs {world} ("Do" {forms})) returns (w. (r. (s. (@ (answer (w r s)))))))'
    return interface, facts, goal


def question(cetta, program, prelude, path):
    interface, facts, goal = prepare(cetta, prelude, path)
    return provide(program, interface, facts), goal


def missing_observation(cetta, program, prelude, path, budget, premise):
    # Rebuild the dispatch as well as the positive fact. Leaving a stale
    # choice behind would block a negative conclusion on a missing row.
    interface, facts, asked = prepare(cetta, prelude, path)
    kept = [fact for fact in facts if not fact.label.startswith(premise)]
    if len(kept) == len(facts):
        return False
    return run(cetta, provide(program, interface, kept), asked, budget, first=True).fault == NO_RUN


# ── What the calculus answers ────────────────────────────────────────────────

def term(text):
    """A term as nested tuples; a variable is ("bound", binders between it and its own)."""
    stack, scope, names = [[]], [], []
    for token in TOKEN.findall(text):
        if token == "(":
            stack.append([])
            names.append(False)
        elif token == ")":
            done = stack.pop()
            if names.pop():
                scope.pop()
            stack[-1].append(tuple(done))
        elif not stack[-1] and token.endswith(".") and not token.startswith('"'):
            stack[-1].append("lam")
            scope.append(token[:-1])
            names[-1] = True
        elif token in scope:
            stack[-1].append(("bound", scope[::-1].index(token)))
        else:
            stack[-1].append(token.strip('"'))
    return stack[0][0]


def answered(cetta, text, asked, budget, *, first=False, record=False, limit=1200, session=None):
    """The first-answer mode is a witness probe. The regular comparison
    still requires a complete search with exactly one terminal answer."""
    return run(cetta, text, asked, budget, first=first, record=record, limit=limit, session=session)


def value_of(number):
    def digits(term):
        value, weight = 0, 1
        while term[0] != "Zero":
            value += weight * (term[0] == "Odd")
            term, weight = term[1], 2 * weight
        return value
    return 0 if number[0] == "zZero" else digits(number[1]) * (1 if number[0] == "zPos" else -1)


def bits_of_float(term):
    """Reassemble bits exactly. A result requiring rounding is a defect in the definition."""
    if term[0] in ("zero", "infinity"):
        sign = {"Off": 0, "On": 1}[term[1][0]]
        bits = (sign << 63) | ((2047 if term[0] == "infinity" else 0) << 52)
    elif term[0] == "dyadic":
        mantissa, power = value_of(term[1]), value_of(term[2])
        width = abs(mantissa).bit_length()
        leading = power + width - 1
        if mantissa % 2 == 0 or width > 53 or power < -1074 or leading > 1023:
            raise ValueError(f"noncanonical binary64 result {term}")
        if leading < -1022:
            bits = abs(mantissa) << (power + 1074)
        else:
            fraction = (abs(mantissa) << (53 - width)) & ((1 << 52) - 1)
            bits = ((leading + 1023) << 52) | fraction
        bits |= int(mantissa < 0) << 63
    else:
        raise ValueError(f"unknown binary float {term}")
    return f"{bits:016x}"


def word_of(name):
    return bytes.fromhex(name[1:]).decode("utf-8") if name.startswith("'") else name


def word(text):
    return ("Basic", ("Place", ("Word", (text,))))


def text_value(node):
    data = bytearray()
    while node[0] == "tCons":
        head, *bits = node[1]
        if head != "byte" or len(bits) != 8 or any(bit not in (("On",), ("Off",)) for bit in bits):
            raise ValueError(f"invalid byte {node[1]}")
        data.append(sum(1 << i for i, bit in enumerate(reversed(bits)) if bit == ("On",)))
        node = node[2]
    if node != ("tNil",):
        raise ValueError(f"invalid text tail {node}")
    return data.decode("utf-8")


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
        if basic[0] == "Floating":
            return [("float64", bits_of_float(basic[1]))]
        if basic[0] == "Text":
            if basic[1][0] != "StringBytes":
                raise NoSuchAtom(f"unknown string representation {basic[1][0]}")
            return [("string", text_value(basic[1][1]))]
        if basic[1][0] == "Space":
            return [("space", value_of(basic[1][1]))]
        if basic[1][0] == "ModuleKey":
            return [("space", f"module-{value_of(basic[1][1])}")]
        if basic[1][0] != "Word":
            raise NoSuchAtom(f"private place {basic[1][0]}")
        return [("symbol", word_of(basic[1][1][0]))]
    if kind == "Compound":
        return [("expression", 2), ("internal-tag", 1)] + tokens(term[1], names, bound)
    if term[0] == "Partial":
        return [("expression", 3), ("internal-tag", 10)] + tokens(term[1], names, bound) + tokens(term[2], names, bound)
    if term[0] == "State":
        return [("state", value_of(term[1]))]
    if kind != "Cons":
        raise ValueError(f"unrecognized answer {kind}")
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
        if value == 2 and parts[0] == ("internal-tag", 1):
            parts.pop(0)
            return shown(parts)
        return "(" + " ".join(shown(parts) for _ in range(value)) + ")"
    if kind == "string":
        return json.dumps(value, ensure_ascii=False)
    if kind == "float64":
        text = repr(struct.unpack(">d", bytes.fromhex(value))[0])
        coefficient, marker, exponent = text.partition("e")
        if LANG == "he":
            return f"{coefficient}e{int(exponent)}" if marker else text
        # PeTTa uses fixed point for integral floats needing up to three
        # padding zeros, even where the shortest spelling uses an exponent.
        if not marker and not text.endswith(".0"):
            return text
        sign = "-" if coefficient.startswith("-") else ""
        whole, _, fraction = coefficient.lstrip("-").partition(".")
        digits = (whole + fraction).rstrip("0")
        if not digits:
            return text
        point = len(whole) + int(exponent or "0")
        if 0 < point <= len(digits) + 3:
            return sign + digits.ljust(point, "0") + ".0"
        return f"{sign}{digits[0]}.{digits[1:] or '0'}e{point - 1:+03d}"
    tag = {5: "cons", 10: "partial"}
    return {"variable": f"$V{value}", "space": f"&space({value})", "internal-tag": tag.get(value)}.get(kind, value)


def printed(term, bound):
    if term[0] == "Cons" and term[1] == word("test!"):
        given, expected, same = list(members(term))[1:]
        mark = "✅" if same == word("true") else "❌"
        return f"is {shown(tokens(given, {}, bound))}, should {shown(tokens(expected, {}, bound))}. {mark} \n"
    return shown(tokens(term, {}, bound)) + "\n"


def blind(parts):
    """A space is observed as a space, and not by its number."""
    return tuple(("space", "") if kind == "space" else (kind, value) for kind, value in parts)


def agrees(ours, theirs):
    return ours == theirs


def agrees_all(said, seen):
    if len(said) != len(seen):
        return f"{len(said)} queries by the definition, {len(seen)} by {ORACLE_NAME}"
    for number, (ours, theirs) in enumerate(zip(said, seen), 1):
        if not agrees(ours, theirs):
            return f"query {number}: the definition {ours}, {ORACLE_NAME} {theirs}"
    return ""


def displayed(atom, cells, path=frozenset()):
    """Resolve HE state references only when the reference printer would."""
    if not cells:
        return atom
    if atom[0] == "Cons":
        return ("Cons", displayed(atom[1], cells, path), displayed(atom[2], cells, path))
    if atom[0] != "State":
        return atom
    address = value_of(atom[1])
    if address in path:
        value = word("<cycle>")
    else:
        slot, bound = opened(cells[address])
        if bound or slot[0] != "Cons":
            raise NoSuchAtom("state with open contents")
        value = displayed(slot[2], cells, path | {address})
    return ("Cons", word("State"), ("Cons", value, ("Basic", ("Nil",))))


@dataclass(frozen=True)
class ProcessExit:
    """A deliberate process exit stops the stream and carries its own code."""
    code: int

    def __bool__(self):
        return False


def query_stream(reply, *, display_states=False):
    """Keep ordered answer occurrences and text at each query boundary."""
    world, end, _ = reply
    if end not in (("End",), ("Stop",)):
        raise ValueError(f"unfinished document ({end[0]})")
    log = []
    while world[0] == "Holds":
        log.append((world[2], world[3]))
        world = world[1]
    if world != ("Void",):
        raise ValueError("improper document world")
    pending, cells, output, exited = [], {}, "", False
    for location, entry in reversed(log):
        if LANG == "petta" and location == ("Exited",):
            if entry != ("One", ("Basic", ("Nil",))) or end != ("Stop",):
                raise ValueError("inconsistent PeTTa process exit")
            exited = True
            continue
        if location[0] == "Slot":
            cells[value_of(location[1])] = entry
            continue
        if location[0] != "Word":
            continue
        space = word_of(location[1][0])
        if space not in ("&out", "&answers"):
            continue
        term, bound = opened(entry)
        if space == "&out":
            output += printed(displayed(term, cells), bound)
        else:
            pending.append((term, bound, output))
            output = ""
    # HE prints the collected results at the end of the document. Structural
    # observations instead keep each cell as an opaque identity.
    for term, bound, text in pending:
        answers = []
        while term[0] == "Cons":
            atom = displayed(term[1], cells) if display_states else term[1]
            answers.append(tokens(atom, {}, bound))
            term = term[2]
        if term != ("Basic", ("Nil",)):
            raise ValueError("improper answer stream")
        yield True, answers, text
    if end[0] == "Stop":
        yield ProcessExit(1) if exited else False, [], output
    elif output:
        raise ValueError("output outside a query")


def observations(found):
    return [(ok, Counter(blind(answer) for answer in answers), text)
            for ok, answers, text in query_stream(term(found.answer), display_states=LANG == "he")]


# ── What the engine does ─────────────────────────────────────────────────────

def by_engine(cetta, path, log):
    # Do not let an unsuccessful invocation reuse the last observation.
    with tempfile.TemporaryDirectory(dir=log.parent, prefix="observed-") as directory:
        current = Path(directory) / "events.jsonl"
        ran = call([os.environ.get("CETTA_ENGINE", cetta), "--lang", LANG, "--run-observation", current, path], 60)
        if not current.is_file():
            raise RuntimeError(f"missing PeTTa observations ({ran.returncode}, {ran.stderr[-200:]})")
        current.replace(log)
    return decode_observation(log, ran)


def decode_observation(log, ran):
    queries, answers, output, started = [], Counter(), b"", False
    has_space = stopped = False
    header, *events, final = map(json.loads, log.read_text().splitlines())
    if (header != dict(event="header", version=1, answers="query-frontier",
                       effects="thread-host-services", values="cetta-structural-v1")
            or final.get("event") != "final" or final["framing_ok"] is not True
            or final["foreign_activity"]):
        raise ValueError("invalid or unfinished PeTTa observation")
    request, exit_code = final.get("process_exit"), None
    if "process_exit" in final and (
            not isinstance(request, dict) or type(request.get("query")) is not int or request["query"] <= 0
            or type(request.get("code")) is not int or not 0 <= request["code"] <= 255
            or request.get("output_ok") is not True or request.get("cleanup_ok") is not True):
        raise ValueError("invalid or incomplete PeTTa exit observation")
    for event in events:
        if stopped or event["query"] != len(queries) + 1 or (not started and event["event"] != "begin"):
            raise ValueError("event outside its PeTTa query")
        if event["event"] == "begin":
            if started:
                raise ValueError("unclosed PeTTa query")
            answers, output, started = Counter(), b"", True
        elif event["event"] == "effect":
            if event["channel"] != 0:
                raise ValueError("PeTTa output on an unexpected channel")
            output += bytes.fromhex(event["bytes"])
        elif event["event"] == "answer":
            names, parts = {}, []
            opaque = False
            for kind, value in event["value"]:
                if kind in ("symbol", "string"):
                    value = bytes.fromhex(value).decode("utf-8")
                elif kind == "big-integer":
                    kind, value = "integer", bytes.fromhex(value).decode("ascii")
                elif kind == "variable":
                    value = names.setdefault(value, len(names))
                elif kind == "boolean":
                    kind, value = "symbol", str(value)
                # The guest observes only space identity up to renaming.
                # Among opaque host values only GV_SPACE has that meaning.
                elif kind == "space" or (kind, value) == ("unobserved-grounded", 5):
                    if kind != "space":
                        has_space = opaque = True
                    kind, value = "space", ""
                elif kind.startswith("unobserved-"):
                    raise ValueError(f"unobserved PeTTa value {kind} {value}")
                parts.append((kind, value))
            if not parts or event["complete"] != (not opaque):
                raise ValueError("incomplete PeTTa answer")
            answers[tuple(parts)] += 1
        elif event["event"] == "end":
            # An explicit process exit abandons the current answers.
            # Check delivery of all preceding effects and host cleanup
            # independently. A mere interruption never qualifies.
            if request and request["query"] == event["query"]:
                exit_code = request["code"]
                if (event["output_ok"] is not False or event["cleanup_ok"] is not True or answers
                        or event["stop"] != (4 if exit_code == 2 else 1)):
                    raise ValueError("inconsistent PeTTa process exit")
                started, stopped = False, True
                queries.append((ProcessExit(exit_code), answers, output.decode("utf-8")))
                continue
            if not event["output_ok"] or not event["cleanup_ok"] or event["stop"] not in (0, 4):
                raise ValueError("incomplete PeTTa query frontier")
            started = False
            stopped = event["stop"] == 4
            queries.append((not stopped, Counter() if stopped else answers, output.decode("utf-8")))
        else:
            raise ValueError(f"unrecognized PeTTa observation {event['event']}")
    if request and exit_code is None:
        raise ValueError("PeTTa exit outside the observed query")
    status = exit_code if request else 2 if stopped else 0
    contract = 1 if request and exit_code != 2 else status
    skipped = final["queries_declared"] - len(queries)
    if (started or skipped < 0 or (skipped and not stopped) or final["queries_unsettled"] != skipped
            or final["values_complete"] != (not has_space) or final["dialect_exit"] != status
            or final["contract_exit"] != contract or ran.returncode != status):
        raise RuntimeError(f"incomplete PeTTa observations ({ran.returncode}, {ran.stderr[-200:]})")
    return queries


def log_path(work, path):
    try:
        key = str(path.resolve().relative_to(ROOT))
    except ValueError:
        key = f"{path.parent.name}_{path.name}"
    safe = re.sub(r"[^A-Za-z0-9_.-]", "_", key)
    return work / f"{safe}.jsonl"


@dataclass(frozen=True)
class Witness:
    path: Path
    digest: str
    answer: str


@dataclass(frozen=True)
class Comparison:
    fault: str = ""
    open_reason: str = ""
    used: Counter = None
    seen: object = None
    no_run: bool = False
    witness: Witness = None

    @property
    def agreed(self):
        return not self.fault and not self.open_reason


def fingerprint(text, asked):
    return hashlib.sha256((text + "\n" + asked).encode()).hexdigest()


def compared(cetta, program, prelude, path, work, budget, generated_paths=frozenset(), cached_seen=None,
             *, first=False, records=None):
    """Only generated inputs may be outside the definition. A timeout,
    malformed observation or missing evidence stays an explicit fault."""
    generated_input = path.resolve() in generated_paths
    witness = None
    try:
        text, asked = question(cetta, program, prelude, path)
    except NoSuchAtom as err:
        reason = f"unrepresented atom {err}"
        return Comparison(open_reason=reason) if generated_input else Comparison(fault=reason)
    except (RuntimeError, ValueError, UnicodeError, IndexError, KeyError, TypeError,
            OSError, subprocess.SubprocessError) as err:
        return Comparison(fault=f"guest input failed: {err}")
    try:
        found = answered(cetta, text, asked, budget, first=first, record=records is not None)
        if found.fault:
            if found.fault == NO_RUN and generated_input:
                return Comparison(open_reason=NO_RUN, no_run=True)
            return Comparison(fault=f"the definition: {found.fault}", no_run=found.fault == NO_RUN)
        said = observations(found)
        if records is not None:
            if not found.steps or not found.used:
                return Comparison(fault="the selected run has no recorded steps")
            digest = fingerprint(text, asked)
            location = records / f"{digest}.steps"
            with tempfile.NamedTemporaryFile(mode="w", dir=records, delete=False) as out:
                out.write(found.steps + "\n")
            Path(out.name).replace(location)
            witness = Witness(location, digest, found.answer)
    except NoSuchAtom as err:
        return Comparison(fault=f"unrepresented answer {err}")
    except (RuntimeError, ValueError, UnicodeError, IndexError, KeyError, TypeError,
            OSError, subprocess.SubprocessError) as err:
        return Comparison(fault=f"guest input or observation failed: {err}")
    try:
        seen = cached_seen if cached_seen is not None else by_engine(cetta, path, log_path(work, path))
    except Exception as err:
        return Comparison(fault=f"{ORACLE_NAME}: {err}")
    fault = agrees_all(said, seen)
    return Comparison(fault=fault, used=found.used, seen=seen, witness=witness)


def replayed(cetta, program, prelude, path, witness, budget):
    if witness is None:
        return "no saved choices"
    try:
        text, asked = question(cetta, program, prelude, path)
        if witness.digest != fingerprint(text, asked):
            return "the guest inputs or transforms changed before replay"
        record = Result(witness.answer, steps=witness.path.read_text().strip())
        return verify(cetta, text, asked, record, budget)
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as err:
        return f"step replay failed: {err}"


def generated(cetta, work, count):
    with tempfile.TemporaryDirectory(dir=work, prefix="generated-") as fresh:
        paths = generate_documents(cetta, Path(fresh), count)
        return [path.replace(work / path.name) for path in paths]


def generate_documents(cetta, work, count):
    source = work / f"generate_{LANG}.metta"
    forms = "\n".join(f'!(import! &self "{ROOT / file}")' for file in FORMS)
    source.write_text(f'''!(import! &self (library fs))
!(import! &self "{ROOT}/lib/definition_programs.metta")
{forms}
(= (each $forms $n) (if (== $n 0) done (let* (($name (format-args "{work}/generated-{{}}.metta" ($n)))
   ($_ (fs:write $name (programs:text $forms $n 4)))) (each $forms (- $n 1)))))
!(let $forms {ALL_FORMS} (each $forms {count}))
''')
    ran = call([cetta, "--quiet", "--lang", "petta", "--profile", "extended", source], 300)
    paths = [work / f"generated-{n}.metta" for n in range(1, count + 1)]
    if ran.returncode or not all(path.is_file() for path in paths):
        sys.exit(f"FAIL: no generated programs: {ran.stdout[-500:]}{ran.stderr[-500:]}")
    return paths


def float_controls(work):
    """Extra programs compared against the same oracle, and calls that must have no derivation."""
    examples = {
        "decimals": "!(+ 0.1 0.2)",
        "integer-first": "!(+ 9007199254740993 1.0)",
        "tie-up": "!(+ 9007199254740994.0 1)",
        "below-half": "!(+ 1.0 5.551115123125783e-17)",
        "above-half": "!(+ 1.0 1.6653345369377348e-16)",
        "negative": "!(+ 0.0 -3)",
        "cancel": "!(+ -1.5 1.5)",
        "negative-zeros": "!(+ -0.0 -0.0)",
        "positive-zero": "!(+ 0 -0.0)",
        "negative-zero": "!(+ -0.0 0)",
        "far-apart": "!(+ -5.0e-324 1.0)",
        "subnormal": "!(+ 5.0e-324 5.0e-324)",
        "normal-boundary": "!(+ 2.2250738585072014e-308 -5.0e-324)",
        "carry-overflow": "!(+ 1.7976931348623157e308 9.9792015476736e291)",
        "negative-overflow": "!(+ -1.7976931348623157e308 -1.7976931348623157e308)",
        "nested": "!(+ (+ 1.25 -2) 1.0)",
        "output": "!(println! (+ 5.0e-324 0))",
        "wide-output": "!(println! (+ 10000000000000000.0 2))",
        "typed": "(: copy (-> Number Number))\n(= (copy $x) $x)\n!(copy (+ -1.5 0))",
        "kind": "!(get-metatype 1.0)",
        "mixed-difference": "!(- 8 (/ 4 6.4))",
        "mixed-product": "!(+ 2 (* 3 5.5))",
        "round-down-to-zero": "!(* -5.0e-324 0.5)",
        "round-up-to-even": "!(/ 1.5e-323 2.0)",
        "divide-by-three": "!(/ 2.0 3)",
        "whole-quotient": "!(/ 6 3)",
        "quotient-and-remainder": "!(/ -5 2)\n!(% -5 2)\n!(% 5 -2)",
        "integer-neighbor": "!(== 9007199254740993 9007199254740992.0)",
        "nested-equality": "!(== (a 1.0 -0.0) (a 1 0))",
    }
    operators = ["-", "*", "/", "<", "=="]
    if LANG == "he":
        operators.extend([">", "<=", ">="])
    else:
        examples["rank"] = "!(sort-atom (a 1.0))"
        examples["negative-index"] = "!(index-atom (a b) -1.5)"
        examples["zero-index"] = "!(index-atom (a b) -0.0)"
    examples.update({f"mixed-{i}": f"!({op} 1 1.0)" for i, op in enumerate(operators)})
    absence_cases = {"floating-remainder": "!(% 1 1.0)"}
    if LANG == "he":
        absence_cases["nonfinite"] = "!(+ (+ 1.7976931348623157e308 1.7976931348623157e308) 1)"
    else:
        examples["subtract-index"] = "!(index-atom (a b) 1.5)"

    def write(cases):
        paths = []
        for label, source in cases.items():
            path = work / f"{LANG}-binary64-{label}.metta"
            path.write_text(source + "\n")
            paths.append(path)
        return paths

    return write(examples), write(absence_cases)


def has_no_answer(cetta, program, prelude, path, budget):
    # A reader failure, cutoff or PeTTa execution error cannot establish this.
    text, asked = question(cetta, program, prelude, path)
    return run(cetta, text, asked, budget, first=True).fault == NO_RUN


def import_controls(cetta, work, program, prelude, budget):
    """Source observations and the effects, scope and identity of imported forms."""
    base = work / "petta-imports"
    (base / "inner").mkdir(parents=True, exist_ok=True)

    def write(name, source):
        path = base / f"{name}.metta"
        path.write_text(source + "\n", encoding="utf-8")
        return path

    write("guest-source", '(token x)\n(= (square $v) (* $v $v))\n!(println! loaded)\n'
          '(= (ordered) (sort-atom (z-source-name a-source-name)))')
    write("inner/dependency", '!(import! &self sibling)\n!(println! inner)')
    write("inner/sibling", '(= (where) child)')
    write("sibling", '(= (where) parent)')
    write("inner/broken", '!(println! before)\n!(import! &self no-such-source)\n!(println! after)')
    write("back", '!(import! &self cycle)\n(= (available) yes)')
    write("lib_datastructures", '(= (empty-queue) shadow)')
    examples = [
        write("repeated", '!(import! &self guest-source)\n!(import! &self "guest-source.metta")\n'
              '!(collapse (match &self (token $x) $x))\n!(square 3)\n!(ordered)'),
        write("nested", '!(import! &self "inner/dependency")\n!(import! &self sibling)\n!(where)'),
        write("cycle", '!(import! &self back)\n!(available)'),
        write("broken", '!(import! &self "inner/broken")'),
        write("library", '!(import! &self (library lib_datastructures))\n!(empty-queue)'),
        write("local", '!(import! &self lib_datastructures)\n!(empty-queue)'),
        write("missing-library", '!(import! &self (library guest-source))'),
        write("unreached", '!(if False (import! &self no-such-source) True)'),
        write("partial", '!(import! &self)'),
    ]
    # Removing a positive or a negative observation must leave the question
    # open. In particular it must never derive the stopped run by default.
    for path, premise in ((examples[0], "FileLookup"), (examples[0], "FileBody"),
                          (examples[6], "FileLookup")):
        if not missing_observation(cetta, program, prelude, path, budget, premise):
            sys.exit(f"FAIL: {path.name} without {premise} should have no derivation")
    return examples


def add_arguments(parser):
    pass


def configure(options):
    pass


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("cetta")
    parser.add_argument("work", type=Path)
    parser.add_argument("programs", nargs="*", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--budget", type=int, default=300_000_000)
    parser.add_argument("--replay-budget", type=int, default=10_000_000_000_000,
                        help="work for replaying a complete sequence of native choices")
    parser.add_argument("--probe", action="store_true", help="compare a first answer without asserting uniqueness")
    parser.add_argument("--compiled", type=Path, help="read a previously compiled guest program")
    parser.add_argument("--record", action="store_true", help="retain and verify every agreed path")
    parser.add_argument("--generated", type=int, default=0)
    parser.add_argument("--every-clause", action="store_true")
    parser.add_argument("--float-controls", action="store_true",
                        help="include the binary64 controls even with explicit programs")
    parser.add_argument("--import-controls", action="store_true",
                        help="include source lookup controls even with explicit programs")
    add_arguments(parser)
    options = parser.parse_args()
    if options.jobs <= 0 or options.budget <= 0 or options.replay_budget <= 0 or options.generated < 0:
        parser.error("jobs and budgets must be positive, generated count must be nonnegative")
    if options.probe and options.every_clause:
        parser.error("clause removal needs exhaustive results")
    configure(options)
    cetta, work = str(Path(options.cetta).resolve()), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    program = load_program(cetta, work, options.compiled)
    image = dispatch(program)
    own = read_signature(cetta, PAGE).clauses
    prelude = atoms_of(cetta, PRELUDE)
    paths = [path.resolve() for path in options.programs] or [
        path.resolve() for folder in PROGRAMS for path in sorted(folder.glob("*.metta"))]
    gen_paths = set()
    if options.generated:
        made = [p.resolve() for p in generated(cetta, work, options.generated)]
        gen_paths.update(made)
        paths += made
    floats, absence_cases = float_controls(work) if not options.programs or options.float_controls else ([], [])
    sources = (import_controls(cetta, work, program, prelude, options.budget)
               if not options.programs or options.import_controls else [])
    controls = floats + sources
    if not paths:
        parser.error("no guest programs found")
    failed, rests, seen_cache, left_open, witnesses = 0, {}, {}, [], {}
    agreed = opened = replayed_count = 0
    with tempfile.TemporaryDirectory(dir=work) as staging, ThreadPoolExecutor(options.jobs) as pool:
        records = None
        if options.record or not options.probe:
            records = work / "steps" if options.record else Path(staging)
            records.mkdir(exist_ok=True)
        for path, result in zip(paths + controls, pool.map(
                lambda path: compared(cetta, program, prelude, path, work, options.budget, gen_paths,
                                      first=options.probe, records=records), paths + controls)):
            if result.fault or (result.open_reason and path in controls):
                failed += 1
                print(f"FAIL {path.parent.name}/{path.name}: {result.fault or result.open_reason}"[:1500], flush=True)
            elif result.open_reason:
                opened += 1
                left_open.append(path)
                print(f"OPEN {path.parent.name}/{path.name}: {result.open_reason}", flush=True)
            else:
                agreed += int(path not in controls)
                rests[path] = Counter({name: count for name, count in result.used.items() if name in image.sites})
                witnesses[path] = result.witness
                seen_cache[path] = result.seen
        absences = 0
        for path in absence_cases:
            if has_no_answer(cetta, program, prelude, path, options.budget):
                absences += 1
            else:
                failed += 1
                print(f"FAIL {path.name}: expected a complete search with no answer", flush=True)
        # Cover the original programs first, then any additional clauses used by the controls.
        chosen, seen_clauses, regular_clauses = [], set(), set()
        for path in sorted(rests, key=lambda path: (path in controls, rests[path].total())):
            clauses = own & rests[path].keys()
            if records is not None and not clauses:
                failed += 1
                print(f"FAIL {path.name}: no authored clause in the recorded run", flush=True)
            if options.record or not seen_clauses.issuperset(clauses):
                chosen.append(path)
                seen_clauses.update(clauses)
                if path not in controls:
                    regular_clauses.update(clauses)
        extra = sum(path in controls for path in chosen)
        extra_replayed = 0
        for path, reason in zip(chosen, pool.map(
                lambda path: replayed(cetta, program, prelude, path, witnesses[path],
                                      options.replay_budget), chosen)):
            if reason:
                failed += 1
                print(f"FAIL {path.parent.name}/{path.name}: {reason}", flush=True)
            elif path in controls:
                extra_replayed += 1
            else:
                replayed_count += 1
        if floats:
            print(f"Binary64 controls: {sum(path in rests for path in floats)}/{len(floats)} agree, "
                  f"{absences}/{len(absence_cases)} negative controls completed with no answer", flush=True)
        if sources:
            print(f"{sum(path in rests for path in sources)}/{len(sources)} import controls agree, "
                  "source omission and lookup checks passed", flush=True)
        if controls and records is not None:
            print(f"{extra_replayed}/{extra} control paths replayed covering "
                  f"{len(seen_clauses - regular_clauses)} more clauses", flush=True)
        if records is not None:
            print(f"{replayed_count}/{len(chosen) - extra} programs replayed, covering {len(regular_clauses)} clauses", flush=True)
        if options.every_clause and not failed:
            places = [name for name in image.sites if name in own]
            few = max(1, options.budget // 10)
            ordered_agreed = sorted(rests, key=lambda path: rests[path].total())

            def noticed(name):
                rest = without(program, name)
                folder = work / f"without-{name}"
                folder.mkdir(exist_ok=True)
                using = [path for path in ordered_agreed if name in rests[path]]
                others = [path for path in ordered_agreed if name not in rests[path] and rests[path].total() < few // 100]
                for path in using + left_open + absence_cases + others:
                    if path in absence_cases:
                        text, asked = question(cetta, rest, prelude, path)
                        positive = run(cetta, text, asked, options.budget, first=True)
                        if positive.answer and not positive.fault:
                            observations(positive)
                            return True
                        continue
                    probe_budget = options.budget if path in rests and rests[path].total() >= few // 100 else few
                    res = compared(cetta, rest, prelude, path, folder, probe_budget, gen_paths,
                                   cached_seen=seen_cache.get(path))
                    # Budget exhaustion, a reader error or a failed oracle
                    # comparison cannot establish that the clause matters.
                    if path in left_open:
                        if res.seen is not None:
                            return True
                    elif res.no_run or (res.seen is not None and res.fault):
                        return True
                return False

            missed = 0
            for name, good in zip(places, pool.map(noticed, places)):
                if not good:
                    failed += 1
                    missed += 1
                    print(f"FAIL: no conclusive difference after removing {name}", flush=True)
            print(f"{len(places) - missed}/{len(places)} clauses noticed when removed", flush=True)
    if failed:
        sys.exit(f"FAIL: {failed} differences ({agreed} agreed, {opened} left open, {replayed_count} paths replayed)")
    label = "FIRST ANSWER PROBE" if options.probe else "PASS"
    print(f"{label}: {len(paths)} programs checked, {agreed} agree with {ORACLE_NAME}, "
          f"{opened} left open, {replayed_count} paths replayed")


if __name__ == "__main__":
    main()
