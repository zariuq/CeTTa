#!/usr/bin/env python3
"""The definition of HE beside an HE reference binary.

    check_he_definition.py CETTA WORK --he-reference PATH [--he-library FILE] [--jobs N] [--generated N] [--every-clause] [--float-controls] [PROGRAM ...]

check_petta_definition.py with langdef/definitions/ho/HE.module, its prelude and the
programs of tests/definitions/he, tests/definitions/beyond/he,
tests/definitions/beyond/he/open and tests/definitions/open/he.  The HE reference
binary is passed with --he-reference PATH (or the HE_METTA_BIN environment variable).
A result Empty is none.  An error whose message the definition does not state has the
word unstated! in its place, and agrees with every message.
"""

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import check_petta_definition as check

check.__doc__ = __doc__
check.LANG = "he"
check.ORACLE_NAME = "HE"
check.PAGE = check.ROOT / "langdef/definitions/ho/HE.module"
check.PRELUDE = check.PAGE.with_name("HE.prelude.metta")
check.PROGRAMS = (check.FIXTURES / "he", check.FIXTURES / "beyond/he",
                  check.FIXTURES / "beyond/he/open", check.FIXTURES / "open/he")
check.FORMS = ["langdef/definitions/HE.forms.metta"]
check.ALL_FORMS = "(he:forms)"

HE_REFERENCE = ""
LIBRARY = ()
HE_REV = "dba95a17a2d8c51f3d7fcfd0917af3fdc585fa05"
LIBRARY_HASH = "3d4e0d33e066a31c7cf91e668a362eb80f9a02b0fe70530b8860be05918d91b4"
SPACE_RE = re.compile(r'ModuleSpace\(GroundingSpace-[^)]+\)|GroundingSpace-[^\s()\[\],"]+')


def printed(term, bound):
    """println! writes a text without its quotes."""
    parts = check.tokens(term, {}, bound)
    return (parts[0][1] if parts[0][0] == "string" else check.shown(parts)) + "\n"


def blind(parts):
    """A space is observed as a space, &self too."""
    return tuple(("space", "") if kind == "space" or (kind, value) == ("symbol", "&self") else (kind, value)
                 for kind, value in parts)


def renamed(text):
    """The lines of a text, with their variables numbered as they come."""
    def line(one, names):
        return re.sub(r"\$[^\s()]+", lambda found: names.setdefault(found.group(), f"$V{len(names)}"), one)
    return [line(one, {}) for one in text.split("\n")]


def after(parts, at):
    """The place behind the atom that begins at a place."""
    left = 1
    while left:
        left += (parts[at][1] if parts[at][0] == "expression" else 0) - 1
        at += 1
    return at


def fits(ours, theirs):
    here = there = 0
    while here < len(ours) and there < len(theirs):
        if ours[here] == ("symbol", "unstated!"):
            there = after(theirs, there)
        elif ours[here] == theirs[there]:
            there += 1
        else:
            return False
        here += 1
    return here == len(ours) and there == len(theirs)


def agrees_answers(ours_answers, theirs_answers):
    empty = (("symbol", "Empty"),)
    left = [answer for answer in Counter(theirs_answers).elements() if answer != empty]
    for answer in sorted((one for one in Counter(ours_answers).elements() if one != empty),
                         key=lambda one: ("symbol", "unstated!") in one):
        found = next((other for other in left if fits(answer, other)), None)
        if found is None:
            return False
        left.remove(found)
    return not left


def agrees(ours, theirs):
    return ours[0] == theirs[0] and renamed(ours[2]) == renamed(theirs[2]) and agrees_answers(ours[1], theirs[1])


def agrees_all(said, seen):
    if len(said) != len(seen):
        return f"{len(said)} queries by the definition, {len(seen)} by {check.ORACLE_NAME}"
    for number, (ours, theirs) in enumerate(zip(said, seen), 1):
        if ours[0] != theirs[0] or not agrees_answers(ours[1], theirs[1]):
            return f"query {number}: the definition {ours}, {check.ORACLE_NAME} {theirs}"
    ours_out = "".join(query[2] for query in said)
    theirs_out = "".join(query[2] for query in seen)
    if renamed(ours_out) != renamed(theirs_out):
        return f"output: the definition {ours_out!r}, {check.ORACLE_NAME} {theirs_out!r}"
    return ""


# ── Parsing HE reference stdout ──────────────────────────────────────────────

def _unescape_string(token):
    try:
        return json.loads(token)
    except Exception:
        return bytes(token[1:-1], "utf-8").decode("unicode_escape")


def parse_he_atom(text, names):
    """Parse one HE atom printed by the HE reference executable into prefix tokens."""
    i, n, toks = 0, len(text), []
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        if ch in "()":
            toks.append((ch, i))
            i += 1
            continue
        if ch == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                elif text[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            toks.append((text[i:j], i))
            i = j
            continue
        match = SPACE_RE.match(text, i)
        if match:
            toks.append(("__SPACE__", i))
            i = match.end()
            continue
        j = i
        while j < n and not text[j].isspace() and text[j] not in '()"':
            j += 1
        toks.append((text[i:j], i))
        i = j

    pos = 0

    def parse_one():
        nonlocal pos
        if pos >= len(toks):
            raise ValueError(f"unexpected end of atom {text!r}")
        tok, _ = toks[pos]
        pos += 1
        if tok == "(":
            items, starts = [], []
            while pos < len(toks) and toks[pos][0] != ")":
                starts.append(toks[pos][1])
                items.append(parse_one())
            if pos >= len(toks):
                raise ValueError(f"unclosed expression in {text!r}")
            end_pos = toks[pos][1]
            pos += 1
            # HE prints unquoted multi-word Symbol error messages as the third item of (Error ...).
            if len(items) > 3 and items[0] == [("symbol", "Error")]:
                items = [items[0], items[1], [("symbol", text[starts[2]:end_pos].strip())]]
            return [("expression", len(items))] + sum(items, [])
        if tok == ")":
            raise ValueError(f"unexpected ')' in {text!r}")
        if tok == "__SPACE__":
            return [("space", "")]
        if tok.startswith('"'):
            return [("string", _unescape_string(tok))]
        if tok.startswith("$"):
            return [("variable", names.setdefault(tok, len(names)))]
        if re.fullmatch(r"-?[0-9]+", tok):
            return [("integer", tok)]
        if check.FLOAT.fullmatch(tok) or tok in ("inf", "-inf"):
            return [("float64", check.float_bits(tok))]
        return [("symbol", tok)]

    result = parse_one()
    if pos != len(toks):
        raise ValueError(f"trailing tokens in {text!r}")
    return tuple(result)


def parse_he_result_line(line):
    """Parse a `[a1, a2, ...]` result line from the HE reference executable, or return None."""
    stripped = line.strip()
    if not (stripped.startswith("[") and stripped.endswith("]")):
        return None
    inner = stripped[1:-1]
    if not inner:
        return Counter()
    parts, depth, in_str, esc, start, i, n = [], 0, False, False, 0, 0, len(inner)
    while i < n:
        ch = inner[i]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    return None
            elif ch == "," and depth == 0 and inner[i:i + 2] == ", ":
                parts.append(inner[start:i])
                i += 2
                start = i
                continue
        i += 1
    if in_str or depth != 0:
        return None
    parts.append(inner[start:])
    answers = Counter()
    for part in parts:
        part = part.strip()
        if not part:
            return None
        try:
            answers[parse_he_atom(part, {})] += 1
        except ValueError:
            return None
    return answers


def _has_top_error(answers):
    return any(len(atom) >= 2 and atom[0][0] == "expression" and atom[1] == ("symbol", "Error")
               for atom in answers)


def by_engine(cetta, path, log):
    expected_queries = sum(1 for tree in check.atoms_of(cetta, path) if tree and tree[0] == "run")
    ran = subprocess.run([HE_REFERENCE, str(path)], capture_output=True, text=True, cwd=check.ROOT, timeout=60)
    if ran.returncode != 0:
        raise RuntimeError(f"HE reference exited {ran.returncode}: {ran.stderr[-300:]}")
    raw = ran.stdout.splitlines()
    if expected_queries == 0:
        if raw:
            raise RuntimeError(f"unexpected HE output in a document without queries {raw[-1][:200]!r}")
        return []
    parsed_last = parse_he_result_line(raw[-1]) if raw else None
    if parsed_last is None:
        raise RuntimeError(f"could not parse HE reference output: {ran.stdout[-300:]!r} {ran.stderr[-200:]!r}")
    if not _has_top_error(parsed_last):
        if len(raw) < expected_queries:
            raise RuntimeError("HE result stream ended before all declared queries")
        res_lines = raw[-expected_queries:]
        out_lines = raw[:-expected_queries]
        results = [parse_he_result_line(line) for line in res_lines]
        if any(res is None for res in results):
            raise RuntimeError(f"failed to parse {expected_queries} result lines from HE reference")
    else:
        results = [parsed_last]
        idx = len(raw) - 2
        while idx >= 0 and len(results) < expected_queries:
            parsed = parse_he_result_line(raw[idx])
            if parsed is None or _has_top_error(parsed):
                break
            results.append(parsed)
            idx -= 1
        results.reverse()
        out_lines = raw[:idx + 1]
    output = ("\n".join(out_lines) + "\n") if out_lines else ""
    queries = [(True, answers, "") for answers in results]
    if queries and output:
        queries[-1] = (queries[-1][0], queries[-1][1], output)
    return queries


def library_rows(options):
    """Supply the public source as input, independent of the oracle's replies."""
    if options.he_library:
        raw = Path(options.he_library).read_bytes()
    else:
        repo = Path(os.environ.get("CETTA_HE_ROOT", check.ROOT.parent / "hyperon-experimental"))
        blob = HE_REV + ":lib/src/metta/runner/stdlib/stdlib.metta"
        result = subprocess.run(["git", "-C", repo, "cat-file", "blob", blob],
                                capture_output=True)
        if result.returncode:
            sys.exit(f"FAIL: supply the HE library at {HE_REV} with --he-library")
        raw = result.stdout
    if hashlib.sha256(raw).hexdigest() != LIBRARY_HASH:
        sys.exit(f"FAIL: the HE library differs from the source at {HE_REV}")
    parser = os.environ.get("CETTA_ENGINE", str(Path(options.cetta).resolve()))
    parsed = check.call([parser, "--lang", "he", "--print-syntax", "atoms", "/dev/stdin"],
                        60, input=raw.decode("utf-8"))
    if parsed.returncode:
        sys.exit(f"FAIL: HE library syntax: {parsed.stderr[-300:]}")
    rows = check.trees(parsed.stdout)
    if len(rows) != 303 or any(not row or row[0] == "run" for row in rows):
        sys.exit("FAIL: incomplete observable library")
    return rows


def file_requests(rows):
    """Literal names in the syntax. Only the definition decides which calls run."""
    pending = list(rows)
    while pending:
        node = pending.pop()
        if not isinstance(node, list):
            continue
        pending.extend(node)
        if len(node) != 3 or node[0] != ["sym", '"import!"']:
            continue
        name = node[2]
        if len(name) == 2 and name[0] in ("sym", "str"):
            yield name


def module_sources(writer, cetta, path):
    """Supply file identities and closed source forms for local HE modules."""
    root = path.resolve()
    files = {root: '("Word" ("&self"))'}
    pending = [(root, writer.inputs)]
    seen = set()
    while pending:
        source, rows = pending.pop()
        for operand in file_requests(rows):
            name = json.loads(operand[1])
            # A local HE module name is a single component. A path, an
            # extension or a catalog request must not gain a local meaning
            # just because it happens to name a readable file.
            if not re.fullmatch(r"[A-Za-z0-9_-]+", name):
                continue
            key = (source, *operand)
            if key in seen:
                continue
            seen.add(key)
            try:
                target = (source.parent / (name + ".metta")).resolve(strict=True)
            except (OSError, RuntimeError):
                continue
            if not target.is_file():
                continue
            if target not in files:
                ident = f'("ModuleKey" {writer.number(len(files))})'
                files[target] = ident
                try:
                    imported = check.atoms_of(cetta, target)
                    forms = writer.forms(imported)
                except (check.NoSuchAtom, RuntimeError, OSError, UnicodeError):
                    continue
                yield check.Fact(f"ModuleBody{len(files)}", "moduleForms", (ident,), (forms,))
                pending.append((target, imported))
            yield check.Fact(f"ModuleName{len(seen)}", "source",
                             (files[source], writer.atom(operand, {})), (files[target],))


def source_facts(writer, cetta, path):
    # The index distinguishes repeated occurrences and every row has
    # its own scope, even when two of the underlying terms are equal.
    for i, row in enumerate(LIBRARY):
        yield check.Fact(f"PublicRow{i}", "libraryRow", (writer.number(i),),
                         (writer.entry(row), writer.number(i + 1)))
    yield check.Fact("PublicEnd", "libraryEnd", (writer.number(len(LIBRARY)),), ())
    yield from module_sources(writer, cetta, path)
    yield from writer.spelling_facts()


def import_controls(cetta, work, program, prelude, budget):
    """Alias and transitive visibility, load-once effects and incomplete evidence."""
    base = work / "he-imports"
    base.mkdir(exist_ok=True)

    def write(name, source):
        path = base / f"{name}.metta"
        path.write_text(source + "\n", encoding="utf-8")
        return path

    write("leaf", '(= (plus2 $x) (+ $x 2))\n(value leaf)\n!(println! "loading leaf")')
    write("middle", '!(import! &self leaf)\n!(assertEqual (plus2 2) 4)\n'
          '(= (through $x) (plus2 $x))\n(value middle)')
    links = write("links", """!(import! &mod middle)
!(through 1)
!(match &mod (value $x) $x)
!(match &self (value $x) $x)
!(import! &self middle)
!(through 1)
!(import! &self leaf)
!(import! &self middle)
!(collapse (match &self (value $x) $x))
!(get-atoms &self)""")
    simple = write("direct", '!(import! &m leaf)\n! &m\n!(match &m (value $x) $x)')
    for premise in ("ModuleBody", "ModuleName"):
        if not check.missing_observation(cetta, program, prelude, simple, budget, premise):
            sys.exit(f"FAIL: imported code ran without {premise}")
    illegal = write("invalid", '!(import! &self "leaf.metta")')
    if not check.has_no_answer(cetta, program, prelude, illegal, budget):
        sys.exit("FAIL: a path was given the meaning of an HE module name")
    return [simple, links]


def add_arguments(parser):
    parser.add_argument("--he-library", default=os.environ.get("CETTA_HE_LIBRARY"),
                        help="HE stdlib.metta at the pinned revision")
    parser.add_argument(
        "--he-reference",
        default=os.environ.get("HE_METTA_BIN", ""),
        help="Path to the HE reference executable (or set HE_METTA_BIN).",
    )


def configure(options):
    global HE_REFERENCE, LIBRARY
    ref = options.he_reference
    if not ref:
        sys.exit("FAIL: pass --he-reference PATH or set HE_METTA_BIN to the HE reference executable")
    ref_path = Path(ref).expanduser().resolve()
    if not ref_path.is_file():
        sys.exit(f"FAIL: HE reference executable not found: {ref}")
    HE_REFERENCE = str(ref_path)
    LIBRARY = library_rows(options)


check.printed = printed
check.blind = blind
check.agrees = agrees
check.agrees_all = agrees_all
check.by_engine = by_engine
check.add_arguments = add_arguments
check.configure = configure
check.source_facts = source_facts
check.import_controls = import_controls

if __name__ == "__main__":
    check.main()
