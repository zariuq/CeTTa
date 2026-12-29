"""Embed named declarations and adapt the .module lexer to byte input."""
from pathlib import Path
import sys


def emit(name, data):
    print(f"static const unsigned char {name}[] = {{")
    for start in range(0, len(data), 24):
        print("    " + ", ".join(map(str, data[start:start+24])) + ",")
    print("    0\n};")


def premise_operators(path):
    """Keep literal judgment calls distinct from Transform premise forms."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
    from gslt2parse_schema_v1 import StringLiteral, Symbol, parse_sexprs

    definitions = parse_sexprs(path.read_text(encoding="utf-8"), source=str(path))
    [words] = [row[2] for row in definitions if isinstance(row, tuple) and len(row) == 3
               and row[:2] == (Symbol("="), (Symbol("gslt:premise-operators"),))]
    if not words or not all(isinstance(s, StringLiteral) and s.text and "\0" not in s.text for s in words):
        raise ValueError("expected literal premise operator names")
    emit("premise_operators", b"".join(s.text.encode("utf-8") + b"\0" for s in words))


def byte_set(values):
    return '["' + ''.join(f'\\x{b:02x}' for b in values) + '"]'


def byte_choice(sequences):
    """Share equal UTF-8 continuation languages in Cesta byte classes."""
    tails = {}
    for row in sorted(sequences):
        tails.setdefault(row[0], set()).add(row[1:])
    groups = {}
    for start, suffixes in tails.items():
        groups.setdefault(frozenset(suffixes), []).append(start)
    alternatives = []
    for suffixes, starts in groups.items():
        prefix = byte_set(starts)
        alternatives.append(prefix if suffixes == {b''} else prefix + ' ' + byte_choice(suffixes))
    return '(' + ' | '.join(alternatives) + ')'


def lexical_rules(path):
    """Translate the host's .module and documented BNFC lexical declarations."""
    root = Path(__file__).resolve().parents[2]
    sys.path.insert(0, str(root / "tools"))
    from gslt2parse_schema_v1 import StringLiteral, Symbol, parse_sexprs

    definitions = {}
    for expr in parse_sexprs(path.read_text(encoding="utf-8"), source=str(path)):
        match expr:
            case (Symbol("="), (Symbol(name),), body) if name in {"gslt:id-initial", "gslt:id-suffix", "gslt:module-trivia"}:
                if name in definitions:
                    raise ValueError(f"duplicate alphabet declaration {name}")
                definitions[name] = body

    def points(expr, initial=None):
        match expr:
            case (Symbol("rx-alt"), left, right):
                return points(left, initial) | points(right, initial)
            case (Symbol("rx-range"), (Symbol("cp"), int(a)), (Symbol("cp"), int(b))) if 0 <= a <= b <= 0x10ffff:
                return set(range(a, b + 1))
            case (Symbol("rx-char"), (Symbol("cp"), int(c))):
                return {c}
            case (Symbol("gslt:id-initial"),) if initial is not None:
                return initial
        raise ValueError(f"unsupported module alphabet expression {expr!r}")

    initial = points(definitions["gslt:id-initial"])
    suffix = points(definitions["gslt:id-suffix"], initial)
    first, rest = (byte_choice(chr(c).encode("utf-8") for c in alphabet)
                   for alphabet in (initial, suffix))
    trivia = definitions["gslt:module-trivia"]
    if not isinstance(trivia, StringLiteral):
        raise ValueError("the module trivia declaration must be a string")
    rules = [trivia.text, f"token Ident {first} {rest}* ;"]

    def quoted(expr):
        match expr:
            case (Symbol("rx-seq"), left, right):
                return f"({quoted(left)} {quoted(right)})"
            case (Symbol("rx-alt"), left, right):
                return f"({quoted(left)} | {quoted(right)})"
            case (Symbol("rx-star"), part):
                return f"({quoted(part)})*"
            case (Symbol("rx-char"), (Symbol("cp"), int(c))):
                return byte_choice([chr(c).encode("utf-8")])
            case (Symbol("rx-minus"), Symbol("rx-any"), exceptions):
                # The input is checked as UTF-8 before lexing. A character
                # occupies one scalar, even inside a quoted Char token.
                excluded = points(exceptions)
                if not excluded <= set(range(128)):
                    raise ValueError("non-ASCII exception in quoted token")
                choices = [byte_set(c for c in range(128) if c not in excluded)]
                tail = byte_set(range(0x80, 0xc0))
                for length, (lo, hi) in enumerate(((0xc2, 0xe0), (0xe0, 0xf0), (0xf0, 0xf5)), 1):
                    choices.append(byte_set(range(lo, hi)) + (" " + tail) * length)
                return "(" + " | ".join(choices) + ")"
        raise ValueError(f"unsupported quoted token expression {expr!r}")

    policy = root / "langdef/bnf/bnfc_lexical_policy_v1.metta"
    [document] = parse_sexprs(policy.read_text(encoding="utf-8"), source=str(policy))
    markers = {"bnfc-v1:quoted-string": "String", "bnfc-v1:quoted-char": "Char"}
    for row in document[-1][1:]:
        match row:
            case (Symbol("rule"), _, (Symbol("head"), (Symbol("metta-equation"), (Symbol(name),), body)), (Symbol("body"),)) if name in markers:
                rules.append(f"token {markers.pop(name)} {quoted(body)} ;")
    if markers:
        raise ValueError(f"missing documented lexical declarations {sorted(markers)}")
    return ("\n" + "\n".join(rules) + "\n").encode("ascii")


def byte_grammar(grammar, identifiers):
    # BNFC uses Unicode scalars, Cesta uses bytes. In valid UTF-8 only C2 BB
    # denotes the closing delimiter. Keep every other multi-byte spelling.
    source = """'«' (char - ["»"])* '»'""".encode()
    target = b'{"\xc2\xab"} ((char - ["\xc2"]) | \'\xc2\' (char - ["\xbb"]))* {"\xc2\xbb"}'
    if grammar.count(source) != 1:
        raise ValueError("review the QuotedName lexical rule for the byte lexer")
    return grammar.replace(source, target) + lexical_rules(identifiers)


inputs = {name: Path(file) for name, file in (arg.split("=", 1) for arg in sys.argv[1:])}
identifiers = inputs.pop("identifiers", Path(__file__).resolve().parents[2] / "lib/gslt/syntax/identifiers.metta")
for name, path in inputs.items():
    if name == "premises":
        premise_operators(path)
        continue
    data = path.read_bytes()
    emit(name, data)
    if name == "module_source":
        emit("module_grammar", byte_grammar(data, identifiers))
