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


def token_rules(reader):
    """Use the authored Reg grammar, alphabet and regular-language wiring."""
    root = Path(__file__).resolve().parents[2]
    sys.path.insert(0, str(root / "tools"))
    from gslt2parse_schema_v1 import Symbol, Variable, parse_sexprs
    from json import dumps

    def document(path):
        [doc] = parse_sexprs(path.read_text(encoding="utf-8"), source=str(path))
        return doc

    def items(node):
        while node != Symbol("LNil"):
            constructor, item, node = node
            if constructor != Symbol("LCons"):
                raise ValueError(f"expected a list in the token declaration, saw {constructor}")
            yield item

    grammar = ["entrypoints Reg;"]
    for _, _, row in items(document(reader)[2]):
        if row[0] == Symbol("LbnfRuleV1") and row[2].text.rstrip("0123456789") == "Reg":
            fields = (dumps(t.text) if k == Symbol("LbnfTerminalV1") else t.text for k, t in items(row[3]))
            grammar.append(f"{row[1].text} . {row[2].text} ::= {' '.join(fields)} ;")
        if row[0] == Symbol("LbnfCoercionsV1") and row[1].text == "Reg":
            grammar.append(f"coercions Reg {row[2]};")
    emit("token_grammar", "\n".join(grammar).encode("ascii") + lexical_rules(identifiers))

    def equations(name):
        for row in document(root / "langdef/bnf" / name)[-1][1:]:
            _, _, (_, (_, key, pattern)), body = row
            if body != (Symbol("body"),):
                raise ValueError("the token presentation has a conditional equation")
            yield key, pattern

    classes = {key[0]: expr for key, expr in equations("bnfc_lexical_policy_v1.metta")
               if len(key) == 1 or key[1] in (Variable("policy"), Symbol("bnfc-documented"))}

    def term(expr):
        match expr:
            case Symbol("rx-any"):
                return "{.kind=RX_ANY}"
            case (Symbol("rx-range"), (Symbol("cp"), lo), (Symbol("cp"), hi)):
                return f"{{.kind=RX_RANGE,.lo={lo},.hi={hi}}}"
            case (Symbol("rx-char"), (Symbol("cp"), cp)):
                return f"{{.kind=RX_RANGE,.lo={cp},.hi={cp}}}"
            case (Symbol("rx-alt" | "rx-seq" as op), x, y):
                name = "RX_ALT" if op == "rx-alt" else "RX_SEQ"
                return f"{{.kind={name},.a=&(const Rx){term(x)},.b=&(const Rx){term(y)}}}"
            case (Symbol("rx-star"), x):
                return f"{{.kind=RX_STAR,.a=&(const Rx){term(x)}}}"
            case (key, *_) if key in classes:
                return term(classes[key])
        raise ValueError(f"unsupported lexical policy {expr}")
    for key in ("letter", "digit", "upper", "lower", "any", "ident"):
        print(f"static const Rx rx_{key} = {term(classes[Symbol('bnfc-v1:' + key)])};")

    # The ports of a compound regular expression are 0,1. Its children's
    # ports are 2,3 and 4,5. Keep the epsilon edges from the presentation.
    def port(endpoint):
        direction, path = endpoint
        offset = 0 if path == Variable("path") else (4 if path[-1] == Symbol("right") else 2)
        return offset + {Symbol("rn-in"): 0, Symbol("rn-out"): 1}[direction]

    heads = {Symbol("rx-alt"): "RX_ALT", Symbol("rx-seq"): "RX_SEQ", Symbol("rx-star"): "RX_STAR"}
    print("static const Wiring wiring[] = {")
    for key, value in equations("regular_token_value_compiler_v1.metta"):
        if key[0] != Symbol("rtv1:edges") or not isinstance(key[1], tuple) or key[1][0] not in heads:
            continue
        edges = []
        while value[0] == Symbol("LCons"):
            _, (op, x, y), value = value
            if op != Symbol("nfa-epsilon"):
                raise ValueError("expected an epsilon connection")
            edges.append(f"{{{port(x)},{port(y)}}}")
        print(f"  [{heads[key[1][0]]}] = {{{len(edges)}, {{{','.join(edges)}}}}},")
    print("};")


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
    if name == "token_rules":
        token_rules(path)
        continue
    if name == "premises":
        premise_operators(path)
        continue
    data = path.read_bytes()
    emit(name, data)
    if name == "module_source":
        emit("module_grammar", byte_grammar(data, identifiers))
