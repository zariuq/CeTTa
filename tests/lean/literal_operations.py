"""Exercise the authored literal operations with the declaration reader."""

import json
import math
import subprocess

from lean_gslt import require
from perf_ladder import NDJSONBuilder, gen_a3_nat_lit_add


def first_projection(expected, operation="Nat.add", operands=(1, 1)):
    """This operation has the usual type but returns its first argument."""
    b = NDJSONBuilder()
    b.add_eq()
    b.add_nat_like("Nat")
    one = b.lsucc(0)
    nat = b.const("Nat")
    ty = b.pi("x", nat, b.pi("y", nat, nat))
    b.add_def(operation, ty, b.lam("x", nat, b.lam("y", nat, b.bvar(1))))
    lhs = b.apps(b.const(operation), *map(b.nat_val, operands))
    value = b.apps(b.const("Eq.refl", [one]), nat, lhs)
    b.add_thm("test", b.apps(b.const("Eq", [one]), nat, lhs, b.nat_val(expected)), value)
    return b.encode()


def unrelated_literal():
    """The zero is an argument to a different function from Nat.add."""
    b = NDJSONBuilder()
    b.add_nat_like("Nat")
    nat = b.const("Nat")
    ty = b.pi("x", nat, b.pi("y", nat, nat))
    b.add_def("Nat.add", ty, b.lam("x", nat, b.lam("y", nat, b.bvar(1))))
    symbolic = b.apps(b.const("Nat.add"), b.bvar(2), b.bvar(1))
    body = b.app(b.lam("_", nat, symbolic), b.nat_val(0))
    b.add_def("symbolic", ty, b.lam("x", nat, b.lam("y", nat, body)))
    return b.encode()


OPERATIONS = {
    "succ": lambda a: a + 1, "pred": lambda a: max(a - 1, 0), "log2": lambda a: max(a.bit_length() - 1, 0),
    "add": lambda a, b: a + b, "sub": lambda a, b: max(a - b, 0), "mul": lambda a, b: a * b,
    "div": lambda a, b: a // b if b else 0, "mod": lambda a, b: a % b if b else a, "gcd": math.gcd,
    "beq": lambda a, b: a == b, "ble": lambda a, b: a <= b, "land": lambda a, b: a & b, "lor": lambda a, b: a | b,
    "xor": lambda a, b: a ^ b, "shiftLeft": lambda a, b: a << b, "shiftRight": lambda a, b: a >> b,
    "pow": lambda a, b: a ** b}
NUMERALS = (0, 1, 2, 3, 10, 2**31, 2**63 - 1, 2**63, 2**64 - 1, 2**64, 10**20, 2**128 + 1)


def numeral_cases(data):
    """The equations of Evaluation.Operation at other numerals: the true ones together, some false ones alone."""
    rows = [json.loads(row) for row in data.splitlines()]
    names = {r["in"]: r["str"] for r in rows if "str" in r}
    terms = {r["ie"]: r for r in rows if "ie" in r}
    by_name = {names[t["const"]["name"]]["str"]: i for i, t in terms.items() if "const" in t and not t["const"]["us"]}
    uses = {names[r["thm"]["name"]]["str"]: r["thm"] for r in rows
            if "thm" in r and names.get(names[r["thm"]["name"]]["pre"], {}).get("str") == "Operation"}
    require(uses.keys() == OPERATIONS.keys(), uses.keys())
    prefix = [r for r in rows if r.get("thm") not in uses.values()]

    def claim(name, operands, answer, at):
        """The records of one theorem, whose indices begin at a given number."""
        records = [{"in": at, "str": {"pre": 0, "str": f"{name} {at}"}}]

        def term(key, value):
            records.append({"ie": at + len(records), key: value})
            return records[-1]["ie"]

        theorem = uses[name]
        equation = terms[terms[theorem["type"]]["app"]["fn"]]["app"]
        call = terms[equation["arg"]]["app"]["fn"]
        if len(operands) == 2:
            call = terms[call]["app"]["fn"]
        for x in operands:
            call = term("app", {"fn": call, "arg": term("natVal", str(x))})
        value = by_name[str(answer).lower()] if isinstance(answer, bool) else term("natVal", str(answer))
        left = term("app", {"fn": equation["fn"], "arg": call})
        ty = term("app", {"fn": left, "arg": value})
        proof = term("app", {"fn": terms[theorem["value"]]["app"]["fn"], "arg": call})
        return [*records, {"thm": dict(theorem, name=at, all=[at], type=ty, value=proof)}]

    def encode(rows):
        return b"".join(json.dumps(row, separators=(",", ":")).encode() + b"\n" for row in rows)

    start = 1 + max(max(names), max(terms))
    true, false = [], []
    for name, run in OPERATIONS.items():
        small = (0, 1, 2, 3, 64, 100)
        for a in NUMERALS:
            for b in [None] if name in ("succ", "pred", "log2") else small if name in ("pow", "shiftLeft", "shiftRight") else NUMERALS:
                operands = (a,) if b is None else (a, b)
                answer = run(*operands)
                true.append((name, operands, answer))
                if a in (0, 3, 2**64 - 1) and b in (None, a, 1, 3):
                    false.append((name, operands, not answer if isinstance(answer, bool) else answer + 1))
                    # Another number with the same low word.
                    if name == "add":
                        false.append((name, operands, answer + 2**64))
    yield "numerals", encode([*prefix, *(r for i, c in enumerate(true) for r in claim(*c, start + 10 * i))]), True
    for name, operands, answer in false:
        yield f"{name} {operands} = {answer}", encode([*prefix, *claim(name, operands, answer, start)]), False


def twice(bits):
    """Repeat an arithmetic theorem in the extended environment."""
    data = gen_a3_nat_lit_add(bits)
    rows = [json.loads(row) for row in data.splitlines()]
    theorem = rows[-1]["thm"]
    fresh = max(r["in"] for r in rows if "in" in r) + 1
    extra = [{"in": fresh, "str": {"pre": 0, "str": "again"}},
             {"thm": dict(theorem, name=fresh, all=[fresh])}]
    return data + b"".join(json.dumps(row).encode() + b"\n" for row in extra)


def string_case(chars, codes, second=None):
    b = NDJSONBuilder()
    b.add_eq()
    b.add_nat_like("Nat")
    one = b.lsucc(0)
    S = b.sort(one)
    u = b.name("u")

    def axiom(name, ty, poly=False):
        b._emit({"axiom": {"name": b.name(name), "type": ty,
                           "levelParams": [u] if poly else [], "isUnsafe": False}})

    axiom("Char", S)
    axiom("Char.ofNat", b.pi("n", b.const("Nat"), b.const("Char")))
    axiom("List", b.pi("α", S, S), True)

    def items(t):
        return b.app(b.const("List", [0]), t)

    axiom("List.nil", b.pi("α", S, items(b.bvar(0))), True)
    axiom("List.cons", b.pi("α", S, b.pi("x", b.bvar(0),
           b.pi("xs", items(b.bvar(1)), items(b.bvar(2))))), True)
    axiom("String", S)
    C = b.const("Char")
    axiom("String.ofList", b.pi("cs", items(C), b.const("String")))
    seq = b.app(b.const("List.nil", [0]), C)
    for code in reversed(codes):
        element = b.app(b.const("Char.ofNat"), b.nat_val(code))
        seq = b.apps(b.const("List.cons", [0]), C, element, seq)

    def literal(text):
        return b._expr(("str", text), {"strVal": text})

    actual = literal(chars)
    expected = b.app(b.const("String.ofList"), seq) if second is None else literal(second)
    ty = b.apps(b.const("Eq", [one]), b.const("String"), actual, expected)
    b.add_thm("testString", ty, b.apps(b.const("Eq.refl", [one]), b.const("String"), actual))
    return b.encode()


def check_literals(reader, project):
    subprocess.run(["lake", "env", "lean", "--run", "scripts/ExportLeanLiteralClaims.lean",
                    "--check"], cwd=project, check=True)
    data = twice(131)
    # A replayed family covers a later use with the same expression DAG.
    result = reader.read(data, fuel=64, work=20_000_000)
    require(result.records_match and result.declarations == 5, result)
    for rule in ("Claims.add", "AdmitOperation", "OP-RESULT-ADD"):
        reduced = reader.omit(reader.kernel, f'(rewrite "{rule}" ')
        answer = reader.read(data, kernel=reduced, fuel=64, work=8_000_000)
        require(answer.declarations == 3 and answer.status == "declined", (rule, answer))

    # A symbolic application needs no license. Removing the license
    # rule cannot change which calls are made while checking it.
    symbolic = unrelated_literal()
    full = reader.read(symbolic, fuel=64, work=20_000_000)
    reduced = reader.omit(reader.kernel, '(rewrite "AdmitOperation" ')
    without = reader.read(symbolic, kernel=reduced, fuel=64, work=20_000_000)
    require(full.records_match and without.records_match and full.declarations == 3 and
            full.calls == without.calls and full.hits == without.hits, (full, without))

    for expected in [1, 2]:
        answer = reader.read(first_projection(expected), fuel=64, work=20_000_000)
        if expected == 1:
            require(answer.records_match and answer.declarations == 4, answer)
        else:
            require((answer.status, answer.declarations, answer.reason) ==
                    ("refused", 3, "value-check"), answer)

    # The open policy installs just the type and constructor declarations
    # needed to distinguish code points from bytes in this small example.
    for text, codes, second, good in [
        ("", [], None, True),
        ("é€😀", [233, 8364, 128512], None, True),
        ("é", [195, 169], None, False),
        ("a\0b", [97, 0, 98], None, True),
        ("a\0b", [], "a\0c", False),
    ]:
        answer = reader.read(string_case(text, codes, second), policy="open",
                             fuel=64, work=20_000_000)
        if good:
            require(answer.records_match and answer.declarations == 10, answer)
        else:
            require((answer.status, answer.declarations, answer.reason) ==
                    ("refused", 9, "value-check"), answer)
    print("Literal families, changed definitions and Unicode scalar values checked.", flush=True)
