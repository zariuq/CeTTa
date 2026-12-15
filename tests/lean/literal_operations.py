"""Exercise the authored literal operations with the declaration reader."""

import json
import subprocess

from lean_gslt import require
from perf_ladder import NDJSONBuilder, gen_a3_nat_lit_add


def first_projection(expected):
    """This Nat.add has the usual type but returns its first argument."""
    b = NDJSONBuilder()
    b.add_eq()
    b.add_nat_like("Nat")
    one = b.lsucc(0)
    nat = b.const("Nat")
    ty = b.pi("x", nat, b.pi("y", nat, nat))
    b.add_def("Nat.add", ty, b.lam("x", nat, b.lam("y", nat, b.bvar(1))))
    lhs = b.apps(b.const("Nat.add"), b.nat_val(1), b.nat_val(1))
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
