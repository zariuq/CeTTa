"""Replay actual kernel declarations through the authored LeanKernel module."""

import json
from collections import defaultdict

from guest_derivations import Free, compile_source, computed, execute, forms, proof_statement, render, sort_text


def count(n):
    value = ("nat.z",)
    for _ in range(n):
        value = "nat.s", value
    return value


def bits(n, low, high, last):
    return last if n < 2 else (high if n % 2 else low, bits(n // 2, low, high, last))


def number(n):
    if n == 0:
        return ("num.zero",)
    return "num.pos", bits(n, "pos.bit0", "pos.bit1", ("pos.one",))


def truth(b):
    return ("bool.t" if b else "bool.f",)


def sequence(head, values):
    result = (head + ".nil",)
    for x in reversed(list(values)):
        result = (head + ".cons", x, result)
    return result


def elements(head, value):
    while value[0] == head + ".cons":
        yield value[1]
        value = value[2]
    assert value == (head + ".nil",)


def unquote(value):
    if isinstance(value[0], tuple):
        assert value[0][0] == "Free"
        return Free(json.loads(value[0][1]), json.loads(value[1]))
    return (json.loads(value[0]), *map(unquote, value[1:]))


class Environment:
    """Assign one binary export index to each actual structured Lean name."""

    def __init__(self):
        # Host.name_nil fixes the empty bit string independently of export order.
        self.by_name = {(): ("nm.nil",)}
        self.names = {("nm.nil",): ()}
        self.strings = {}
        self.constants = {}
        self.equations = defaultdict(list)
        self.recursors = {}

    def install(self, info):
        key = info[1]
        if self.constants.setdefault(key, info) != info:
            raise ValueError(f"inconsistent records for {self.names[key]}")

    def encode(self, node):
        tag, *children = node
        if tag == "name":
            [parts] = children
            name = tuple(parts)
            if name not in self.by_name:
                n = len(self.by_name) + 1
                value = bits(n, "nm.o", "nm.i", ("nm.nil",))
                self.by_name[name] = value
                self.names[value] = name
            return self.by_name[name]
        if tag == "count":
            return count(*children)
        if tag == "num":
            return number(*children)
        if tag == "text":
            [text] = children
            return self.strings.setdefault(text, Free("Text", f"literal{len(self.strings)}"))
        if tag in {"e.lam", "e.pi", "e.let"}:
            # The stock kernel represents binding by Expr.bvar. Retain the
            # accompanying name and implicitness for the returned declaration.
            annotation = children.pop()
            assert annotation[0] == ("let" if tag == "e.let" else "binder")
        return (tag, *map(self.encode, children))

    def tables(self, host, absent=(), *, initializing_quotient=False):
        result = []

        def table(name, sorts, tuples):
            fields = ["relation-table", json.dumps(name), "(sorts " + sorts + ")"]
            for record in tuples:
                assert record[0] == "tuple"
                fields.append("(tuple " + " ".join(map(render, record[1:])) + ")")
            result.append("(" + " ".join(fields) + ")")

        lookups = [("tuple", n, ("opt.some", ("ConstInfo",), ci)) for n, ci in self.constants.items()]
        for n in absent:
            assert n not in self.constants
            lookups.append(("tuple", n, ("opt.none", ("ConstInfo",))))
        table("env-const", '"Name" ("Opt" ("ConstInfo"))', lookups)
        table("lean-name", '"LeanKey" ("Opt" ("Name"))', map(self.encode, host["keys"]))
        initialized = truth(False) if initializing_quotient else self.encode(host["quotient"])
        table("quot-init", '"Bool"', [("tuple", initialized)])
        table(
            "eqns-for",
            '"Name" "Eqns"',
            (("tuple", n, sequence("eqns", self.equations.get(n, ()))) for n in self.constants),
        )
        table(
            "rec-name",
            '"Name" "Nat" "Name"',
            (("tuple", n, count(0), rec) for n, rec in self.recursors.items()),
        )
        table(
            "text-eq",
            '"Text" "Text" "Bool"',
            (
                ("tuple", a, b, truth(x == y))
                for x, a in self.strings.items()
                for y, b in self.strings.items()
            ),
        )
        table(
            "text-codes",
            '"Text" "Nums"',
            (
                ("tuple", s, sequence("nums", (number(ord(c)) for c in value)))
                for value, s in self.strings.items()
            ),
        )
        return "\n".join(result) + "\n"


RES = "Res", ("Unit",)
PASSED = "res.ok", ("Unit",), ("unit.mk",)
DENIED = "res.no", ("Unit",)
EXHAUSTED = "res.out", ("Unit",)
WRONG = "e.sort", ("lv.zero",)
MODE = truth(True), ("pg.strictNeverZero",)
HOST = ("env.host",), ("eqns.host",), ("ops.nil",)
POLICY = "pol.mk", truth(False), truth(False), ("opt.some", ("Names",), ("names.nil",))


def submitted(source):
    kind, *fields = source
    return ({"ci.thmInfo": "d.thm", "ci.defnInfo": "d.defn", "ci.opaqueInfo": "d.opaque"}[kind], *fields)


def comparison(context, a, b, t, fuel=32):
    return "chk.checkRes", context, number(fuel), ("lds.nil",), a, b, t


def check_declaration(decl, fuel=32, operations=HOST[2]):
    return "decl.check", *MODE, POLICY, HOST[0], HOST[1], operations, number(fuel), decl


def rejection(binary, program, work, label, decl, reason, fuel=32):
    # KernelModule.Verdict.Reports.failed reads both results at identical fuel.
    record_proof(binary, program, work, label, "Bool", check_declaration(decl, fuel), truth(False))
    diagnostic = "decl.diagnose", *MODE, *HOST, number(fuel), decl
    record_proof(binary, program, work, label + ".reason", "Diagnosis", diagnostic, ("dg." + reason,))


def record_proof(binary, program, directory, label, sort, expression, expected, *, search_budget=None):
    target = render(expression)
    value, proof = computed(binary, program, sort, target, 30000000, search_budget=search_budget)
    if value != render(expected):
        raise ValueError((label, value, expected))
    request = f"(prove {sort_text(sort)} {target} ~> {value} {proof})"
    (directory / f"{label}.receipt").write_text(request + "\n")
    return request


def block(binary, model, host, env, item, work):
    """Generate the records and equations of a non-nested block in Transform."""
    label = item["label"]
    decl = env.encode(item["declaration"])
    records = list(map(env.encode, item["records"]))
    quotient = decl == ("d.quot",)
    for ci in records:
        if ci[0] == "ci.inductInfo":
            key = ci[1]
            rec = env.encode(["name", [*env.names[key], "rec"]])
            assert any(r[:2] == ("ci.recInfo", rec) for r in records)
            env.recursors[key] = rec
    names = [ci[1] for ci in records]
    program = model + "\n" + env.tables(host, names, initializing_quotient=quotient)
    (work / f"{label}.environment.tcalc").write_text(program)
    record_proof(binary, program, work, label, "Bool", check_declaration(decl), truth(True))
    expected = sequence("cis", records)
    checked = record_proof(
        binary, program, work, label + ".infos", "ConstInfos", ("decl.infos", decl), expected
    )
    equations = ("decl.eqns", decl)
    values, witness = computed(binary, program, "Eqns", render(equations), 30000000)
    (work / f"{label}.eqns.receipt").write_text(f'(prove "Eqns" {render(equations)} ~> {values} {witness})\n')
    [terms] = forms(values)
    rules = list(elements("eqns", unquote(terms)))
    for i, rule in enumerate(rules):
        identify = ("eqn.head", rule)
        sort = ("Opt", ("Name",))
        result, proof = computed(binary, program, sort, render(identify), 30000000)
        (work / f"{label}.head{i}.receipt").write_text(
            f"(prove {sort_text(sort)} {render(identify)} ~> {result} {proof})\n"
        )
        [term] = forms(result)
        opt = unquote(term)
        if opt[0] == "opt.some":
            env.equations[opt[2]].append(rule)
        else:
            assert opt == ("opt.none", ("Name",))
    for info in records:
        env.install(info)
    after = model + "\n" + env.tables(host)
    (work / f"{label}.after.tcalc").write_text(after)
    rejection(binary, after, work, label + ".duplicate", decl, "side")
    print(label, len(records), "matched records,", len(rules), "derived equations", flush=True)
    return checked


def check(binary, program, exports, work):
    indices = Environment()
    first = indices.encode(["name", ["Nat"]])
    assert first != ("nm.nil",) and indices.encode(["name", []]) == ("nm.nil",)
    assert indices.names[first] == ("Nat",) and indices.names[("nm.nil",)] == ()
    assert indices.encode(["name", ["N", "1"]]) != indices.encode(["name", ["N", 1]])
    [host] = [json.loads(line[5:]) for line in exports if line.startswith("HOST ")]
    declarations = [json.loads(line[5:]) for line in exports if line.startswith("DECL ")]
    environment = Environment()
    fresh = set(map(environment.encode, host["absent"]))
    results = []
    for line in exports:
        if line.startswith("BLOCK "):
            item = json.loads(line[6:])
            checked = block(binary, program, host, environment, item, work)
            if environment.encode(item["records"][0][1]) in fresh:
                results.append((item, checked))
    for line in exports:
        if line.startswith("IMPORTED "):
            environment.install(environment.encode(json.loads(line[9:])))
    controls = [json.loads(line[9:]) for line in exports if line.startswith("REJECTED ")]
    assert len(controls) == 4
    for item in controls:
        decl = submitted(environment.encode(item))
        [label] = environment.names[decl[1]]
        current = program + "\n" + environment.tables(host, [decl[1]])
        (work / f"{label}.environment.tcalc").write_text(current)
        rejection(binary, current, work, label, decl, "valueNo")
    print(len(controls), "ill-typed kernel declarations refused by stock Lean and Transform")
    for item in declarations:
        label = item["label"]
        decl = submitted(environment.encode(item["record"]))
        assert decl[1] in fresh
        for dep in item["dependencies"]:
            info = environment.encode(dep)
            if info[1] in fresh or info[0] in {"ci.recInfo", "ci.quotInfo"}:
                if environment.constants.get(info[1]) != info:
                    raise ValueError(f"{label} needs earlier checked data for {environment.names[info[1]]}")
            else:
                environment.install(info)
        current = program + "\n" + environment.tables(host, [decl[1]])
        (work / f"{label}.environment.tcalc").write_text(current)
        key = ("kx", *MODE, *HOST, decl[2], ("safety.safe",))
        a, b, t = map(environment.encode, item["comparison"])
        record_proof(binary, current, work, label + ".equal", RES, comparison(key, a, b, t), PASSED)
        record_proof(binary, current, work, label + ".wrong", RES, comparison(key, a, b, WRONG), DENIED)
        record_proof(binary, current, work, label + ".fuel", RES, comparison(key, a, b, t, 0), EXHAUSTED)
        request = record_proof(binary, current, work, label, "Bool", check_declaration(decl), truth(True))
        bad = (*decl[:3], WRONG, *decl[4:])
        rejection(binary, current, work, label + ".bad", bad, "valueNo")
        rejection(binary, current, work, label + ".empty", decl, "typeOut", 0)
        # Verify that a checked claim cannot be borrowed after a type or
        # environment change, even if all other premise citations agree.
        other = request.replace(render(decl), render(bad), 1)
        without_host = "\n".join(
            line for line in current.splitlines() if not line.startswith('(relation-table "env-const"')
        )
        for source, claim in [(current, other), (without_host, request)]:
            [changed] = execute(binary, source, claim, 30000000)
            assert changed.startswith("(proof invalid-witness "), (label, changed)
        print(label, "checked with the original universe parameters,", len(request), "bytes", flush=True)
        results.append((item, request))
        ci = environment.encode(item["record"])
        record_proof(
            binary, current, work, label + ".infos", "ConstInfos", ("decl.infos", decl), sequence("cis", [ci])
        )
        environment.install(ci)
    return environment, results


RETURN = """import Lean
open Lean

private def checked (name : Name) (ty : Expr) (expected : List Name)
    (decl : Expr → Declaration) : CoreM Unit := do
  let env := (← getEnv).toKernelEnv
  let bad := if ty == mkSort .zero then mkSort (.succ .zero) else mkSort .zero
  match env.addDeclCore 0 0 (decl bad) none with
  | .error (.declTypeMismatch ..) | .error (.thmTypeIsNotProp ..) => pure ()
  | _ => throwError "expected a type error for the changed declaration {name}"
  addDecl (decl ty)
  let axioms ← collectAxioms name
  unless axioms.size == expected.length && axioms.all expected.contains &&
      !axioms.contains `sorryAx && !axioms.contains `Lean.trustCompiler do
    throwError "unexpected axioms {axioms} for {name}"
  IO.println s!"RETURNED {name}"
"""


def original_name(parts):
    value = "Name.anonymous"
    for part in parts:
        if isinstance(part, int):
            value = f"(Name.num {value} {part})"
        else:
            value = f"(Name.str {value} {json.dumps(part, ensure_ascii=False)})"
    return value


def index(term):
    n = 0
    while term[0] == "nat.s":
        n += 1
        term = term[1]
    assert term == ("nat.z",)
    return n


def numeral(term):
    if term == ("num.zero",):
        return 0
    kind, term = term
    assert kind == "num.pos"
    n = 0
    digit = 1
    while term != ("pos.one",):
        bit, term = term
        assert bit in {"pos.bit0", "pos.bit1"}
        n += (bit == "pos.bit1") * digit
        digit *= 2
    return n + digit


def typed_operands(statement):
    """Read the environment and declaration, leaving both proof operands shared."""
    tag, sort, request, arrow, value, witness = statement
    if (tag, sort, arrow, value, witness) != ("prove", '"Yes"', "~>", ('"yes"',), ("shared",)):
        raise ValueError("expected a shared checked judgment")
    if len(request) != 10 or request[0] != '"judge.safe"':
        raise ValueError("expected a typed declaration")
    return unquote(request[:6]), unquote(request[-1])


def readback(env, item, request, *, timed=False):
    """Rebuild the checked subject, retaining binder notation and reducibility metadata."""
    receipt = proof_statement(request)
    params = [original_name(p) for tag, p in item["parameters"] if tag == "name"]

    def level(term):
        head, *args = term
        if head == "lv.zero":
            return "Level.zero"
        if head == "lv.param":
            return f"(Level.param {params[index(args[0])]})"
        assert head in {"lv.succ", "lv.imax", "lv.max"}
        return f"(Level.{head[3:]} {' '.join(map(level, args))})"

    lines = ["run_cmd Elab.Command.liftCoreM do"]
    if timed:
        lines.append("  let began ← IO.monoNanosNow")

    def complete():
        if timed:
            prefix = json.dumps("READBACK_NS " + item["label"] + " ", ensure_ascii=False)
            lines.append(f'  IO.println ({prefix} ++ toString ((← IO.monoNanosNow) - began))')
        return "\n".join(lines) + "\n"

    nodes = {}

    def expression(term, spelling):
        tag, *args = term
        if tag == "e.bvar":
            op = f"mkBVar {index(args[0])}"
        elif tag == "e.sort":
            op = f"mkSort {level(args[0])}"
        elif tag == "e.const":
            symbol, levels = args
            us = []
            while levels[0] == "lvs.cons":
                us.append(level(levels[1]))
                levels = levels[2]
            assert levels == ("lvs.nil",)
            op = f"mkConst {original_name(env.names[symbol])} [{', '.join(us)}]"
        elif tag == "e.app":
            op = f"mkApp {expression(args[0], spelling[1])} {expression(args[1], spelling[2])}"
        elif tag in {"e.lam", "e.pi", "e.let"}:
            _, (_, binder), modifier = spelling[-1]
            terms = [expression(x, s) for x, s in zip(args, spelling[1:-1], strict=True)]
            bound = original_name(binder)
            if tag == "e.let":
                op = f"Expr.letE {bound} {' '.join(terms)} {str(modifier).lower()}"
            else:
                make = "mkLambda" if tag == "e.lam" else "mkForall"
                assert modifier in {"default", "implicit", "strictImplicit", "instImplicit"}
                op = f"{make} {bound} .{modifier} {' '.join(terms)}"
        elif tag == "e.proj":
            n, i, data = args
            op = f"Expr.proj {original_name(env.names[n])} {index(i)} {expression(data, spelling[3])}"
        elif tag == "e.nat":
            op = f"mkRawNatLit {numeral(args[0])}"
        elif tag == "e.str":
            [text] = [v for v, atom in env.strings.items() if atom == args[0]]
            op = f"mkStrLit {json.dumps(text, ensure_ascii=False)}"
        else:
            raise ValueError(f"unhandled expression {tag}")
        # Every operand has its own canonical reference already. Include
        # binder annotations in the key so the returned text keeps them.
        if op not in nodes:
            nodes[op] = f"e{len(nodes)}"
            lines.append(f"  let {nodes[op]} := {op}")
        return nodes[op]

    if "records" in item:
        assert receipt[0:2] == ("prove", '"ConstInfos"') and receipt[3] == "~>"
        assert unquote(receipt[2]) == ("decl.infos", env.encode(item["declaration"]))
        records = list(elements("cis", unquote(receipt[4])))
        assert records == list(map(env.encode, item["records"]))
        types, constructors = {}, {}
        nparams = index(records[0][4])
        for info, raw in zip(records, item["records"], strict=True):
            tag, name, u, typ, *data = info
            if tag == "ci.inductInfo":
                assert len(params) == index(u) and nparams == index(data[0]) and data[-1] == truth(False)
                types[name] = expression(typ, raw[3])
                constructors[name] = []
            elif tag == "ci.ctorInfo":
                assert len(params) == index(u) and data[-1] == truth(False)
                ty = expression(typ, raw[3])
                constructors[data[0]].append(f"{{name := {original_name(env.names[name])}, type := {ty}}}")
            else:
                assert tag == "ci.recInfo"
        heads = [
            f"{{name := {original_name(env.names[name])}, type := {ty}, ctors := [{', '.join(constructors[name])}]}}"
            for name, ty in types.items()
        ]
        lines.append(f"  addDecl (.inductDecl [{', '.join(params)}] {nparams} [{', '.join(heads)}] false)")
        lines.append(f'  IO.println ("RETURNED " ++ toString {original_name(env.names[records[0][1]])})')
        return complete()

    if receipt[2][0] == '"judge.safe"':
        inputs, decl = typed_operands(receipt)
        assert inputs[1:5] == (*MODE, *HOST[:2])
    else:
        request = unquote(receipt[2])
        assert request[0] == "decl.check"
        assert receipt[0:2] == ("prove", '"Bool"') and receipt[3:5] == ("~>", ('"bool.t"',))
        decl = request[-1]
    assert decl == submitted(env.encode(item["record"]))
    kind, name, u, typ, val, *option = decl
    assert len(params) == index(u)
    ty = expression(typ, item["record"][3])
    value = expression(val, item["record"][4])
    fields = f"name := idName, type := submittedType, value := {value}, levelParams := [{', '.join(params)}]"
    if kind == "d.thm":
        make = "thmDecl"
        assert not option
    elif kind == "d.defn":
        make = "defnDecl"
        assert option == [("safety.safe",)]
        spelling, *args = item["hints"]
        if spelling == "regular":
            [height] = args
            assert type(height) is int and 0 <= height < 2**32
            hints = f"(.regular {height})"
        else:
            assert spelling in {"opaque", "abbrev"} and not args
            hints = "." + spelling
        fields += f", hints := {hints}, safety := .safe"
    else:
        make = "opaqueDecl"
        assert kind == "d.opaque" and option == [truth(False)]
        fields += ", isUnsafe := false"
    lines.append(f"  let idName := {original_name(env.names[name])}")
    expected = [original_name(parts) for tag, parts in item["axioms"] if tag == "name"]
    lines.append(f"  checked idName {ty} [{', '.join(expected)}] fun submittedType => .{make} {{{fields}}}")
    if kind == "d.defn":
        lines.append('  let .defnInfo info ← getConstInfo idName | throwError "expected a definition"')
        lines.append(f'  unless info.hints == {hints} do throwError "definition hint changed"')
    return complete()


def check_relations(binary, work):
    """Each table supplies an observed premise in a checked derivation."""
    for label, suffix, relations in (
        ("SourceText", "", ["text-eq", "text-codes"]),
        ("L07.Pair", ".infos", ["rec-name"]),
        ("L07.addRec_zero", "", ["eqns-for"]),
        ("Quot", "", ["lean-name", "env-const", "quot-init"]),
    ):
        program = (work / f"{label}.environment.tcalc").read_text()
        request = (work / f"{label}{suffix}.receipt").read_text()
        for relation in relations:
            missing = "\n".join(
                line for line in program.splitlines() if not line.startswith(f'(relation-table "{relation}"')
            )
            [verdict] = execute(binary, missing, request, 30000000)
            assert verdict.startswith("(proof invalid-witness "), (label, relation, verdict)


def replay(binary, source, exports, stock, work, *, typed=False):
    work.mkdir(parents=True, exist_ok=True)
    program = compile_source(binary, source, work)
    env, results = check(binary, program, exports, work)
    check_relations(binary, work)
    code = RETURN + "".join(readback(env, item, request) for item, request in results)
    returned = stock("returned-kernel", code)
    for item, _ in results:
        assert f"RETURNED {item['label']}" in returned, returned
    print(len(results), "LeanKernel declarations replayed through Transform and fresh stock Lean.")
    if typed:
        from lean_typed_derivation import verify_declarations

        extension = source.parent.parent / "examples/CheckedCalls.module"
        verify_declarations(binary, extension, env, results, stock, work)
