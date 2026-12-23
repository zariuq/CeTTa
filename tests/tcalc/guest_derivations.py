"""Read and replay typed, rooted observations using the ordinary interpreter."""

import json
from array import array
from dataclasses import dataclass
from functools import lru_cache
from io import StringIO
from pathlib import Path
import re
import subprocess
from urllib.parse import quote

from check_authored_judgments import compile_theory
from check_contextual_gslt import run


def compile_source(binary, source, work):
    program = work / (source.stem + ".tcalc")
    compiler = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"
    driver = work / "lower.metta"
    driver.write_text(
        f"!(import! &self {json.dumps(str(compiler))})\n" + compile_theory(source, "", program) + "\n"
    )
    lines = run(binary, driver).splitlines()
    if len(lines) != 2 or not lines[1].startswith('(compiled "" '):
        raise ValueError(f"{source.name} failed to compile: {lines[-1][:350]}")
    return program.read_text()


def invoke(binary, budget, label, **source):
    proc = subprocess.run(
        [binary, "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"],
        text=True,
        capture_output=True,
        **source,
    )
    if proc.returncode:
        raise RuntimeError(f"tcalc exited {proc.returncode} reading {label}: {proc.stderr[-400:]}")
    return proc.stdout.splitlines()


def execute(binary, program, request, budget):
    return invoke(binary, budget, request[:56], input=program + "\n" + request + "\n")


def forms(text, *, statement=False):
    """Keep lexical tokens intact, including quoted constructor names.

    With statement=True, only the head of a proof's witness is retained.
    CeTTa still receives the entire receipt for independent replay.
    """
    stack = [[]]
    hidden = 0
    for match in re.finditer(r';[^\n]*|"(?:\\.|[^"\\])*"|[()]|[^\s();"]+', text):
        token = match[0]
        if token.startswith(";"):
            continue
        if hidden:
            if token == "(":
                hidden += 1
            elif token == ")":
                hidden -= 1
            elif hidden == 1 and not stack[-1][-1]:
                stack[-1][-1] = (token,)
            continue
        if token == "(":
            if statement and len(stack) == 2 and len(stack[-1]) == 5 and stack[-1][0] == "prove":
                hidden = 1
                stack[-1].append(())
            else:
                stack.append([])
        elif token == ")":
            if len(stack) == 1:
                raise ValueError("unmatched closing parenthesis")
            branch = tuple(stack.pop())
            stack[-1].append(branch)
        else:
            stack[-1].append(token)
    if len(stack) != 1 or hidden:
        raise ValueError("unclosed form")
    return stack[0]


def display(tree):
    """Write lexical data, including long proof command lists, iteratively."""
    pending = [tree]
    output = []
    while pending:
        value = pending.pop()
        if isinstance(value, str):
            output.append(value)
            continue
        output.append("(")
        pending.append(")")
        for i in range(len(value) - 1, -1, -1):
            pending.append(value[i])
            if i:
                pending.append(" ")
    return "".join(output)


def sort_text(sort):
    """A plain category or the result of applying a sort family."""
    return render(sort) if isinstance(sort, tuple) else json.dumps(sort)


def map_node(node, slots):
    """Replace references only, preserving order, multiplicity and indices."""
    if isinstance(node, tuple):
        if node[0] == "app":
            return "app", node[1], *(slots[int(slot)] for slot in node[2:])
        if node[0] == "lam":
            return "lam", slots[int(node[1])]
    return node


def fold_table(entries, root, emit):
    """Read each reachable node once in source order.

    Slots start at one. First mark support backwards, then replace each
    mark by the destination reference. This lets two calls share a proof
    table directly, without printing and reading either proof again.
    """
    top = int(root)
    if not 1 <= top <= len(entries):
        raise ValueError("term table root is out of range")
    slots = [None] * (top + 1)
    slots[top] = True
    for i in range(top, 0, -1):
        if slots[i] is None:
            continue
        node = entries[i - 1]
        if isinstance(node, tuple):
            children = node[2:] if node[0] == "app" else node[1:] if node[0] == "lam" else ()
            for child in children:
                j = int(child)
                if not 1 <= j < i:
                    raise ValueError("term table reference must go to an earlier node")
                slots[j] = True
    for i in range(1, top + 1):
        if slots[i] is not None:
            slots[i] = emit(map_node(entries[i - 1], slots))
    return slots[top]


def lexical(node):
    if isinstance(node, str):
        return node
    if node[0] == "app":
        head, args = json.loads(node[1]), node[2:]
        return args if head == "@tuple" else (head, *args) if args else head
    if node[0] == "lam":
        return node
    return {"bound": "^", "name": "@"}[node[0]] + node[1]


def term_table(entries):
    """Build the lexical values once. Equal references retain the same tuple object."""
    values = [None]
    for node in entries:
        values.append(lexical(map_node(node, values)))
    return values


def write_shared(out, entries, root):
    """Write the selected subgraph in topological order."""
    out.write("(shared (terms")
    size = 0

    def write(node):
        nonlocal size
        size += 1
        out.write(" ")
        out.write(node if isinstance(node, str) else "(" + " ".join(map(str, node)) + ")")
        return size

    end = fold_table(entries, root, write)
    out.write(f") {end})")


def shared(entries, root):
    out = StringIO()
    write_shared(out, entries, root)
    return out.getvalue()


class SharedTerms:
    """Index the wire representation without expanding the shared terms."""

    start = re.compile(r"\s*\(check-proof\s+\(shared\s+\(terms")
    string = r'"(?:\\.|[^"\\])*"'
    entry = re.compile(
        rf"\s+(?:{string}|\(app\s+{string}(?:\s+[0-9]+)*\)|\((?:bound|name|lam)\s+[0-9]+\))"
    )
    end = re.compile(r"\s*\)\s+([0-9]+)\s*\)\s*\)\s*\Z")

    def __init__(self, text):
        self.text = text
        start = self.start.match(text)
        if not start:
            raise ValueError("expected a shared proof")
        offsets = self.offsets = array("Q", [start.end()])
        while item := self.entry.match(text, offsets[-1]):
            offsets.append(item.end())
        end = self.end.match(text, offsets[-1])
        if not end or len(self) == 0 or int(end[1]) != len(self):
            raise ValueError("a shared proof must end at its one designated root")

    def __len__(self):
        return len(self.offsets) - 1

    def __getitem__(self, index):
        start, end = self.offsets[index : index + 2]
        [node] = forms(self.text[start:end])
        return node


def proof_statement(text):
    """Read the claim independently of the judgment that checks its evidence.

    A complete shared table has one last node, the proof. Only the support
    of its four public fields is needed here. CeTTa still replays the
    original bytes and checks the witness at the fifth position.
    """
    if not SharedTerms.start.match(text):
        [statement] = forms(text, statement=True)
        return statement
    table = SharedTerms(text)
    root = table[len(table) - 1]
    if len(root) != 7 or root[:2] != ("app", '"prove"'):
        raise ValueError("a shared proof requires a prove root")
    if any(not 1 <= int(i) < len(table) for i in root[2:]):
        raise ValueError("invalid proof root reference")
    if table[int(root[-1]) - 1][:2] != ("app", '"witness"'):
        raise ValueError("a shared proof requires a witness")
    return "prove", *(fold_table(table, i, lexical) for i in root[2:-1]), ("shared",)


def premise_inputs(witness, sort, operator):
    """Visit each distinct cited proof once, in its first-use order."""
    [root] = forms(witness)
    if root[0] == "shared":
        root = term_table(root[1][1:])[int(root[2])]
    stack, seen = [root], set()
    tag = json.dumps(operator)
    while stack:
        proof = stack.pop()
        if id(proof) in seen:
            continue
        seen.add(id(proof))
        _, (_, _, _, _, *tail) = proof
        if not tail:
            continue
        [(section, *premises)] = tail
        assert section == "premises"
        steps = [p for p in premises if p[0] == "step"]
        for _, ty, request, _, _ in steps:
            if display(ty) == sort_text(sort) and request[0] == tag:
                yield request[1:]
        stack.extend(p[-1] for p in reversed(steps))


def variables(term):
    """Variable tokens, distinct from quoted names and literal strings."""
    if isinstance(term, str):
        return {term} if term.startswith("$") else set()
    return set().union(*(variables(child) for child in term))


@lru_cache(maxsize=1)
def proposal_program(program):
    """Ask the higher-order inference engine for candidate root witnesses.

    Every retained schema keeps its labels, terms, binders and premise order.
    An unsupported guard or context stays with ordinary search. The original
    program checks the entire proposed derivation, including the endpoints
    and all of the premises, before the client can use any result.
    """
    schemas = forms(program)
    tables = {(s[1], s[2]): s[3:] for s in schemas if s[0] == "relation-table"}
    rules, heads = [], {}
    for schema in schemas:
        if len(schema) != 3 or schema[0] != "rewrite":
            continue
        _, label, body = schema
        if len(body) not in (5, 6) or body[0] != "at" or body[3] != "~>":
            continue
        _, sort, subject, _, result, *conditions = body
        if conditions and conditions[0][0] != "when":
            continue
        premises = conditions[0][1:] if conditions else ()
        if any(
            not (len(p) == 4 and p[0] == "step" or p[0] == "relation" and p[1:3] in tables) for p in premises
        ):
            continue
        rules.append((schema, label, sort, subject, result, premises))
        for request in [subject, *(p[2] for p in premises if p[0] == "step")]:
            rigid = isinstance(request, tuple) and request and isinstance(request[0], str)
            head = request[0] if rigid and request[0].startswith('"') else None
            heads.setdefault(head, len(heads))
    # Give a declared operation its own call. If a head is open, retain a
    # common relation so it can still range over every possible operation.
    if None in heads:
        heads = {None: 0}
    modes = {h: "call/" + quote(json.loads(h), safe="") if h is not None else "propose" for h in heads}
    lines = ["(store set)", "(native-binder lam)"]
    for mode in modes.values():
        lines.append(f"(mode {mode} (in $type $subject) (out $answer $proof))")

    def operation(request):
        return modes[None if None in modes else request[0]]

    def variable(s):
        return isinstance(s, str) and s.startswith("$")

    # A nullary sort has a name in a sequent and a nullary application
    # in a sort argument. Preserve applications of positive arity intact.
    if any(
        variable(sort) or any(p[0] == "step" and variable(p[1]) for p in premises)
        for _, _, sort, _, _, premises in rules
    ):
        arities = {s[1]: 0 for s in schemas if s[0] == "result-sort" and s[2] == '"Sort"'}
        for s in schemas:
            if s[0] == "congruence" and s[1] in arities:
                arities[s[1]] = max(arities[s[1]], int(s[2]) + 1)
        lines.append("(mode category (in $term) (out $sort))")
        for category, arity in arities.items():
            term = (category, *(f"$parameter{i}" for i in range(arity)))
            call = ("category", term, term if arity else category)
            lines.append(display(("infer", f"Sort{len(lines)}", "---", call)))

    # Call each finite relation using the arguments supplied so far. The
    # receipt always cites the complete tuple in its original field order.
    lookups = {}

    def lookup(premise, available):
        _, family, sorts, *arguments = premise
        given = [i for i, t in enumerate(arguments) if variables(t) <= available]
        sought = [i for i in range(len(arguments)) if i not in given]
        key = family, sorts, tuple(given)
        if key not in lookups:
            op = lookups[key] = f"fact/{len(lookups)}"
            inputs = ("in", *(f"$column{i}" for i in given))
            outputs = ("out", *(f"$column{i}" for i in sought))
            lines.append(display(("mode", op, inputs, outputs)))
            for record in tables[family, sorts]:
                assert record[0] == "tuple" and len(record) == len(arguments) + 1
                result = (op, *(record[i + 1] for i in given + sought))
                lines.append(display(("infer", f"Entry{len(lines)}", "---", result)))
        return (lookups[key], *(arguments[i] for i in given + sought))

    for schema, label, sort, subject, result, premises in rules:
        prefix = "$citation"
        while prefix in display(schema):
            prefix += "_"
        children, cited = [], []
        available = variables((sort, subject))
        if variable(sort):
            children.append(("category", sort, f"{prefix}result"))
            sort = f"{prefix}result"
        for i, p in enumerate(premises):
            if p[0] == "relation":
                children.append(lookup(p, available))
                cited.append(("fact", p[1], p[2], ("tuple", *p[3:])))
            else:
                name = f"{prefix}{i}"
                if variable(p[1]):
                    category = f"{prefix}sort{i}"
                    children.append(("category", p[1], category))
                    p = (p[0], category, *p[2:])
                children.append((operation(p[2]), *p[1:], name))
                cited.append((*p, name))
            available.update(variables(p))
        # A singleton tuple distinguishes the empty path (at) from the atom at.
        evidence = ("rewrite", label, ("@tuple", "at"), result)
        if cited:
            evidence += (("premises", *cited),)
        goal = (operation(subject), sort, subject, result, ("witness", evidence))
        lines.append(display(("infer", f"Candidate{len(lines)}", *children, "---", goal)))
    return "\n".join(lines), modes, heads


class ComputationError(ValueError):
    """Keep the stage and its observed verdict separate."""

    def __init__(self, stage, verdict, detail, request=None):
        self.stage, self.verdict = stage, verdict
        self.request = request
        super().__init__(detail)


def proposals(binary, program, sort, expression, budget, *, strict=False, add=None):
    """Return each candidate and its witness, optionally in a shared destination table."""
    hint, modes, positions = proposal_program(program)
    op = re.match(r'^\s*\(\s*("(?:\\.|[^"\\])*")', expression)
    head = op[1] if op and None not in modes else None
    if head not in modes:
        if strict:
            raise ComputationError("proposal", "unsupported", f"no proposal rule at {expression[:60]}")
        return
    values = execute(binary, hint, f"(derive {modes[head]} {sort_text(sort)} {expression} (shared))", budget)
    if strict and not any(line.startswith("(derivation ") for line in values):
        status = forms(values[-1])[0] if values else ()
        if len(status) != 3 or status[:2] != ("queried", modes[head]):
            raise ComputationError("proposal", "missing-status", f"no answer status at {modes[head]}")
        raise ComputationError("proposal", status[2], f"proposal search for {modes[head]} {status[2]}")
    for line in values:
        if line.startswith("(derivation "):
            [(kind, (tag, *entries), *proof)] = forms(line)
            assert (kind, tag) == ("derivation", "terms")
            _, mode, _, out, context = proof[-1][1]
            assert (int(mode), context) == (positions[head], ("context",))
            op, group, result, witness = entries[int(out) - 1]
            assert (op, group) == ("app", '"arguments"')
            value = fold_table(entries, result, lexical)
            citation = shared(entries, witness) if add is None else fold_table(entries, witness, add)
            yield display(value), citation


def functional_result(expression, replies):
    """Choose one witness for a functional result, retaining alternatives in proposals."""
    chosen = None
    for value, witness in replies:
        if chosen is None:
            chosen = value, witness
        elif value != chosen[0]:
            raise ComputationError("proposal", "multiple", f"{expression[:64]} produced different values")
    if chosen is None:
        raise ComputationError("proposal", "missing", f"{expression[:64]} produced no value")
    return chosen


def computed(binary, program, sort, expression, budget, *, search_budget=None):
    """Read one proposed functional result only after checking its full witness."""
    replies = proposals(binary, program, sort, expression, search_budget or budget, strict=True)
    result, witness = functional_result(expression, replies)
    request = f"(prove {sort_text(sort)} {expression} ~> {result} {witness})"
    [verdict] = execute(binary, program, request, budget)
    if not verdict.startswith("(proof checked "):
        observed = forms(verdict)[0]
        raise ComputationError("replay", observed[1], verdict[:140], request)
    return result, witness


def observe(binary, program, sort, expression, expected, budget=20000000, *, suggest=False):
    statement = f"(prove {sort_text(sort)} {expression} ~> {expected}"
    if suggest:
        for value, witness in proposals(binary, program, sort, expression, budget):
            if value != expected:
                continue
            [status] = execute(binary, program, f"{statement} {witness})", budget)
            if not status.startswith("(proof checked "):
                raise ValueError(f"proposal failed direct replay: {status[:160]}")
            return witness
        print(f"No matching proposal at {expression[:45]}, trying ordinary search.", flush=True)
    trace = execute(binary, program, statement + ")", budget)
    if len(trace) != 2 or not trace[0].startswith("(witness ") or not trace[1].startswith("(proof proved "):
        raise ValueError((expression[:110], trace[-1][:180] if trace else "no result"))
    witness = trace[0]
    [status] = execute(binary, program, f"{statement} {witness})", budget)
    if not status.startswith("(proof checked "):
        raise ValueError(status[:150])
    return witness


@dataclass(frozen=True)
class Free:
    sort: str
    label: str


def render(value):
    """Object syntax whose constructor labels are all quoted."""
    if isinstance(value, Free):
        return f"((Free {json.dumps(value.sort)}) {json.dumps(value.label)})"
    return "(" + " ".join([json.dumps(value[0]), *(render(x) for x in value[1:])]) + ")"
