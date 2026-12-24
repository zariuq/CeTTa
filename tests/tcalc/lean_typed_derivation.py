"""Propose explicit derivations of Lean's typed declaration judgment.

All operations and all intermediate types are checked by the authored
CheckedCalls theory. A proposal only becomes usable after root replay.
"""

from array import array
from contextlib import ExitStack, closing, contextmanager
from dataclasses import dataclass
import gc
import hashlib
from io import BytesIO
import json
import sys
import zlib
from tempfile import NamedTemporaryFile, TemporaryFile

from guest_derivations import (
    ComputationError, Free, SharedTerms, compile_source, execute, fold_table, forms, functional_result,
    invoke, lexical, map_node, proof_statement, proposals, render, sort_text, write_shared,
)
from lean_declarations import (
    HOST, MODE, PASSED, RES, RETURN, WRONG, count, elements, index, number, readback, sequence,
    submitted, truth, typed_operands, unquote,
)


EXPR = ("Expr",)
RESULT = "Res", EXPR
REDUCTION = "Res", ("Pair", EXPR, EXPR)
YES = ("yes",)


@dataclass(frozen=True)
class Claim:
    sort: object
    term: tuple
    value: tuple
    witness: int


@dataclass(frozen=True)
class ProposedCall:
    """An unverified proof fragment in an exact-program, exact-call journal."""

    address: bytes
    checksum: bytes
    part: str = "call"


class Citation:
    """A local reference to a comparison operand in a shared table."""

    __slots__ = ()


class Evidence:
    """Combine candidate fragments by their full structural keys."""

    def __init__(self):
        self.terms = []
        self.slots = {}
        self.citations = {}
        self.owned_slots = set()
        self.fragments = {}
        self.shared_operands = False

    def add(self, node):
        if isinstance(node, tuple) and node[0] == "app":
            node = "app", sys.intern(node[1]), *node[2:]
        if node not in self.slots:
            self.terms.append(node)
            self.slots[node] = len(self.terms)
        return self.slots[node]

    def app(self, head, *args):
        return self.add(("app", json.dumps(head), *args))

    def obj(self, item):
        # A parsed copy of the same expression can arrive in every
        # reply. Structural equality selects the slot. Keep one owner
        # per slot for repeated references to the very same object.
        seen = {}

        def visit(value):
            key = id(value)
            if key in self.citations:
                owner, slot = self.citations[key]
                assert owner is value
                return slot
            if isinstance(value, Citation):
                raise ValueError("the citation belongs to a different proof table")
            if key not in seen:
                if isinstance(value, Free):
                    name = self.app("Free", self.add(json.dumps(value.sort)))
                    slot = self.app("@tuple", name, self.add(json.dumps(value.label)))
                else:
                    op, *args = value
                    slot = self.app("@tuple", self.add(json.dumps(op)), *map(visit, args))
                    if slot not in self.owned_slots and isinstance(op, str) and op.startswith(
                        ("ev.", "e.", "lds.")
                    ):
                        self.owned_slots.add(slot)
                        self.citations[key] = value, slot
                seen[key] = slot
            return seen[key]

        return visit(item)

    def type(self, sort):
        return self.obj(sort) if isinstance(sort, tuple) else self.add(json.dumps(sort))

    def import_witness(self, payload):
        """One pass over an untrusted topological table, without expansion."""
        kind, (table, *nodes), root = payload
        assert (kind, table) == ("shared", "terms")
        return fold_table(nodes, root, self.add)

    def resolve(self, node, source):
        """Recover exactly the fragment named by a draft reference."""
        if not isinstance(node, ProposedCall):
            return self.add(node)
        if node.part != "call" and node.checksum in self.fragments:
            return self.fragments[node.checksum][node.part]
        row = source.execute(
            "SELECT proposal FROM calls WHERE id = ?", (node.address,)
        ).fetchone()
        if row is None or hashlib.sha256(row[0]).digest() != node.checksum:
            raise ValueError("the proposed proof fragment changed during assembly")
        text = zlib.decompress(row[0]).decode()
        if node.part == "call":
            [claim] = forms(text)
            if len(claim) != 6 or claim[0] != "prove" or claim[3] != "~>":
                raise ValueError("the proposed proof fragment is not a call")
            return self.import_witness(claim[-1])
        table = SharedTerms(text)
        root = fold_table(table, len(table), self.add)
        proof = self.terms[root - 1]
        subject = self.terms[proof[3] - 1]
        parts = {"evidence": subject[-1], "witness": proof[-1]}
        self.fragments[node.checksum] = parts
        return parts[node.part]

    def assemble(self, root, source):
        return fold_table(self.terms, root, lambda node: self.resolve(node, source))

    def store_draft(self, claim, journal, program):
        """Checkpoint the reachable proof plan before expanding its leaves.

        The journal stores a topological list. A call or an earlier
        comparison can occupy a slot just like any other subterm.
        Nothing in this representation is an admission.
        """
        goal = self.proposition(claim, claim.term)
        count = 0
        codec = zlib.compressobj(1)
        packed = bytearray()

        def save(node):
            nonlocal count
            if isinstance(node, ProposedCall):
                node = {"address": node.address.hex(), "hash": node.checksum.hex(), "part": node.part}
            packed.extend(codec.compress((json.dumps(node, separators=(",", ":")) + "\n").encode()))
            count += 1
            return count

        fold_table(self.terms, goal, save)
        packed.extend(codec.flush())
        journal.execute("CREATE TABLE IF NOT EXISTS drafts (program BLOB PRIMARY KEY, graph BLOB)")
        journal.execute(
            "INSERT OR REPLACE INTO drafts VALUES (?, ?)", (hashlib.sha256(program.encode()).digest(), packed)
        )
        return count

    def load_draft(self, journal, program):
        """Restore a plan in a fresh interner, keeping the original order of every use."""
        row = journal.execute(
            "SELECT graph FROM drafts WHERE program = ?", (hashlib.sha256(program.encode()).digest(),)
        ).fetchone()
        if row is None:
            raise ValueError("no complete draft for this program and environment")
        ids = array("Q", [0])
        for line in BytesIO(zlib.decompress(row[0])):
            node = json.loads(line)
            if isinstance(node, dict):
                node = ProposedCall(bytes.fromhex(node["address"]), bytes.fromhex(node["hash"]), node["part"])
            elif isinstance(node, list):
                node = map_node(tuple(node), ids)
            ids.append(self.resolve(node, journal))
        if not ids[-1] or self.terms[ids[-1] - 1][:2] != ("app", '"prove"'):
            raise ValueError("the draft is missing its declaration")
        return ids[-1]

    def imported(self, text):
        [(head, sort, term, arrow, result, witness)] = forms(text)
        assert (head, arrow) == ("prove", "~>")
        ty = unquote(sort) if isinstance(sort, tuple) else json.loads(sort)
        return Claim(ty, unquote(term), unquote(result), self.import_witness(witness))

    def import_comparison(self, text, setting, journal=None):
        """Read the operands of an equality without expanding its evidence.

        A draft keeps both the evidence argument and the derivation that
        licenses it in one shared record. An ordinary call imports them now.
        """
        source = SharedTerms(text)
        proof = source[len(source) - 1]
        if len(proof) != 7 or proof[:2] != ("app", '"prove"'):
            raise ValueError("expected a shared prove root")
        sort, subject, arrow, value, witness = map(int, proof[2:])
        if source[sort - 1] != '"Yes"' or source[arrow - 1] != ("app", '"~>"'):
            raise ValueError("expected a judgment")
        if unquote(fold_table(source, value, lexical)) != YES:
            raise ValueError("expected a positive judgment")
        if source[witness - 1][:2] != ("app", '"witness"'):
            raise ValueError("expected a derivation")
        call = source[subject - 1]
        if len(call) != 9 or call[:2] != ("app", '"@tuple"') or source[int(call[2]) - 1] != '"compare"':
            raise ValueError("expected a typed comparison")
        operands = tuple(unquote(fold_table(source, i, lexical)) for i in call[3:-1])
        if operands[0] != setting:
            raise ValueError("the comparison uses another checker setting")
        if journal is None:
            root = fold_table(source, len(source), self.add)
            proof = self.terms[root - 1]
            evidence = self.terms[proof[3] - 1][-1]
            witness = proof[-1]
        else:
            block = zlib.compress(text.encode(), level=1)
            checksum = hashlib.sha256(block).digest()
            key = b"compare:" + checksum
            journal.execute("INSERT OR REPLACE INTO calls VALUES (?, ?)", (key, block))
            evidence = self.add(ProposedCall(key, checksum, "evidence"))
            witness = self.add(ProposedCall(key, checksum, "witness"))
        ref = Citation()
        self.citations[id(ref)] = ref, evidence
        self.shared_operands = True
        return Claim("Yes", ("compare", *operands, ref), YES, witness)

    def proposition(self, claim, term):
        return self.app(
            "prove", self.type(claim.sort), self.obj(term), self.app("~>"),
            self.obj(claim.value), claim.witness,
        )

    def premise(self, claim):
        return self.app(
            "step", self.type(claim.sort), self.obj(claim.term), self.obj(claim.value), claim.witness
        )

    def conclusion(self, rule, sort, value, term, *premises):
        here = self.app("@tuple", self.app("at"))
        children = (self.app("premises", *map(self.premise, premises)),) if premises else ()
        edge = self.app("rewrite", self.add(json.dumps(rule)), here, self.obj(value), *children)
        return Claim(sort, term, value, self.app("witness", edge))

    def leaf(self, call):
        head, k, f, gamma, *fields = call.term
        if head == "chk.stepJ":
            d, n, x = fields
            result, ty, pair = call.value
            assert call.sort == REDUCTION and result == "res.ok" and ty == REDUCTION[1]
            assert pair[:3] == ("pr.mk", EXPR, EXPR)
            y, t = pair[3:]
            tag, p = "CheckedStep", ("ev.step", f, d, n)
        else:
            assert head == "chk.checkRes" and call.sort == RES and call.value == PASSED
            x, y, t = fields
            tag, p = "CheckedType", ("ev.check", f)
        return self.conclusion(tag, "Yes", YES, ("compare", k, gamma, x, y, t, p), call)

    def under(self, ctx, claim):
        """Extend an independently checked comparison at its outer end."""
        tag, setting, short, x, y, ty, ev = claim.term
        assert tag == "compare" and claim.value == YES
        small, large = short, ctx
        pairs = []
        while small != ("lds.nil",):
            if small[0] != "lds.cons" or large[:2] != small[:2]:
                raise ValueError("the common telescope changed a local declaration")
            pairs.append((small, large))
            small, large = small[2], large[2]
        initial = self.conclusion("PrefixNil", "Yes", YES, ("ctx.prefix", small, large))
        for small, large in reversed(pairs):
            initial = self.conclusion("PrefixCons", "Yes", YES, ("ctx.prefix", small, large), initial)
        goal = "compare", setting, ctx, x, y, ty, ("ev.outer", short, ev)
        return self.conclusion("OuterContext", "Yes", YES, goal, initial, claim)

    def reverse(self, claim):
        _, k, gamma, x, y, t, p = claim.term
        return self.conclusion("Symmetry", "Yes", YES, ("compare", k, gamma, y, x, t, ("ev.symm", p)), claim)

    def join(self, left, right):
        _, k, gamma, x, mid, t, p = left.term
        _, k2, gamma2, other, y, u, q = right.term
        if (k, gamma, mid, t) != (k2, gamma2, other, u):
            raise ValueError("the typed cut does not match")
        return self.conclusion(
            "Transitivity", "Yes", YES, ("compare", k, gamma, x, y, t, ("ev.trans", mid, p, q)), left, right
        )

    def chain(self, claims):
        if not claims:
            raise ValueError("a typed comparison needs evidence")
        if len(claims) == 1:
            return claims[0]
        half = len(claims) // 2
        return self.join(self.chain(claims[:half]), self.chain(claims[half:]))

    def write(self, source, claim, *, change=None, release=False, shared_goal=False):
        """Serialize one candidate from a proof graph. No verdict is implied."""
        target = claim.term if change is None else change
        shared_goal = shared_goal or self.shared_operands
        if shared_goal:
            # Evidence may itself be an operand. Keep repeated citations
            # shared in the claim as well as in its proof.
            goal = self.proposition(claim, target)
        if release:
            self.slots.clear()
            self.citations.clear()
            self.owned_slots.clear()
            self.fragments.clear()
        if shared_goal:
            source.write("(check-proof ")
            write_shared(source, self.terms, goal)
        else:
            source.write(f"(prove {sort_text(claim.sort)} {render(target)} ~> {render(claim.value)} ")
            write_shared(source, self.terms, claim.witness)
        source.write(")\n")
        if release:
            self.terms.clear()
            self.shared_operands = False

    def submit(self, binary, program, path, claim, budget, *, change=None, release=False, shared_goal=False):
        with NamedTemporaryFile(mode="w+", encoding="utf-8", dir=path.parent, suffix=".tcalc") as source:
            source.write(program + "\n")
            start = source.tell()
            self.write(source, claim, change=change, release=release, shared_goal=shared_goal)
            source.seek(0)
            [reply] = invoke(binary, budget, path.name, stdin=source)
            source.seek(start)
            receipt = source.read()
        expected = "checked" if change is None else "invalid-witness"
        if not reply.startswith(f"(proof {expected} "):
            path.with_suffix(".unverified").write_text(receipt)
            observed = forms(reply)[0]
            raise ComputationError(
                "replay", observed[1], f"{path.name}: expected {expected}, received {reply}", receipt
            )
        path.write_text(receipt)
        print(path.name, path.stat().st_size, "bytes", reply, flush=True)
        return receipt


def same_proposition(left, right):
    """Compare every public operand without unfolding shared evidence."""
    index = Evidence()

    def fields(text):
        source = SharedTerms(text)
        claim = source[len(source) - 1]
        if len(claim) != 7 or claim[:2] != ("app", '"prove"'):
            raise ValueError("expected a shared prove root")
        return tuple(fold_table(source, slot, index.add) for slot in claim[2:-1])

    return fields(left) == fields(right)


class RuleApplications:
    """Factor nested, premised rewrites through native witness abstractions.

    For each rule of arity n the shared prefix has a single function

      λ site result p₁ … pₙ. witness (rewrite rule site result (premises p₁ … pₙ))

    Every use supplies its own site, result and ordered premises. The
    original claim and outer witness remain directly readable. The
    interpreter opens the applications and rechecks every occurrence.
    """

    def __init__(self, text):
        self.table = SharedTerms(text)
        claim = self.table[len(self.table) - 1]
        if len(claim) != 7 or claim[:2] != ("app", '"prove"'):
            raise ValueError("expected a shared prove root")
        self.root = int(claim[-1])
        self.templates = {}
        self.applications = 0
        prefix = Evidence()
        # Prefixing a table changes every address. Reject a bad or
        # unused reference before it could acquire another meaning.
        used = bytearray(len(self.table) + 1)
        for i in range(1, len(self.table) + 1):
            node = self.table[i - 1]
            if isinstance(node, tuple) and node[0] in ("app", "lam"):
                for ref in node[2:] if node[0] == "app" else node[1:]:
                    index = int(ref)
                    if not 0 < index < i:
                        raise ValueError("the proof refers to a later or missing term")
                    used[index] = 1
            instance = self.instance(i, node)
            if instance is None:
                continue
            key, args = instance
            self.applications += 1
            if key not in self.templates:
                label = self.table[key[0] - 1]
                site, result, *children = (
                    prefix.add(("bound", j)) for j in reversed(range(len(args)))
                )
                group = prefix.app("premises", *children)
                rule = prefix.app("rewrite", prefix.add(label), site, result, group)
                fn = prefix.app("witness", rule)
                for _ in args:
                    fn = prefix.add(("lam", fn))
                self.templates[key] = fn
        if used.count(0) != 2:
            raise ValueError("a shared proof contains unused terms")
        self.prefix = prefix.terms
        self.shift = range(len(self.prefix), len(self) + 1)

    def instance(self, i, node):
        if i == self.root or len(node) != 3 or node[:2] != ("app", '"witness"'):
            return None
        rule = self.table[int(node[-1]) - 1]
        if len(rule) != 6 or rule[:2] != ("app", '"rewrite"'):
            return None
        name, site, result, group = map(int, rule[2:])
        premises = self.table[group - 1]
        if premises[:2] != ("app", '"premises"') or len(premises) < 3:
            return None
        if not isinstance(self.table[name - 1], str):
            return None
        return (name, len(premises) - 2), (site, result, *map(int, premises[2:]))

    def __len__(self):
        return len(self.prefix) + len(self.table)

    def __getitem__(self, index):
        if index < len(self.prefix):
            return self.prefix[index]
        index -= len(self.prefix)
        node = self.table[index]
        instance = self.instance(index + 1, node)
        if instance is None:
            return map_node(node, self.shift)
        key, args = instance
        return "app", '"@apply"', self.templates[key], *(self.shift[i] for i in args)

    def write(self, output):
        output.write("(check-proof ")
        write_shared(output, self, len(self))
        output.write(")\n")


EMPTY = ("lds.nil",)
ZERO = ("lv.zero",)


def pending(message):
    return ComputationError("typed-proposal", "pending", message)


def exploratory(error):
    return error.stage == "typed-proposal" or (error.stage == "proposal" and error.verdict == "incomplete")


@dataclass(frozen=True)
class ProjectionInfo:
    """Fields used by the ProjectionBeta rule of CheckedCalls."""
    parameters: tuple
    constructor: tuple
    universes: tuple
    fields: tuple
    domains: tuple
    result: tuple

    @classmethod
    def from_record(cls, record):
        tag, _, parameters, _, _, constructor, universes, fields, _, _, domains, result = record
        if tag != "sr.mk":
            raise ValueError(f"unexpected structure descriptor {tag}")
        return cls(parameters, constructor, universes, fields, domains, result)


def declared_head(term):
    while term[0] == "e.app":
        term = term[1]
    return term


def operation(term):
    arity = 0
    while term[0] == "e.app":
        term = term[1]
        arity += 1
    # The same symbol at different universe instances suggests a cut.
    # The function premise still compares both complete instances.
    if arity and term[0] == "e.const":
        return term[:2], arity
    if arity and term[0] == "e.proj":
        return term[:3], arity
    return None


def defer_congruence(x, y):
    """Try reducing the whole application before comparing its parts.

    Distinct functions can agree at one input. Distinct arguments can
    also give the same result together, as in 1 + 1 and 2 + 0. In both
    cases congruence stays available if reduction alone is insufficient.
    """
    changed = False
    while x[0] == y[0] == "e.app":
        if x[2] != y[2]:
            if changed or x[2][0] == "e.lam" or y[2][0] == "e.lam":
                return True
            changed = True
        x, y = x[1], y[1]
    return x[0] in ("e.lam", "e.let") or y[0] in ("e.lam", "e.let")


class TypedDerivation:
    """One immutable declaration environment, with typed cuts and shared leaves."""

    def __init__(self, binary, program, operations, universes, fuel, search_budget):
        self.binary = binary
        self.program = program
        self.k = ("kx", *MODE, *HOST[:2], operations, universes, ("safety.safe",))
        self.search_budget = search_budget
        self.fuel = fuel
        # A chain of reductions is separate from the depth allowed for
        # each of its leaves. Follow Check.runChain's initial allowance.
        self.chain = (fuel - 1) ** 2 + 2 if fuel else 0
        self.graph = Evidence()
        self.leaves = {}
        self.values = {}
        self.calls = None
        self.resumed = 0
        self.drafting = False
        self.exhausted = {}
        self.comparisons = {}
        self.cuts = {}
        self.reductions = {}
        self.stepping = set()
        self.projected = {}
        self.active = set()
        self.exposing = set()
        self.required = {}
        self.initial = {}
        self.extended = 0
        self.laws = None
        self.suspended = {}
        self.snapshot = None
        self.reads = None

    def cite(self, program, text):
        """Include an earlier proof as a candidate in the same complete host."""
        if program != self.program:
            raise ValueError("the comparison uses another theory or environment")
        proof = self.graph.import_comparison(text, self.k, self.calls[0] if self.drafting else None)
        ctx, x, y = proof.term[2:5]
        self.comparisons.setdefault((ctx, x, y), proof)
        if (ctx, y, x) not in self.comparisons:
            self.comparisons[ctx, y, x] = self.graph.reverse(proof)
        # A checked comparison can expose a requested constructor even
        # when both operands are applications. Keep these directed cuts
        # separate from reductions with no particular head requested.
        for start, end in ((x, y), (y, x)):
            edge = self.comparisons[ctx, start, end]
            head = declared_head(end)
            if head[0] == "e.const" and start != end:
                self.cuts.setdefault((ctx, start, head[1]), edge)
            if start[0] in ("e.app", "e.let", "e.proj") and end[0] not in ("e.app", "e.let", "e.proj"):
                self.cuts.setdefault((ctx, start, None), edge)
        return proof

    def frontier(self):
        # The source, checker setting and bounds are fixed. Each proof
        # table only grows, so a change of size invalidates suspensions.
        return tuple(map(len, (
            self.leaves, self.exhausted, self.comparisons, self.cuts, self.reductions, self.projected,
        )))

    def guarded(self, name, key):
        if self.reads is not None:
            self.reads[name].add(key)
        return key in getattr(self, name)

    def guards(self, reads):
        return {name: keys.intersection(getattr(self, name)) for name, keys in reads.items()}

    def inherit(self, reads):
        if self.reads is not None:
            for name, keys in reads.items():
                self.reads[name].update(keys)

    @contextmanager
    def saved_calls(self, target, previous, *, draft=False):
        """Keep native proof proposals across an interrupted chapter.

        The store indexes complete Transform commands by the original
        program and query. A stand-alone request rechecks its answer
        immediately. A draft can defer replay to its complete root.
        """
        if previous is None:
            yield
            return
        import sqlite3

        with ExitStack() as stack:
            output = stack.enter_context(closing(sqlite3.connect(target, isolation_level=None)))
            output.execute("CREATE TABLE IF NOT EXISTS calls (id BLOB PRIMARY KEY, proposal BLOB)")
            sources = [output]
            if previous.is_file() and previous.resolve() != target.resolve():
                uri = previous.resolve().as_uri() + "?mode=ro"
                sources.append(stack.enter_context(closing(sqlite3.connect(uri, uri=True))))
            self.calls = sources
            self.theory = hashlib.sha256(self.program.encode())
            self.drafting = draft
            try:
                yield
            finally:
                self.calls = None
                self.drafting = False

    def from_saved(self, sort, term, expression):
        prefix = f"(prove {sort_text(sort)} {expression} ~> "
        key = self.theory.copy()
        key.update(prefix.encode())
        address = key.digest()
        for source in self.calls:
            row = source.execute("SELECT proposal FROM calls WHERE id = ?", (address,)).fetchone()
            if row is None:
                continue
            try:
                text = zlib.decompress(row[0]).decode()
                if not text.startswith(prefix):
                    continue
                if self.drafting:
                    # In a draft only the answer guides further search.
                    # The entire proof of each selected answer will be
                    # checked as a premise of the final declaration.
                    end = text.index(" (shared (terms ", len(prefix))
                    [value] = forms(text[len(prefix):end])
                    ref = ProposedCall(address, hashlib.sha256(row[0]).digest())
                    claim = Claim(sort, term, unquote(value), self.graph.add(ref))
                else:
                    [statement] = forms(text)
                    if len(statement) != 6 or statement[-1][0] != "shared":
                        continue
                    [verdict] = execute(self.binary, self.program, text, self.search_budget)
                    if not verdict.startswith("(proof checked "):
                        continue
                    claim = self.graph.imported(text)
                    if claim.sort != sort or claim.term != term:
                        continue
            except (ValueError, AssertionError, IndexError, zlib.error):
                continue
            self.resumed += 1
            if source is not self.calls[0]:
                self.calls[0].execute("INSERT OR REPLACE INTO calls VALUES (?, ?)", (address, row[0]))
            return claim

        choices = proposals(
            self.binary, self.program, sort, expression, self.search_budget, strict=True
        )
        value, witness = functional_result(expression, choices)
        result = unquote(forms(value)[0])
        if self.drafting or result[0] not in ("res.no", "res.out"):
            # A bounded refusal or exhaustion can occur in a draft.
            # Keep its evidence separate from answers offered on restart.
            if result[0] in ("res.no", "res.out"):
                address = b"bounded:" + address
            proof = zlib.compress(f"{prefix}{value} {witness})".encode(), level=1)
            self.calls[0].execute("INSERT OR REPLACE INTO calls VALUES (?, ?)", (address, proof))
            if self.drafting:
                ref = ProposedCall(address, hashlib.sha256(proof).digest())
                return Claim(sort, term, result, self.graph.add(ref))
        return Claim(sort, term, result, self.graph.import_witness(forms(witness)[0]))

    def share_value(self, value):
        """Share the syntax returned by calls, keeping every derivation."""
        if not isinstance(value, tuple):
            return value
        if value in self.values:
            return self.values[value]
        node = tuple(map(self.share_value, value))
        self.values[node] = node
        return node

    def ask(self, sort, *term):
        key = sort, term
        if key in self.exhausted:
            raise ComputationError("proposal", "incomplete", self.exhausted[key])
        if key not in self.leaves:
            try:
                expression = render(term)
                if self.calls is not None:
                    claim = self.from_saved(sort, term, expression)
                else:
                    choices = proposals(
                        self.binary, self.program, sort, expression, self.search_budget,
                        strict=True, add=self.graph.add,
                    )
                    value, slot = functional_result(expression, choices)
                    claim = Claim(sort, term, unquote(forms(value)[0]), slot)
            except ComputationError as reason:
                # The program and work allowance are fixed for this run.
                # Other derivations remain available at this same goal.
                if reason.stage == "proposal" and reason.verdict == "incomplete":
                    self.exhausted[key] = str(reason)
                elif reason.stage == "proposal" and reason.verdict == "refused":
                    # Preserve the unanswered request for the stock reader.
                    # A returned res.no is a different observation.
                    reason.unanswered = term
                raise
            self.leaves[key] = Claim(sort, term, self.share_value(claim.value), claim.witness)
        return self.leaves[key]

    def compare(self, label, ctx, x, y, ty, evidence, *premises):
        return self.graph.conclusion(
            label, "Yes", YES, ("compare", self.k, ctx, x, y, ty, evidence), *premises
        )

    def synthesis(self, ctx, x, y):
        f = number(self.fuel)
        task = ("task.synth", ctx, x, y)
        result = self.ask(RESULT, "chk.run", self.k, f, task)
        if result.value[0] != "res.ok":
            raise pending("synthesis returned " + result.value[0])
        le = self.ask("Bool", "num.le", f, f)
        known = self.graph.conclusion(
            "SettledValue", RESULT, result.value, ("settled", self.k, f, f, task), le, result
        )
        return self.compare("SynthesizedType", ctx, x, y, result.value[2], ("ev.synth", f, f), known)

    def cast(self, claim, ty):
        _, _, ctx, _, _, source, _ = claim.term
        if source == ty:
            return claim
        return self.convert(claim, self.equal(ctx, source, ty))

    def convert(self, claim, conversion):
        """Apply a typed conversion, proving the universe of the conversion itself."""
        _, k, ctx, x, y, source, ev = claim.term
        if k != self.k or conversion.term[1:4] != (k, ctx, source):
            raise ValueError("the conversion starts at a different type or scope")
        conversion = self.expose(conversion, "e.sort")
        ty, sort, p = conversion.term[4:]
        return self.compare(
            "Conversion", ctx, x, y, ty, ("ev.cast", source, sort[1], p, ev), conversion, claim
        )

    def expose(self, claim, head):
        """Keep each type reduction until the required product or universe appears."""
        if claim.term[5][0] == head:
            return claim
        ctx = claim.term[2]
        key = ctx, claim.term[5], head
        if self.guarded("exposing", key):
            raise pending("cycle while checking the type of a conversion")
        self.exposing.add(key)
        try:
            seen = set()
            for _ in range(self.chain):
                ty = claim.term[5]
                if ty in seen:
                    break
                seen.add(ty)
                move = self.step(ctx, ty, False)
                if not move:
                    break
                claim = self.convert(claim, move)
                if claim.term[5][0] == head:
                    return claim
            raise pending(f"type reduction has not exposed {head}")
        finally:
            self.exposing.remove(key)

    def under(self, ctx, terms, derive):
        """Try the same judgment at the shortest self-contained telescope."""
        if ctx == EMPTY:
            return None
        small = self.telescope(ctx, max(map(self.depth, terms)))
        if small == ctx:
            return None
        try:
            proof = derive(small)
        except ComputationError as reason:
            if not exploratory(reason):
                raise
            return None
        if proof is not None:
            self.extended += 1
            return self.graph.under(ctx, proof)
        return None

    def seek(self, name, key, known, attempt):
        """Suspend only while the whole proof frontier and its guards agree.

        A delayed attempt is never negative evidence. Any new proof, an
        exposed head or a change to an observed recursion guard wakes it.
        """
        if key in known:
            return known[key]
        if self.guarded(name, key):
            raise pending("cycle while proposing a typed comparison")

        start = self.frontier()
        if self.snapshot != start:
            self.suspended.clear()
            self.snapshot = start
        previous = self.suspended.get((name, key))
        if previous is not None:
            reads, guards, missing = previous
            if self.guards(reads) == guards:
                self.inherit(reads)
                if missing is None:
                    return None
                stage, verdict, detail, comparison = missing
                error = ComputationError(stage, verdict, detail)
                if comparison is not None:
                    error.comparison = comparison
                raise error

        parent = self.reads
        self.reads = {"active": set(), "stepping": set(), "exposing": set()}
        stack = getattr(self, name)
        stack.add(key)
        defer, missing = False, None
        try:
            proof = attempt(*key)
            if proof is None:
                defer = True
            else:
                known[key] = proof
            return proof
        except ComputationError as reason:
            if exploratory(reason):
                defer = True
                missing = reason.stage, reason.verdict, str(reason), getattr(reason, "comparison", None)
            raise
        finally:
            stack.remove(key)
            reads, self.reads = self.reads, parent
            if self.frontier() == start:
                self.inherit(reads)
                if defer:
                    self.suspended[name, key] = reads, self.guards(reads), missing

    def step(self, ctx, x, numeral):
        return self.seek("stepping", (ctx, x, numeral), self.reductions, self.weak_head)

    def weak_head(self, ctx, x, numeral):
        proof = self.under(ctx, (x,), lambda short: self.step(short, x, numeral))
        if proof is None:
            proof = self.propose_step(ctx, x, numeral)
        if proof is not None:
            assert proof.term[1:4] == (self.k, ctx, x)
        return proof

    def propose_step(self, ctx, x, numeral):
        if (ctx, x, None) in self.cuts:
            return self.cuts[ctx, x, None]
        try:
            proof = self.spine_step(ctx, x)
            if proof:
                return proof
        except ComputationError as reason:
            if not exploratory(reason):
                raise
        try:
            result = self.ask(
                REDUCTION, "chk.stepJ", self.k, number(self.fuel), ctx, truth(True), truth(numeral), x
            )
            if result.value[0] == "res.ok":
                return self.graph.leaf(result)
            if result.value[0] == "res.no":
                return None
            raise pending("the typed head step exhausted its recursion fuel")
        except ComputationError as error:
            if not exploratory(error):
                raise
            if x[0] == "e.proj":
                child = self.step(ctx, x[3], False)
                if child:
                    return self.project(ctx, x[1], x[2], child)
            if x[0] != "e.app":
                raise
            # A large application can re-use a checked step in its function
            # or argument. Both other sides and the result type are required.
            f, a = x[1:]
            # A lambda at this position already had its beta attempt.
            # Retrying the identical body at each binder doubles failed work.
            if f[0] != "e.lam":
                fn = self.step(ctx, f, False)
                if fn:
                    return self.apply(ctx, fn, self.equal(ctx, a, a))
            arg = self.step(ctx, a, numeral)
            if arg:
                return self.apply(ctx, self.equal(ctx, f, f), arg)
            raise

    def equations(self, name):
        if self.laws is None:
            self.laws = {}
            for line in self.program.splitlines():
                if not line.startswith('(relation-table "eqns-for"'):
                    continue
                for tag, key, value in forms(line)[0][3:]:
                    assert tag == "tuple"
                    self.laws[unquote(key)] = tuple(elements("eqns", unquote(value)))
        return self.laws.get(name, ())

    def rewrite(self, ctx, x):
        """Use a declared equation, with a proof for each supplied argument.

        Matching only proposes arguments. A selected equation must be safe
        and present at its named slot. Application, beta and conversion
        recover the *original* term even for non-linear patterns.
        """
        head = declared_head(x)
        if head[0] != "e.const":
            return None
        name = head[1]
        for index, law in enumerate(self.equations(name)):
            shape = "Opt", ("Pair", ("Levels",), ("Exprs",))
            match = self.ask(shape, "eqn.match", law, x)
            if match.value[0] != "opt.some":
                continue
            permitted = self.ask("Bool", "eqn.allowed", self.k[-1], law[-1])
            if permitted.value != truth(True):
                continue
            levels, args = match.value[2][3:]
            lhs, rhs, ty = (self.ask("Expr", "e.instL", levels, v).value for v in law[2:5])
            citation = "ev.eqn", name, levels, count(index)
            proof = self.ask("Yes", "compare", self.k, ctx, lhs, rhs, ty, citation)
            if proof.value != YES:
                continue
            for arg in elements("es", args):
                proof = self.apply(ctx, proof, self.equal(ctx, arg, arg))
                if proof.term[3][1][0] == "e.lam":
                    beta = self.cast(self.beta(ctx, proof.term[3]), proof.term[5])
                    proof = self.graph.join(self.graph.reverse(beta), proof)
            if proof.term[3] != x:
                left = self.cast(self.equal(ctx, x, proof.term[3]), proof.term[5])
                proof = self.graph.join(left, proof)
            return proof
        return None

    def argument_path(self, ctx, item, constructor=None):
        """Compare an operand once, stopping at a constructor or a literal."""
        numeral = constructor is None
        path, seen = [], set()
        for _ in range(self.chain):
            ready = item[0] == "e.nat" if numeral else declared_head(item)[:2] == ("e.const", constructor)
            if ready or item in seen:
                break
            seen.add(item)
            try:
                edge = None
                if not numeral and self.cuts:
                    edge = self.cuts.get((ctx, item, constructor)) or self.under(
                        ctx, (item,), lambda short: self.cuts.get((short, item, constructor))
                    )
                if edge is None:
                    edge = self.step(ctx, item, numeral)
            except ComputationError as reason:
                if not path or not exploratory(reason):
                    raise
                break
            if not edge or edge.term[4] in seen:
                break
            path.append(edge)
            item = edge.term[4]
        if not path:
            return None
        ty = path[0].term[5]
        try:
            return self.graph.chain([self.cast(e, ty) for e in path])
        except ComputationError as reason:
            if not exploratory(reason):
                raise
            # A shorter checked cut still permits the next comparison.
            return path[0]

    def under_projection(self, ctx, x):
        """Check the scrutinee before reading its field."""
        _, name, index, item = x
        info = self.ask(("Opt", ("StructRec",)), "chk.structRec", self.k[3], name)
        if info.value[0] != "opt.some":
            return None
        try:
            path = self.argument_path(ctx, item, ProjectionInfo.from_record(info.value[2]).constructor)
            if not path:
                return self.projection_beta(ctx, x)
            proof = self.project(ctx, name, index, path)
        except ComputationError as reason:
            if not exploratory(reason):
                raise
            proof = self.abstract_projection(ctx, name, index, item, reduce=True)
            if not proof:
                raise
        self.projected.setdefault((ctx, proof.term[4]), proof)
        return proof

    def local_instance(self, ctx, term):
        """Try one open term at the same parameter in different scopes.

        Instantiating at index zero peels intervening slots from a
        candidate body. Only an exact reconstruction can be used. The
        actual variable is typed in the caller's full telescope and beta
        checks both the term and its type under that telescope.
        """
        position = self.depth(term) - 1
        if position <= 0:
            return None
        slot = "e.bvar", count(position)
        local = "e.bvar", count(0)
        try:
            body = term
            for _ in range(position):
                body = self.ask("Expr", "e.inst", body, local, count(0)).value
            if self.ask("Expr", "e.inst", body, slot, count(0)).value != term:
                return None
            proof = self.specialize(ctx, body, self.equal(ctx, slot, slot))
        except ComputationError as reason:
            if not exploratory(reason):
                raise
            return None
        if proof.term[2:5] != (ctx, term, term):
            raise ValueError("the open body recovered different operands")
        return proof

    def abstract_projection(self, ctx, name, index, subject, *, reduce=False):
        """Check a field once at a variable, then supply the real argument.

        A structure's type may repeat a large argument of its producer.
        Abstract a whole argument of the spine. The imported lift moves the
        others under the binder. Beta then checks the original field and
        instantiates its dependent type.
        """
        head, args = subject, []
        while head[0] == "e.app":
            args.append(head[2])
            head = head[1]
        source = "e.proj", name, index, subject
        for selected in dict.fromkeys(args):
            if selected[0] not in ("e.app", "e.let", "e.lam", "e.pi", "e.proj"):
                continue
            try:
                move = self.step(ctx, selected, False) if reduce else None
                if reduce and (not move or move.term[4] == selected):
                    continue
                lifted = self.ask("Expr", "e.lift", head).value
                for arg in reversed(args):
                    parameter = (
                        ("e.bvar", count(0)) if arg == selected else self.ask("Expr", "e.lift", arg).value
                    )
                    lifted = "e.app", lifted, parameter
                body = "e.proj", name, index, lifted
                if move:
                    proof = self.specialize(ctx, body, move)
                else:
                    domain = self.equal(ctx, selected, selected).term[5]
                    beta = self.beta(ctx, ("e.app", ("e.lam", domain, body), selected))
                    proof = self.graph.join(self.graph.reverse(beta), beta)
            except ComputationError as reason:
                if not exploratory(reason):
                    raise
                continue
            if proof.term[3] != source:
                raise ValueError("abstracting an argument changed the original field")
            return proof
        return None

    @staticmethod
    def argument_sites(term):
        """Decompose an application at each argument, from right to left."""
        rest = []
        while term[0] == "e.app":
            yield term[1], term[2], reversed(rest)
            rest.append(term[2])
            term = term[1]

    def field_through_family(self, ctx, name, index, subject):
        """Project at an abbreviated type and discharge the abbreviation.

        In F (C a b), the computation of F may need to see C. Then bind b
        and keep C visible. For a lambda motive, try binding its argument
        directly. Each proposal includes a conversion of the actual
        scrutinee and a zeta step at the original field address.
        """
        _, _, _, x, y, ty, _ = subject.term
        if x != y or (ctx != EMPTY and x[0] != "e.bvar"):
            # Check one variable under the original telescope, then
            # specialize it with the supplied typed scrutinee comparison.
            local = "lds.cons", ("ld.c", ty), ctx
            variable = "e.bvar", count(0)
            try:
                base = self.equal(local, variable, variable)
                field = self.field_through_family(local, name, index, base)
                return self.transport(ctx, field, subject) if field else None
            except ComputationError as reason:
                if not exploratory(reason):
                    raise
                return None

        def lift(term):
            return self.ask("Expr", "e.lift", term).value

        def sites():
            for family, item, rest in self.argument_sites(ty):
                outer = family, tuple(rest)
                if family[0] == "e.lam":
                    yield item, (outer,)
                for constructor, parameter, trailing in self.argument_sites(item):
                    yield parameter, ((constructor, tuple(trailing)), outer)
                if family[0] != "e.lam":
                    yield item, (outer,)

        def bindings():
            for parameter, path in sites():
                if parameter[0] not in ("e.app", "e.let", "e.proj", "e.lam", "e.pi"):
                    continue
                try:
                    value = self.equal(ctx, parameter, parameter)
                except ComputationError as reason:
                    if not exploratory(reason):
                        raise
                    continue
                # A recursor can infer a large motive instance where the
                # receiving family simply expects Nat. Prove the conversion
                # before extending the telescope. Keep the original reading
                # available if that choice does not expose the constructor.
                before = path[0][0]
                try:
                    fn = self.equal(ctx, before, before)
                    _, at_domain = self.application_premises(ctx, fn, value)
                    if at_domain is not value:
                        yield at_domain, path
                except ComputationError as reason:
                    if not exploratory(reason):
                        raise
                yield value, path

        for value, path in bindings():
            parameter = value.term[3]
            try:
                local = "lds.cons", ("ld.l", value.term[5], parameter), ctx
                unfolded = self.step(local, ("e.bvar", count(0)), False)
                if not unfolded or unfolded.term[4] != lift(parameter):
                    continue
                conversion = self.graph.reverse(unfolded)
                for before, after in path:
                    fn = lift(before)
                    conversion = self.apply(local, self.equal(local, fn, fn), conversion)
                    for original in after:
                        term = lift(original)
                        conversion = self.apply(local, conversion, self.equal(local, term, term))
                if ctx == EMPTY:
                    original = self.graph.under(local, subject)
                else:
                    variable = lift(x)
                    original = self.equal(local, variable, variable)
                converted = self.convert(self.cast(original, conversion.term[3]), conversion)
                field = self.project(local, name, index, converted, abbreviate=False)
                step = self.close_let(value, field)
            except ComputationError as reason:
                if not exploratory(reason):
                    raise
                continue
            if step.term[4] != ("e.proj", name, index, x):
                raise ValueError("the local definition changed the field address")
            return self.graph.join(self.graph.reverse(step), step)
        return None

    def parameterized_field(self, ctx, name, index, subject):
        """Check the field at a variable with let-bound type arguments.

        In the telescope Γ, z : S A B, a := A, b := B the variable z can
        also be checked at S a b. Eliminate b and a by zeta, then apply
        the projection body to the two actual scrutinees by beta.
        """
        domain = subject.term[5]
        head, args = domain, []
        while head[0] == "e.app":
            args.append(head[2])
            head = head[1]
        if head[:2] != ("e.const", name):
            return None
        args.reverse()
        named = dict.fromkeys(a for a in args if a[0] in ("e.app", "e.let", "e.lam", "e.pi", "e.proj"))
        if not named:
            return None

        def lift(n, value):
            return self.ask("Expr", "e.liftN", count(n), count(0), value).value

        local = "lds.cons", ("ld.c", domain), ctx
        bindings = []
        for i, original in enumerate(named):
            value = lift(1 + i, original)
            premise = self.equal(local, value, value)
            bindings.append(premise)
            local = "lds.cons", ("ld.l", premise.term[5], value), local
            named[original] = "e.bvar", count(len(named) - 1 - i)

        conversion = self.equal(local, head, head)
        for arg in args:
            if arg in named:
                unfolded = self.step(local, named[arg], False)
                if not unfolded:
                    raise pending("the local type argument did not unfold")
                proof = self.graph.reverse(unfolded)
            else:
                value = lift(1 + len(bindings), arg)
                proof = self.equal(local, value, value)
            conversion = self.apply(local, conversion, proof)

        variable = "e.bvar", count(len(bindings))
        source = self.convert(self.equal(local, variable, variable), conversion)
        field = self.project(local, name, index, source, abbreviate=False)
        for premise in reversed(bindings):
            step = self.close_let(premise, field)
            field = self.graph.join(self.graph.reverse(step), step)
        result = self.transport(ctx, field, subject)
        expected = tuple(("e.proj", name, index, x) for x in subject.term[3:5])
        if result.term[3:5] != expected:
            raise ValueError("the field recovered different scrutinees")
        return result

    def project(self, ctx, name, index, subject, *, abbreviate=True):
        _, _, _, x, y, ty, ev = subject.term
        f = number(self.fuel)
        try:
            field = self.ask(RESULT, "chk.projAt", self.k, f, ctx, name, index, x, ty)
            if field.value[0] == "res.out":
                raise pending("projection exhausted its recursion fuel")
        except ComputationError as reason:
            if not abbreviate or not exploratory(reason):
                raise
            if x == y:
                proof = self.local_instance(ctx, ("e.proj", name, index, x))
                if proof:
                    return proof
            if declared_head(ty)[:2] != ("e.const", name):
                proof = self.field_through_family(ctx, name, index, subject)
                if proof:
                    return proof
            if x == y:
                proof = self.abstract_projection(ctx, name, index, x)
                if proof:
                    return proof
            proof = self.parameterized_field(ctx, name, index, subject)
            if proof:
                return proof
            reason.comparison = (
                ctx, ("e.proj", name, index, x), ("e.proj", name, index, y), [str(reason)]
            )
            raise
        if field.value[0] != "res.ok":
            raise pending("projection returned " + field.value[0])
        return self.compare(
            "Projection", ctx, ("e.proj", name, index, x), ("e.proj", name, index, y),
            field.value[2], ("ev.proj", ty, f, ev), subject, field
        )

    def projection_beta(self, ctx, x):
        """Check the field address and independently type both endpoints."""
        _, name, index, subject = x
        info = self.ask(("Opt", ("StructRec",)), "chk.structRec", self.k[3], name)
        if info.value[0] != "opt.some":
            return None
        record = ProjectionInfo.from_record(info.value[2])
        spine = self.ask(("Pair", ("Expr",), ("Exprs",)), "e.spine", subject, ("es.nil",))
        head, args = spine.value[3:]
        if head[:2] != ("e.const", record.constructor):
            return None
        valid = self.ask("Bool", "nat.lt", index, record.fields)
        arity = self.ask("Nat", "nat.add", record.parameters, record.fields)
        length = self.ask("Nat", "es.len", args)
        if valid.value != truth(True) or arity.value != length.value:
            raise pending("the requested constructor field is out of range")
        slot = self.ask("Nat", "nat.add", record.parameters, index)
        found = self.ask(("Opt", ("Expr",)), "es.get", args, slot.value)
        if found.value[0] != "opt.some":
            raise pending("missing field in a fully applied constructor")
        # A projection must check the complete constructor application,
        # including the universe arguments and fields it will discard.
        levels = head[2]
        level_count = self.ask("Nat", "lvs.len", levels)
        if level_count.value != record.universes:
            raise pending("the constructor has the wrong number of universe arguments")
        telescope = self.ask("Expr", "e.forallTel", record.domains, record.result)
        specialized = self.ask("Expr", "e.instL", levels, telescope.value)
        fuel = number(self.fuel)
        walked = self.ask(RESULT, "chk.walk", self.k, fuel, ctx, ("gd.arg",), count(0), specialized.value, args)
        if walked.value[0] != "res.ok":
            raise pending("constructor arguments returned " + walked.value[0])
        y = found.value[2]
        # A previous congruence already types its endpoint. Cite that
        # exact path in reverse and forward to recover the diagonal.
        arrival = self.projected.get((ctx, x))
        if arrival is None:
            left = self.project(ctx, name, index, self.equal(ctx, subject, subject))
        else:
            left = self.graph.join(self.graph.reverse(arrival), arrival)
        ty = left.term[5]
        right = self.cast(self.equal(ctx, y, y), ty)
        return self.compare(
            "ProjectionBeta", ctx, x, y, ty, ("ev.field", fuel, left.term[6], right.term[6]),
            info, spine, valid, arity, length, slot, found, level_count, telescope, specialized, walked, left, right
        )

    def projection(self, ctx, x, y):
        return self.project(ctx, x[1], x[2], self.equal(ctx, x[3], y[3]))

    def proof_constructor(self, ctx, pattern, subject):
        """Compare a major proof with the suggested constructor at its proposition.

        The constructor proposal may have the wrong indices. The typed
        irrelevance rule needs both inhabitants at the very same type.
        """
        candidate = self.ask(RESULT, "chk.ctorFor", self.k, number(self.fuel), ctx, pattern, subject)
        if candidate.value[0] != "res.ok":
            return None
        return self.irrelevance(ctx, subject, candidate.value[2])

    def equation_step(self, ctx, x):
        """Use an equation or expose its major premise by a typed step."""
        proof = self.rewrite(ctx, x)
        if proof:
            return proof
        pattern = self.ask(("Opt", ("Expr",)), "chk.majorPat", self.k[4], x)
        if pattern.value[0] == "opt.some":
            try:
                argument = self.proof_constructor(ctx, pattern.value[2], x[2])
            except ComputationError as reason:
                if not exploratory(reason):
                    raise
                argument = None
            if not argument:
                head = declared_head(pattern.value[2])
                if head[0] == "e.const":
                    argument = self.argument_path(ctx, x[2], head[1])
                else:
                    argument = self.step(ctx, x[2], False)
            if argument:
                return self.apply(ctx, self.equal(ctx, x[1], x[1]), argument)
        return None

    def literal_argument(self, ctx, head, args):
        """For a licensed operation, first bring a reducible input to a literal."""
        for i, selected in enumerate(args):
            if selected[0] == "e.nat":
                continue
            move = self.argument_path(ctx, selected)
            if not move:
                continue
            result = self.equal(ctx, head, head)
            for j in reversed(range(len(args))):
                arg = move if i == j else self.equal(ctx, args[j], args[j])
                result = self.apply(ctx, result, arg)
            return result
        # The imported checker computes at literals. Open inputs can
        # also admit a defining equation or a delta step.
        return None

    def spine_step(self, ctx, x):
        """Check the head once and apply its proof to the typed arguments."""
        head, args = x, []
        while head[0] == "e.app":
            args.append(head[2])
            head = head[1]
        if head[0] == "e.proj":
            proof = self.under_projection(ctx, head)
        elif head[0] == "e.lam" and args:
            proof = self.beta(ctx, ("e.app", head, args.pop()))
        elif head[0] == "e.let":
            proof = self.zeta(ctx, head)
        elif head[0] == "e.const" and args:
            if self.equations(head[1]):
                # An equation can fire at a prefix of an application.
                # Keep the trailing arguments to reapply at their own types.
                args.clear()
                while x[0] == "e.app":
                    proof = self.equation_step(ctx, x)
                    if proof:
                        break
                    args.append(x[2])
                    x = x[1]
                else:
                    return None
            else:
                op = self.ask(("Opt", ("NatOp",)), "ops.find", self.k[5], head[1])
                if op.value[0] == "opt.some":
                    return self.literal_argument(ctx, head, args)
                proof = self.step(EMPTY, head, False)
                if proof and ctx != EMPTY:
                    proof = self.graph.under(ctx, proof)
        else:
            return None
        if proof:
            for a in reversed(args):
                proof = self.apply(ctx, proof, self.equal(ctx, a, a))
        return proof

    def local_definition(self, ctx, x, y):
        """Compare two bindings, then check both bodies under the left one."""
        _, domain, value, body = x
        types = self.expose(self.equal(ctx, domain, y[1]), "e.sort")
        values = self.cast(self.equal(ctx, value, y[2]), domain)
        local = "lds.cons", ("ld.l", domain, value), ctx
        bodies = self.equal(local, body, y[3])
        ty = bodies.term[5]
        result = self.ask("Expr", "e.inst", ty, value, count(0))
        evidence = "ev.let", types.term[5][1], ty, types.term[6], values.term[6], bodies.term[6]
        return self.compare("Let", ctx, x, y, result.value, evidence, types, values, bodies, result)

    def zeta(self, ctx, subject):
        """Substitute the checked value in the body and its dependent type."""
        _, domain, value, body = subject
        checked = self.cast(self.equal(ctx, value, value), domain)
        local = "lds.cons", ("ld.l", domain, value), ctx
        inner = self.equal(local, body, body)
        return self.close_let(checked, inner)

    def close_let(self, checked, inner):
        _, _, ctx, value, other, domain, _ = checked.term
        _, _, local, body, rhs, ty, _ = inner.term
        assert local == ("lds.cons", ("ld.l", domain, value), ctx)
        assert value == other and body == rhs
        subject = "e.let", domain, value, body
        result = self.ask("Expr", "e.inst", body, value, count(0))
        target = self.ask("Expr", "e.inst", ty, value, count(0))
        evidence = "ev.zeta", ty, checked.term[6], inner.term[6]
        return self.compare(
            "Zeta", ctx, subject, result.value, target.value, evidence, checked, inner, result, target
        )

    def beta(self, ctx, subject):
        _, (_, domain, body), arg = subject
        local = "lds.cons", ("ld.c", domain), ctx
        first = self.equal(local, body, body)
        second = self.cast(self.equal(ctx, arg, arg), domain)
        return self.contract(ctx, first, second)

    def contract(self, ctx, first, second):
        """One checked beta contraction from the two operand proofs."""
        _, _, local, body, other, ty, p = first.term
        _, _, outer, arg, rhs, domain, q = second.term
        assert local == ("lds.cons", ("ld.c", domain), ctx) and outer == ctx
        assert body == other and arg == rhs
        subject = "e.app", ("e.lam", domain, body), arg
        result = self.ask("Expr", "e.inst", body, arg, count(0))
        target = self.ask("Expr", "e.inst", ty, arg, count(0))
        evidence = "ev.beta", ty, p, q
        return self.compare(
            "Beta", ctx, subject, result.value, target.value, evidence, first, second, result, target
        )

    def specialize(self, ctx, body, move):
        """Transport a body through a change of its argument.

        Apply the same abstraction on both sides. If the result types
        differ, first transport the codomain itself at its checked sort.
        """
        domain = move.term[5]
        local = "lds.cons", ("ld.c", domain), ctx
        checked = self.equal(local, body, body)
        return self.transport(ctx, checked, move)

    def transport(self, ctx, checked, move):
        domain = move.term[5]
        local = "lds.cons", ("ld.c", domain), ctx
        if move.term[3] == move.term[4]:
            step = self.contract(ctx, checked, move)
            return self.graph.join(self.graph.reverse(step), step)
        parameter = self.expose(self.equal(ctx, domain, domain), "e.sort")
        back = self.graph.reverse(move)
        first = self.graph.join(move, back)
        second = self.graph.join(back, move)

        def path(proof):
            fn = self.abstract(ctx, parameter, proof)
            left = self.contract(ctx, proof, first)
            right = self.contract(ctx, proof, second)
            return self.graph.reverse(left), self.apply(ctx, fn, move), right

        left, middle, right = path(checked)
        if right.term[5] != middle.term[5]:
            ty = checked.term[5]
            sort = self.expose(self.equal(local, ty, ty), "e.sort")
            conversion = self.graph.chain(path(sort))
            right = self.convert(right, self.graph.reverse(conversion))
        return self.graph.chain([left, middle, right])

    def diagonal(self, ctx, x, y):
        # A typed reduction is already enough to type its source.
        assert x == y
        edge = self.step(ctx, x, False)
        if not edge:
            raise pending("no typed reduction available for the source")
        return self.graph.join(edge, self.graph.reverse(edge))

    def application(self, ctx, x, y):
        fn = self.equal(ctx, x[1], y[1])
        return self.apply(ctx, fn, self.equal(ctx, x[2], y[2]))

    def application_premises(self, ctx, fn, arg):
        assert fn.term[1:3] == arg.term[1:3] == (self.k, ctx)
        fn = self.expose(fn, "e.pi")
        return fn, self.cast(arg, fn.term[5][1])

    def apply(self, ctx, fn, arg):
        fn, arg = self.application_premises(ctx, fn, arg)
        x = "e.app", fn.term[3], arg.term[3]
        y = "e.app", fn.term[4], arg.term[4]
        _, domain, body = fn.term[5]
        inst = self.ask("Expr", "e.inst", body, x[2], count(0))
        ev = ("ev.app", domain, body, fn.term[6], arg.term[6])
        return self.compare("Application", ctx, x, y, inst.value, ev, fn, arg, inst)

    def abstract(self, ctx, domain, body):
        _, _, _, a, b, sort, p = domain.term
        _, _, local, x, y, ty, q = body.term
        assert local == ("lds.cons", ("ld.c", a), ctx) and sort[0] == "e.sort"
        evidence = "ev.lam", sort[1], p, q
        return self.compare(
            "Abstraction", ctx, ("e.lam", a, x), ("e.lam", b, y), ("e.pi", a, ty),
            evidence, domain, body,
        )

    def binder(self, ctx, x, y):
        domain = self.expose(self.equal(ctx, x[1], y[1]), "e.sort")
        ty = domain.term[5]
        extended = "lds.cons", ("ld.c", x[1]), ctx
        body = self.equal(extended, x[2], y[2])
        if x[0] == "e.lam":
            return self.abstract(ctx, domain, body)
        body = self.expose(body, "e.sort")
        v = body.term[5][1]
        sort = "e.sort", ("lv.imax", ty[1], v)
        ev = ("ev.pi", ty[1], v, domain.term[6], body.term[6])
        return self.compare("Product", ctx, x, y, sort, ev, domain, body)

    def irrelevance(self, ctx, x, y):
        """Both inhabitants and their shared proposition must be checked."""
        left = self.equal(ctx, x, x)
        ty = left.term[5]
        prop = self.cast(self.equal(ctx, ty, ty), ("e.sort", ZERO))
        right = self.cast(self.equal(ctx, y, y), ty)
        return self.compare(
            "ByIrrelevance", ctx, x, y, ty, ("ev.irrel", prop.term[6], left.term[6], right.term[6]),
            prop, left, right
        )

    def common_reduct(self, ctx, x, y):
        # Preserve early applications on each path. The other side may
        # recover a matching head only after many reductions. A shared
        # head suggests congruence and every argument still needs a proof.
        paths = [[], []]
        seen = [{x: 0}, {y: 0}]
        current = [x, y]
        applications = [{operation(x): x}, {operation(y): y}]
        stopped = [False, False]
        incomplete = []
        delayed = []

        def finish(a, b, bridge=None):
            left = paths[0][: seen[0][a]]
            right = paths[1][: seen[1][b]]
            proof = left + ([bridge] if bridge else []) + [self.graph.reverse(e) for e in reversed(right)]
            ty = (bridge or proof[0]).term[5]
            return self.graph.chain([self.cast(e, ty) for e in proof])

        for _ in range(self.chain):
            for i in range(2):
                if stopped[i]:
                    continue
                try:
                    edge = self.step(ctx, current[i], bool(i))
                except ComputationError as reason:
                    if not exploratory(reason):
                        raise
                    # The other side can still reach this endpoint.
                    stopped[i] = True
                    incomplete.append(reason)
                    continue
                if not edge or edge.term[4] in seen[i]:
                    stopped[i] = True
                    continue
                paths[i].append(edge)
                current[i] = edge.term[4]
                seen[i][current[i]] = len(paths[i])
                if current[i] in seen[1 - i]:
                    return finish(current[i], current[i])
                head = operation(current[i])
                if head and head not in applications[i]:
                    applications[i][head] = current[i]
                    if head in applications[1 - i]:
                        a, b = (s[head] for s in applications)
                        if defer_congruence(a, b):
                            delayed.append((a, b))
                            continue
                        try:
                            return finish(a, b, self.application(ctx, a, b))
                        except ComputationError as reason:
                            if not exploratory(reason):
                                raise
            if all(stopped):
                break
        for a, b in delayed:
            try:
                return finish(a, b, self.application(ctx, a, b))
            except ComputationError as reason:
                if not exploratory(reason):
                    raise
        # Head reduction can expose a binder on either side. Its domain
        # and body need separate comparisons under the correct telescope.
        a, b = current
        compatible = (
            declared_head(a) == declared_head(b)
            or (a[0] == b[0] and a[0] in ("e.pi", "e.lam", "e.sort", "e.let"))
            or (a[0] == "e.const" and a[:2] == b[:2])
            or (a[0] == "e.proj" and a[:3] == b[:3])
        )
        if (x, y) != (a, b) and compatible:
            return finish(a, b, self.equal(ctx, a, b))
        if incomplete:
            raise incomplete[0]
        raise pending(
            f"no common reduct after {len(paths[0])} left and {len(paths[1])} right steps for {x[0]}, {y[0]}"
        )

    def depth(self, expr):
        """Suggest a telescope length from the greatest loose index."""
        if expr in self.required:
            return self.required[expr]
        kind, *args = expr
        if kind == "e.bvar":
            depth = 1 + index(args[0])
        elif kind in ("e.lam", "e.pi"):
            depth = max(self.depth(args[0]), self.depth(args[1]) - 1)
        elif kind == "e.let":
            depth = max(self.depth(args[0]), self.depth(args[1]), self.depth(args[2]) - 1)
        elif kind == "e.proj":
            depth = self.depth(args[2])
        elif kind == "e.app":
            depth = max(map(self.depth, args))
        elif kind in ("e.sort", "e.const", "e.nat", "e.str"):
            depth = 0
        else:
            raise pending("unknown expression when proposing a local context")
        self.required[expr] = depth
        return depth

    def telescope(self, ctx, depth):
        """Include every earlier declaration used by a retained type or let value."""
        key = ctx, depth
        if key in self.initial:
            return self.initial[key]
        rest, kept = ctx, []
        while rest != EMPTY and len(kept) < depth:
            _, local, rest = rest
            kept.append(local)
            depth = max(depth, len(kept) + max(map(self.depth, local[1:])))
        result = ctx if rest == EMPTY else sequence("lds", kept)
        self.initial[key] = result
        return result

    def equal(self, ctx, x, y):
        return self.seek("active", (ctx, x, y), self.comparisons, self.propose_equality)

    def propose_equality(self, ctx, x, y):
        proof = self.under(ctx, (x, y), lambda short: self.equal(short, x, y))
        if proof is not None:
            return proof
        plans = []
        if x[0] == y[0] == "e.app" and (
            declared_head(x) == declared_head(y) or (operation(x) and operation(x) == operation(y))
        ):
            if x != y and defer_congruence(x, y):
                plans.append(self.common_reduct)
            plans.append(self.application)
        elif x[0] == "e.proj" and x[:3] == y[:3]:
            plans.append(self.projection)
        elif x[0] == y[0] and x[0] in ("e.pi", "e.lam"):
            plans.append(self.binder)
        elif x[0] == y[0] == "e.let":
            plans.append(self.local_definition)
        if x == y:
            # A cut at a term former lets all occurrences reuse the
            # same proof of each child, independently of call depth.
            plans.extend((self.synthesis, self.diagonal))
        else:
            if self.common_reduct not in plans:
                plans.append(self.common_reduct)
            plans.append(self.synthesis)
            if x[0] != "e.sort" and y[0] != "e.sort":
                plans.append(self.irrelevance)
        reasons = []
        child = None
        for plan in plans:
            try:
                proof = plan(ctx, x, y)
            except ComputationError as reason:
                if not exploratory(reason):
                    raise
                reasons.append(f"{plan.__name__} {reason}")
                # A failed proof-irrelevance fallback may merely
                # report that a data type lives above Prop.
                if child is None and plan != self.irrelevance:
                    child = getattr(reason, "comparison", None)
                continue
            assert proof.term[1:5] == (self.k, ctx, x, y)
            return proof
        error = pending(" | ".join(dict.fromkeys(reasons))[:300])
        # Keep one concrete unresolved subgoal from this failed path.
        # Alternative plans that later succeed leave no failure record.
        error.comparison = child or (ctx, x, y, reasons)
        raise error

    def declaration(self, declaration):
        kind, name, universes, ty, value, *safety = declaration
        if (kind, safety) not in [("d.thm", []), ("d.defn", [("safety.safe",)])]:
            raise pending(f"no typed publication rule for {kind} with safety {safety}")
        assert universes == self.k[6]
        header = [
            self.ask("Bool", "decl.fresh", self.k[3], name),
            self.ask("Bool", "name.quot", name),
            self.ask("Bool", "e.levelWF", universes, ty),
            self.ask("Bool", "e.levelWF", universes, value),
        ]
        if [entry.value for entry in header] != list(map(truth, [True, False, True, True])):
            raise pending("freshness, reserved name or universe check failed")
        left = self.equal(EMPTY, ty, ty)
        if kind == "d.thm":
            left = self.cast(left, ("e.sort", ZERO))
        else:
            left = self.expose(left, "e.sort")
        right = self.cast(self.equal(EMPTY, value, value), ty)
        request = ("judge.safe", *self.k[1:6], left.term[5][1], left.term[6], right.term[6], declaration)
        label = "Theorem" if kind == "d.thm" else "Definition"
        return self.graph.conclusion(label, "Yes", YES, request, *header, left, right)


def propose_typed(
    binary, program, declaration, operations, fuel, search_budget, path,
    *, comparisons=None, calls=None, plan_only=False,
):
    run = TypedDerivation(binary, program, operations, declaration[2], fuel, search_budget)
    journal = path.with_suffix(".calls")
    if plan_only and calls is None:
        calls = journal
    try:
        with run.saved_calls(journal, calls, draft=True):
            if comparisons is not None:
                # A cut carries its original theory, relation tables
                # and complete judgment. Native replay checks every use.
                original = (comparisons / "environment.tcalc").read_text()
                for candidate in sorted(comparisons.glob("*.receipt")):
                    run.cite(original, candidate.read_text())
            root = run.declaration(declaration)
            if run.drafting:
                count = run.graph.store_draft(root, run.calls[0], program)
                print(path.name, count, "reachable draft terms", flush=True)
    except ComputationError as error:
        if hasattr(error, "comparison"):
            # Render only the unresolved comparison that reaches the root.
            ctx, left, right, attempts = error.comparison
            detail = {
                "setting": render(run.k), "fuel": fuel, "allowance": search_budget,
                "context": render(ctx), "left": render(left), "right": render(right),
                "attempts": attempts,
            }
            path.with_suffix(".subgoal.json").write_text(json.dumps(detail, indent=2) + "\n")
        raise
    print(
        path.name, len(run.leaves), "answered calls,", run.resumed, "resumed,",
        len(run.exhausted), "unfinished calls,",
        run.extended, "outer context extensions,",
        len(run.graph.terms), "proposal terms before selecting the root", flush=True,
    )
    if calls is None:
        with path.open("w", encoding="utf-8") as candidate:
            run.graph.write(candidate, root, release=True, shared_goal=True)
    elif not plan_only:
        del root, run
        gc.collect()
        assemble_typed(path, program)


def assemble_typed(path, program):
    """Produce one untrusted, independently checkable proof from a closed draft."""
    import sqlite3

    graph = Evidence()
    uri = path.with_suffix(".calls").resolve().as_uri() + "?mode=ro"
    with closing(sqlite3.connect(uri, uri=True)) as journal:
        root = graph.load_draft(journal, program)
    graph.slots.clear()
    with path.open("w", encoding="utf-8") as stream:
        stream.write("(check-proof ")
        write_shared(stream, graph.terms, root)
        stream.write(")\n")


def typed_receipt(
    binary, program, declaration, operations, fuel, search_budget, path, *, comparisons=None, calls=None
):
    """Retain a complete proposal if the separate check is interrupted."""
    candidate = path.with_suffix(".proposal")
    propose_typed(
        binary, program, declaration, operations, fuel, search_budget, candidate,
        comparisons=comparisons, calls=calls,
    )
    gc.collect()
    receipt = replay_typed(binary, program, declaration, operations, candidate, directory=path.parent)
    path.write_text(receipt)
    candidate.unlink()
    return receipt


def replay_typed(binary, program, declaration, operations, proposal, *, directory=None):
    """Check a supplied proof at the exact current setting and declaration."""
    # The checker and the returned proof read the same snapshot. Its
    # construction graph and large parsing buffers can be released first.
    with TemporaryFile(mode="w+", encoding="utf-8", dir=directory) as source:
        text = proposal.read_text()
        inputs, subject = typed_operands(proof_statement(text))
        if inputs != ("judge.safe", *MODE, *HOST[:2], operations) or subject != declaration:
            raise ValueError(f"{proposal.name} has different declaration operands")
        source.write(program + "\n")
        start = source.tell()
        source.write(text)
        size = source.tell() - start
        del text, inputs, subject
        gc.collect()
        source.seek(0)
        [verdict] = invoke(binary, 4_000_000_000, proposal.name, stdin=source)
        source.seek(start)
        receipt = source.read()
    if not verdict.startswith("(proof checked "):
        raise ComputationError("replay", forms(verdict)[0][1], verdict[:160], receipt)
    print(proposal.name, size, "bytes", verdict, flush=True)
    return receipt


def verify_projection(binary, program, name, constructor, location):
    """The two projections of a stock pair have different types."""
    levels = sequence("lvs", [ZERO, ("lv.succ", ZERO)])
    prop, universe = ("e.sort", ZERO), ("e.sort", ("lv.succ", ZERO))
    pair = "e.app", ("e.app", ("e.const", name, levels), prop), universe
    gamma = "lds.cons", ("ld.c", pair), EMPTY
    x = "e.bvar", count(0)
    run = TypedDerivation(binary, program, HOST[2], count(0), 32, 1_900_000)
    subject = run.equal(gamma, x, x)
    left = run.project(gamma, name, count(0), subject)
    right = run.project(gamma, name, count(1), subject)
    assert (left.term[5], right.term[5]) == (prop, universe)
    run.graph.submit(binary, program, location / "projection.receipt", left, 30_000_000)
    run.graph.submit(
        binary, program, location / "projection.refused", left, 30_000_000, change=right.term
    )

    # The same projection under a lambda can use the variable in
    # either outer slot. A nearer declaration has exactly the same
    # type, so only the checked occurrence distinguishes it.
    retained = None
    opened = "e.lam", prop, ("e.proj", name, count(0), ("e.bvar", count(1)))
    for i in (1, 3):
        scope = sequence("lds", [("ld.c", pair)] * (i + 1))
        term = "e.lam", prop, ("e.proj", name, count(0), ("e.bvar", count(i + 1)))
        checked = run.local_instance(scope, term)
        assert checked.term[3:5] == (term, term)
        body = run.comparisons[gamma, opened, opened]
        assert retained is None or body is retained
        retained = body
        run.graph.submit(binary, program, location / f"open-field-{i}.receipt", checked, 30_000_000)
        wrong = (*checked.term[:3], opened, opened, *checked.term[5:])
        run.graph.submit(
            binary, program, location / f"open-field-{i}.refused", checked, 30_000_000, change=wrong
        )

    # A constructor field sits beyond the parameters. Both projected
    # values are in scope, so a substitution of one for the other tests
    # the address and conversion evidence, independently of formation.
    gamma = "lds.cons", ("ld.c", prop), EMPTY
    maker = "e.const", constructor, levels
    for argument in [prop, universe, x, prop]:
        maker = "e.app", maker, argument

    # A fresh reading of one term must cite its original slot without
    # retaining another object per occurrence.
    slot = run.graph.obj(maker)
    retained_count = len(run.graph.citations)
    copy = unquote(forms(render(maker))[0])
    assert copy is not maker and run.graph.obj(copy) == slot
    assert len(run.graph.citations) == retained_count
    # Two distinct substitutions give the very same expression. Both
    # the different inputs and the two witnesses must still be present.
    first = run.ask("Expr", "e.inst", maker, x, count(0))
    second = run.ask("Expr", "e.inst", x, maker, count(0))
    assert first.value == maker and first.value is second.value
    assert first.term != second.term and first.witness != second.witness

    # Seek the constructor beneath an applied identity. The comparison
    # is supplied in reverse and neither endpoint is a bare constant.
    hidden = "e.app", ("e.lam", pair, x), maker
    opening = run.graph.reverse(run.beta(gamma, hidden))
    text = run.graph.submit(
        binary, program, location / "constructor-cut.receipt", opening, 30_000_000, shared_goal=True
    )
    reused = TypedDerivation(binary, program, HOST[2], count(0), 32, 1_900_000)
    reused.cite(program, text)
    path = reused.argument_path(gamma, hidden, constructor)
    assert path.term[3:5] == (hidden, maker) and path.term[6][0] == "ev.symm"
    assert not reused.leaves and (gamma, hidden, name) not in reused.cuts
    reused.graph.submit(binary, program, location / "constructor-return.receipt", path, 30_000_000)
    reused.graph.submit(
        binary, program, location / "constructor-return.refused", path, 30_000_000,
        change=(*path.term[:4], hidden, *path.term[5:]),
    )

    for i, answer in enumerate([x, prop]):
        got = run.projection_beta(gamma, ("e.proj", name, count(i), maker))
        assert got.term[4] == answer
        run.graph.submit(binary, program, location / f"field{i}.receipt", got, 30_000_000)
        run.graph.submit(
            binary, program, location / f"field{i}.refused", got, 30_000_000,
            change=(*got.term[:4], x if i else prop, *got.term[5:]),
        )

    # Keep the first field fixed. The other field and every universe
    # argument still participate in the typing of the application.
    fewer_levels = "e.const", constructor, sequence("lvs", [ZERO])
    for argument in [prop, universe, x, prop]:
        fewer_levels = "e.app", fewer_levels, argument
    for index, malformed, expected in (
        (2, maker, "the requested constructor field is out of range"),
        (0, maker[1], "the requested constructor field is out of range"),
        (0, fewer_levels, "the constructor has the wrong number of universe arguments"),
        (0, ("e.app", maker[1], x), "constructor arguments returned res.no"),
    ):
        try:
            run.projection_beta(gamma, ("e.proj", name, count(index), malformed))
        except ComputationError as reason:
            if reason.stage != "typed-proposal" or str(reason) != expected:
                raise
        else:
            raise AssertionError(f"unchecked projection, expected {expected}")

    # Abstract the second argument. The first is a local of the same
    # type, so omitting its lift would silently capture it as the second.
    alias = "e.app", ("e.lam", prop, x), x
    same_type = "e.const", constructor, sequence("lvs", [ZERO, ZERO])
    same_type = "e.app", ("e.app", same_type, prop), prop
    supplied = "e.app", ("e.app", same_type, x), alias
    captured = "e.app", ("e.app", same_type, alias), alias
    distinct = sequence("lds", [("ld.c", prop), ("ld.c", prop)])
    different = "e.app", ("e.app", same_type, x), ("e.bvar", count(1))
    assert run.local_instance(distinct, different) is None
    factored = run.abstract_projection(gamma, name, count(0), supplied)
    field = "e.proj", name, count(0), supplied
    assert factored.term[3:6] == (field, field, prop)
    run.graph.submit(binary, program, location / "abstract-field.receipt", factored, 30_000_000)
    other = "e.proj", name, count(0), captured
    run.graph.submit(
        binary, program, location / "abstract-field.refused", factored, 30_000_000,
        change=(*factored.term[:3], other, other, *factored.term[5:]),
    )

    # Reducing the second field at the parameter leaves the first in place.
    move = run.abstract_projection(gamma, name, count(1), supplied, reduce=True)
    after = "e.app", ("e.app", same_type, x), x
    assert move.term[3:5] == (("e.proj", name, count(1), supplied), ("e.proj", name, count(1), after))
    run.graph.submit(binary, program, location / "field-step.receipt", move, 30_000_000)
    bad = (*move.term[:4], ("e.proj", name, count(1), captured), *move.term[5:])
    run.graph.submit(binary, program, location / "field-step.refused", move, 30_000_000, change=bad)

    # Each type parameter depends on a different earlier proposition.
    # Check the field at the aliases, then discharge both definitions
    # and supply a scrutinee which itself takes a beta step.
    y = "e.bvar", count(1)
    family = "e.const", name, sequence("lvs", [ZERO, ZERO])
    for parameter in (x, y):
        family = "e.app", family, ("e.pi", parameter, prop)
    scope = sequence("lds", [("ld.c", family), ("ld.c", prop), ("ld.c", prop)])
    actual = run.ask("Expr", "e.lift", family).value
    redex = "e.app", ("e.lam", actual, x), x
    path = run.beta(scope, redex)
    selected = run.parameterized_field(scope, name, count(0), path)
    assert selected.term[5] == ("e.pi", y, prop)
    run.graph.submit(binary, program, location / "field-parameters.receipt", selected, 30_000_000)
    captured_type = "e.pi", ("e.bvar", count(2)), prop
    wrong = (*selected.term[:5], captured_type, selected.term[6])
    run.graph.submit(
        binary, program, location / "field-parameters.refused", selected, 30_000_000, change=wrong
    )

    # A family whose constructor is exposed only by reduction. The
    # argument to abbreviate depends on the earlier variable x.
    hidden = "e.app", ("e.lam", universe, x), ("e.pi", x, prop)
    body = "e.app", ("e.const", name, sequence("lvs", [ZERO, ZERO])), x
    body = "e.app", body, ("e.pi", ("e.bvar", count(2)), prop)
    applied = "e.app", ("e.lam", universe, body), hidden
    scope = sequence("lds", [("ld.c", applied), ("ld.c", prop), ("ld.c", prop)])
    selected = run.field_through_family(scope, name, count(0), run.equal(scope, x, x))
    assert selected.term[3:5] == (("e.proj", name, count(0), x),) * 2
    run.graph.submit(binary, program, location / "family-field.receipt", selected, 30_000_000)
    captured_type = "e.pi", ("e.bvar", count(2)), prop
    wrong = (*selected.term[:5], captured_type, selected.term[6])
    run.graph.submit(
        binary, program, location / "family-field.refused", selected, 30_000_000, change=wrong
    )

    # A lambda motive applied to an expression can conceal a pair.
    # The closed subject can keep its checked proof under the new let.
    kind = ("lv.succ", ZERO)
    args = sequence("lvs", [kind, kind])
    family = "e.app", ("e.app", ("e.const", name, args), universe), universe
    closed = "e.const", constructor, args
    for argument in [universe, universe, prop, prop]:
        closed = "e.app", closed, argument
    inferred = "e.app", ("e.lam", universe, universe), prop
    argument = "e.app", ("e.lam", inferred, x), prop
    assert run.equal(EMPTY, argument, argument).term[5] == inferred
    motive = "e.app", ("e.lam", universe, family), argument
    original = run.cast(run.equal(EMPTY, closed, closed), motive)
    selected = run.field_through_family(EMPTY, name, count(0), original)
    assert selected.term[3:6] == (("e.proj", name, count(0), closed),) * 2 + (universe,)
    evidence = selected.term[6]
    assert evidence[0] == "ev.trans" and evidence[1][:3] == ("e.let", universe, argument)
    run.graph.submit(binary, program, location / "motive-field.receipt", selected, 30_000_000)
    # Replacing the intermediate type while keeping the same evidence
    # requires a conversion in the other direction.
    altered = "e.let", inferred, *evidence[1][2:]
    wrong = (*selected.term[:6], ("ev.trans", altered, *evidence[2:]))
    run.graph.submit(
        binary, program, location / "motive-domain.refused", selected, 30_000_000, change=wrong
    )
    wrong = (*selected.term[:4], ("e.proj", name, count(1), closed), *selected.term[5:])
    run.graph.submit(
        binary, program, location / "motive-field.refused", selected, 30_000_000, change=wrong
    )

    # A beta step hidden under the projector needs congruence before
    # the field can be read. The free value remains under the same binder.
    alias = "e.app", ("e.lam", pair, x), maker
    subject = "e.proj", name, count(0), alias
    result = run.equal(gamma, subject, x)
    run.graph.submit(binary, program, location / "projection-beta.receipt", result, 30_000_000)
    other = "e.proj", name, count(1), alias
    run.graph.submit(
        binary, program, location / "projection-beta.refused", result, 30_000_000,
        change=(*result.term[:3], other, *result.term[4:]),
    )


def verify_proof_constructor(binary, program, nat, eq, refl, location):
    """The constructor guess at x = y must also check at those exact indices."""
    levels = sequence("lvs", [("lv.succ", ZERO)])
    ty = "e.const", nat, ("lvs.nil",)
    family = "e.app", ("e.const", eq, levels), ty
    x, y = ("e.bvar", count(0)), ("e.bvar", count(1))

    def local(other):
        proposition = "e.app", ("e.app", family, x), other
        return sequence("lds", [("ld.c", proposition), ("ld.c", ty), ("ld.c", ty)])

    # The new proof occupies index zero and shifts x to index one.
    good, changed = local(x), local(y)
    constructor = "e.app", ("e.app", ("e.const", refl, levels), ty), y
    proof = "e.bvar", count(0)
    run = TypedDerivation(binary, program, HOST[2], count(0), 16, 500_000)
    for context in (good, changed):
        guess = run.ask(RESULT, "chk.ctorFor", run.k, number(run.fuel), context, constructor, proof)
        assert guess.value == ("res.ok", ("Expr",), constructor)
    checked = run.proof_constructor(good, constructor, proof)
    assert checked and checked.term[3:5] == (proof, constructor)
    run.graph.submit(binary, program, location / "major.receipt", checked, 500_000)
    wrong = (*checked.term[:2], changed, *checked.term[3:])
    run.graph.submit(binary, program, location / "major.refused", checked, 500_000, change=wrong)
    try:
        witness = run.proof_constructor(changed, constructor, proof)
    except ComputationError as reason:
        if not exploratory(reason):
            raise
    else:
        assert witness is None, "a constructor guess crossed two distinct indices"


def verify_recursor(binary, program, nat, zero, successor, recursor, location):
    """Match the successor law in the stock Nat block and replay its instantiation."""
    levels = sequence("lvs", [])
    ty = "e.const", nat, levels
    z = "e.const", zero, levels
    arg = "e.app", ("e.const", successor, levels), z
    term = "e.const", recursor, sequence("lvs", [("lv.succ", ZERO)])
    for item in [("e.lam", ty, ty), z, ("e.lam", ty, ("e.lam", ty, ("e.bvar", count(1)))), arg]:
        term = "e.app", term, item
    run = TypedDerivation(binary, program, HOST[2], count(0), 32, 1_900_000)
    # Constructor expansion and arithmetic arguments read numerals in
    # opposite directions. A proof for one reading cannot supply the other.
    assert run.step(EMPTY, z, False) is None
    literal = run.step(EMPTY, z, True)
    assert literal.term[4] == ("e.nat", number(0))
    assert run.step(EMPTY, z, False) is None
    run.graph.submit(binary, program, location / "literal.receipt", literal, 500_000)
    wrong = (*literal.term[:-1], (*literal.term[-1][:-1], truth(False)))
    run.graph.submit(binary, program, location / "literal.refused", literal, 500_000, change=wrong)

    # Only the major premise changes. Two nested beta reductions leave
    # one typed application of the recursor to the exposed constructor.
    identity = "e.lam", ty, ("e.bvar", count(0))
    once = "e.app", identity, arg
    twice = "e.app", identity, once
    hidden = "e.app", term[1], twice
    recovered = run.spine_step(EMPTY, hidden)
    assert recovered.term[3:5] == (hidden, term)
    run.graph.submit(binary, program, location / "major-path.receipt", recovered, 30_000_000)
    shorter = (*recovered.term[:4], ("e.app", term[1], once), *recovered.term[5:])
    run.graph.submit(
        binary, program, location / "major-path.refused", recovered, 30_000_000, change=shorter,
    )

    edge = run.rewrite(EMPTY, term)
    assert edge.term[3] == term and edge.term[4] != term
    run.graph.submit(binary, program, location / "rule.receipt", edge, 30_000_000)
    run.graph.submit(
        binary, program, location / "rule.refused", edge, 30_000_000,
        change=(*edge.term[:4], arg, *edge.term[5:]),
    )

    # Universe arguments can agree without sharing syntax.
    level = "lv.succ", ZERO
    motive = "e.lam", ty, ty

    def motive_at(u):
        return "e.app", ("e.const", recursor, sequence("lvs", [u])), motive

    x = motive_at(level)
    y = motive_at(("lv.max", ZERO, level))
    same = run.equal(EMPTY, x, y)
    assert same.term[6][0] == "ev.app"
    run.graph.submit(binary, program, location / "level-application.receipt", same, 30_000_000)
    bad = motive_at(("lv.succ", level))
    run.graph.submit(
        binary, program, location / "level-application.refused", same, 30_000_000,
        change=(*same.term[:4], bad, *same.term[5:]),
    )


def verify_applications(binary, state, receipt, target):
    """The same child arguments open the same witness in the interpreter."""
    table = RuleApplications(receipt)
    assert 0 < len(table.templates) < table.applications
    with target.open("w", encoding="utf-8") as stream:
        table.write(stream)
    factored = target.read_text()
    assert same_proposition(factored, receipt)
    [same] = execute(binary, state, factored, 30_000_000)
    assert same.startswith("(proof checked "), same
    # Change just one parameter selection in the reusable proof body.
    altered = factored.replace("(bound 0)", "(bound 1)", 1)
    assert altered != factored
    [changed] = execute(binary, state, altered, 30_000_000)
    assert changed.startswith("(proof invalid-witness "), changed
    print(
        target.stem, len(table.templates), "abstractions,", table.applications,
        "applications,", len(receipt.encode()), "to", len(factored.encode()), "bytes", flush=True,
    )


def verify_support(binary, rules, state, receipt, fresh):
    """Replay the same declaration using only host facts cited in its proof."""
    from guest_derivations import display

    [request] = forms(receipt)
    tag, (table, *nodes), root = request[-1]
    assert (tag, table) == ("shared", "terms")
    facts = set()

    def collect(node):
        item = lexical(node)
        if isinstance(item, tuple) and item[:1] == ("fact",):
            facts.add(item[1:])
        return item

    fold_table(nodes, root, collect)
    lines = [rules]
    available = retained = 0
    for line in state.removeprefix(rules).splitlines():
        if line.startswith("(relation-table "):
            [(op, name, sorts, *rows)] = forms(line)
            kept = [row for row in rows if (name, sorts, row) in facts]
            lines.append(display((op, name, sorts, *kept)))
            available += len(rows)
            retained += len(kept)
    assert 0 < retained == len(facts) < available
    sparse = "\n".join(lines)
    assert sparse.count(fresh) == 1
    [same] = execute(binary, sparse, receipt, 30_000_000)
    assert same.startswith("(proof checked "), same
    # The absence of this name was a positive answer from the host.
    # An empty slot in the supplied table cannot establish freshness.
    [missing] = execute(binary, sparse.replace(fresh, ""), receipt, 30_000_000)
    assert missing.startswith("(proof invalid-witness "), missing
    return retained, available


def verify_declarations(binary, source, env, results, stock, work):
    """Derive a polymorphic definition and its theorem in source order."""
    location = work / "typed"
    location.mkdir(exist_ok=True)
    rules = compile_source(binary, source, location)

    def in_environment(path):
        original = path.read_text().splitlines()
        imported = iter(rules.splitlines())
        assert all(row in imported for row in original if row and not row.startswith("(relation-table"))
        return rules + "\n" + "\n".join(row for row in original if row.startswith("(relation-table"))

    pair = in_environment(work / "L07.Pair.after.tcalc")
    verify_projection(binary, pair, env.by_name[("L07", "Pair")], env.by_name[("L07", "Pair", "mk")], location)
    nat = in_environment(work / "Nat.after.tcalc")
    names = [env.by_name[("Nat", *suffix)] for suffix in [(), ("zero",), ("succ",), ("rec",)]]
    verify_recursor(binary, nat, *names, location)
    equality = in_environment(work / "Eq.after.tcalc")
    verify_proof_constructor(
        binary, equality, names[0], env.by_name[("Eq",)], env.by_name[("Eq", "refl")], location
    )
    from lean_course import verify_sparse_lookup

    verify_sparse_lookup(binary, rules, env, stock, location)
    code = RETURN
    expected = ["L07.myId", "L07.myId_eq"]
    returned = []
    for item, bounded in results:
        label = item["label"]
        if label not in expected:
            continue
        state = in_environment(work / f"{label}.environment.tcalc")
        (location / f"{label}.environment.tcalc").write_text(state)
        info = env.encode(item["record"])
        decl = submitted(info)
        run = TypedDerivation(binary, state, HOST[2], decl[2], 32, 1_900_000)
        root = run.declaration(decl)
        receipt = run.graph.submit(
            binary, state, location / f"{label}.receipt", root, 30_000_000, shared_goal=True
        )
        verify_applications(binary, state, receipt, location / f"{label}.applications")
        altered = (*decl[:3], WRONG, *decl[4:])
        run.graph.submit(
            binary,
            state,
            location / f"{label}.wrong-type",
            root,
            30_000_000,
            change=(*root.term[:-1], altered),
            shared_goal=True,
        )
        # A declaration consumes a fresh name. Repeating the same proof at
        # the already extended environment cannot reuse the freshness citation.
        pair = f"(tuple {render(decl[1])} "
        empty = pair + render(("opt.none", ("ConstInfo",))) + ")"
        filled = pair + render(("opt.some", ("ConstInfo",), info)) + ")"
        assert state.count(empty) == 1
        for route, proof in (("decl.check", bounded), ("judge.safe", receipt)):
            kept, size = verify_support(binary, rules, state, proof, empty)
            print(label, route, "replayed on", kept, "of", size, "host facts", flush=True)
        [answer] = execute(binary, state.replace(empty, filled), receipt, 30_000_000)
        assert answer.startswith("(proof invalid-witness "), (label, answer)
        try:
            replay_typed(binary, state, decl, HOST[2], location / f"{label}.wrong-type")
        except ValueError as error:
            assert "different declaration operands" in str(error)
        else:
            raise AssertionError("an altered typed proposal had the original operands")
        code += readback(env, item, receipt)
        returned.append(label)
    assert returned == expected
    observed = stock("returned-typed", code)
    assert all(f"RETURNED {n}" in observed for n in expected)
    print("Stock Lean rechecked both typed admissions and refused both changed types.")
