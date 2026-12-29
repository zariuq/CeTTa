"""Observations of compiled Transform programs, including exact witness replay.

The questions in direct_cases are fixture data. Only the generated Transform
program, data for a particular request, and native step choices reach the runner.
"""
from collections import Counter
from copy import deepcopy
from dataclasses import dataclass, field, replace
import json
from pathlib import Path
import re
import subprocess

from direct_suggestions import guided
from guest_transform import Result, render, run, step_labels
from transform_program import trees


class Gap(ValueError):
    """A missing interpretation of a source position or semantic obligation."""

    kind = "gap"


class Exhausted(Gap):
    kind = "budget"


class Incomplete(Gap):
    kind = "incomplete"


class NoWitness(Gap):
    kind = "no-witness"


def require_complete(status, budget):
    if status["finished"] != "true":
        if int(status["work"]) >= budget:
            raise Exhausted(f"work allowance {budget} exhausted in {status['states']} states")
        raise Incomplete(f"unfinished search {status}")


def one(text):
    [value] = trees(text)
    if not isinstance(value, list) or not value:
        raise ValueError(f"expected a nonempty form in {text[:80]}")
    return value


def labels(program, count):
    terms = trees(program)
    allowed = {"transform", "step", "native-binder", "space", "collection", "normal-carrier", "normal-cancel"}
    if not terms or any(not f or not isinstance(f, list) or f[0] not in allowed for f in terms):
        raise ValueError("unexpected program forms")
    if [t for t in terms if t[0] == "step"] != [["step", "one"]]:
        raise ValueError("expected exactly one single-step declaration")
    keys = [json.loads(f[1]) for f in terms if f[0] == "transform"]
    if len(set(keys)) != len(keys) or len(keys) != count:
        raise ValueError(f"expected {count} distinct transforms, got {len(keys)} with {len(set(keys))} labels")
    return keys


@dataclass
class Inventory:
    prefix: str
    origins: dict
    ports: dict
    modes: dict
    formation: int
    locals: dict = field(default_factory=dict)
    heads: dict = field(default_factory=dict)

    def arguments(self, claim):
        head, *args = claim
        if args and isinstance(args[-1], list) and args[-1][:1] == ["out"]:
            args[-1:] = args[-1][1:]
        if head not in self.ports:
            raise Gap(f"missing judgment signature for {head}")
        arity, names, sorts = self.ports[head]
        if len(args) != len(sorts):
            raise ValueError(f"judgment {head} needs {len(sorts)} arguments")
        return head, args, arity

    def call(self, claim):
        head, args, arity = self.arguments(claim)
        inputs = self.modes.get(head, range(arity))
        order = [*inputs, *(i for i in range(len(args)) if i not in inputs)]
        return [self.heads[head], *(args[i] for i in order)]


def inventory(reading, fields, program, inputs):
    """Check each source position against actual emitted labels, before execution."""
    rules, frames, formation, prefix, rewrites, sites, equations, laws, inferences, ports, slots = fields
    reading.rules, reading.frames = int(rules), int(frames)
    reading.rewrites, reading.equations = len(rewrites), len(equations)
    reading.explicit_equations, reading.inferences = len(laws), len(inferences)
    names = labels(program, reading.rules + reading.frames)
    prefix = json.loads(prefix)
    origins = {}
    if Counter(rewrites) != Counter(row[0] for row in sites):
        raise Gap("rewrite positions changed during presentation")
    for quoted, frames, roots in sites:
        name, frames, roots = json.loads(quoted), int(frames), int(roots)
        if not frames + roots:
            raise Gap(f"{name} has no contracted or contextual reading")
        reading.context_rules += int(not roots)
        reading.mixed_rules += int(bool(frames and roots))
        reading.emitted_rewrites += int(bool(roots))
        reading.positions += frames
        for position in range(frames + roots):
            key = f"{prefix}{position}.{name}" if position else name
            if key not in names or key in origins:
                raise Gap(f"missing or reused rewrite reading {key}")
            origins[key] = name
    if reading.positions != reading.frames:
        raise Gap(f"expected {reading.positions} context positions, found {reading.frames}")
    if Counter(laws) - Counter(equations):
        raise ValueError("an explicit equation has no authored occurrence")
    # Conversion may also be a declared judgment. Its positional alternatives
    # then appear as ordinary clauses, in addition to any exchange rules.
    for role, positions in (("inference", inferences), ("equation", laws)):
        for quoted in positions:
            name = json.loads(quoted)
            logical = re.compile(re.escape(prefix) + r"goal\.\d+\." + re.escape(name))
            forward = re.compile(re.escape(prefix) + r"equality\.forward\.\d+\." + re.escape(name))
            matched = [n for n in names if n == name or logical.fullmatch(n)
                       or role == "equation" and forward.fullmatch(n)]
            if not matched or any(n in origins for n in matched):
                raise Gap(f"missing or reused {role} position {name}")
            for n in matched:
                origins[n] = name
            if role == "equation":
                reading.emitted_equations += len(matched)
            else:
                reading.emitted_inferences += len(matched)
    heads = {json.loads(name): json.loads(head) for name, head, *_ in ports}
    declarations = {json.loads(name): (int(n), list(map(json.loads, fields)), list(map(json.loads, sorts)))
                    for name, _, n, fields, sorts in ports}
    modes = {json.loads(head): list(map(int, indices)) for head, indices in trees(inputs)[0]}
    locals_ = {json.loads(label): [("$" + json.loads(name), trees(json.loads(sort))[0]) for name, sort in params]
               for label, params in slots}
    return Inventory(prefix, origins, declarations, modes, int(formation), locals_, heads)


def native(binary, program, request, budget, limit, selection=None, replay="", record=False):
    """Read one complete native response, preserving selection and closure separately."""
    profile = [f"budget={budget}"]
    if selection:
        profile.append(f"{selection}=answer")
    if replay:
        profile.append("replay=steps")
    if record:
        profile.append("record=steps")
    proc = subprocess.run([binary, "--lang", "tcalc", "--profile", ",".join(profile), "/dev/stdin"],
                          input=f"{program}\n{request}\n{replay}\n", capture_output=True, text=True, timeout=limit)
    lines = proc.stdout.splitlines()
    if proc.returncode or proc.stderr or len(lines) < 2:
        raise ValueError(f"runner {proc.returncode} {proc.stderr[:100]} {lines[-2:]!s}"[:350])
    header, summary = one(lines[0]), one(lines[-1])
    modes = [row for row in header[1:] if row[0] in ("first", "shortest", "outcomes")]
    if (header[0] != "interpretation" or ["budget", str(budget)] not in header
            or ["observe", "outcomes"] not in header or modes != ([[selection, "answer"]] if selection else [])
            or summary[0] != "explored" or len(summary) != 5):
        raise ValueError("unexpected interpretation or inconclusive exploration " + lines[-1][:160])
    details = dict(summary[1:])
    if (details.keys() != {"states", "work", "cycle", "finished"} or details["cycle"] not in ("true", "false")
            or details["finished"] not in ("true", "false") or int(details["states"]) < 1
            or not 0 <= int(details["work"]) <= budget):
        raise ValueError(f"malformed exploration summary {summary}")
    return lines[1:-1], details


def checked_failure(binary, program, request, choices, budget, limit):
    """Only an explicit mismatch can reject a concrete witness."""
    lines, status = native(binary, program, request, budget, limit, "first", replay=choices)
    if (lines != ["(invalid steps)"] or status["finished"] != "false" or status["cycle"] != "false"
            or int(status["work"]) >= budget):
        raise ValueError(f"inconclusive witness check {status} {lines[-2:]!s}"[:360])


def no_answer(binary, program, request, budget, limit):
    """Finite cyclic graphs can be exhausted. A cut or partial graph cannot prove absence."""
    lines, status = native(binary, program, request, budget, limit, "first")
    if lines:
        raise ValueError(f"negative control produced output {status} {lines[-1:]!s}"[:360])
    require_complete(status, budget)


def recorded(binary, program, request, budget, limit, selection="shortest"):
    """Breadth-first selection may pass through a cycle. Replay still checks the exact path."""
    lines, status = native(binary, program, request, budget, limit, selection, record=True)
    if not lines:
        require_complete(status, budget)
        raise NoWitness(f"no recorded answer in {status['states']} states")
    if len(lines) != 2 or status["finished"] != "false":
        raise ValueError(f"no recorded answer {status} {lines[-1:]!s}"[:320])
    row = one(lines[0])
    if len(row) != 2 or row[0] != "selected" or len(row[1]) != 2 or row[1][0] != "answer":
        raise ValueError(f"expected a singleton answer, got {row!s}"[:180])
    return Result(render(row[1][1]), steps=lines[1], used=step_labels(lines[1]))


def proof_family(probe, page, request, extent, rank, chosen, validate):
    """Count complete proof terms and separately observe the rank boundary."""
    probe.save("family", page, request)
    lines, status = native(probe.binary, page, request, probe.budget, probe.limit)
    require_complete(status, probe.budget)
    answers, pending = [], False
    for line in lines:
        row = one(line)
        if len(row) != 2 or row[0] != "outcome" or not isinstance(row[1], list):
            raise Gap(f"unexpected proof outcome {line[:100]}")
        value = row[1]
        if value == ["pending"]:
            pending = True
        elif len(value) == 2 and value[0] == "answer":
            answers.append(value[1])
        elif value[0] not in ("under", "goal", "return-values", "inhabitant", "exchange", "focus", "contract",
                              "well", "kind", "inspect", "lookup"):
            raise Gap(f"unclassified proof outcome {line[:150]}")
    if chosen not in answers:
        raise ValueError("the selected witness is absent from the bounded family")
    actual = "pending" if pending else "complete"
    evidence = dict(rank=int(rank), earlier_count=1, earlier_extent=extent, candidate_count=len(answers),
                    candidate_extent=actual, states=int(status["states"]), work=int(status["work"]),
                    proofs=list(map(render, answers)), verified=[])
    journal = probe.base.with_name(probe.base.name + ".family.json")
    try:
        for index, term in enumerate(answers):
            validate(term, f"family-{index}")
            evidence["verified"].append(index)
    finally:
        journal.write_text(json.dumps(evidence, indent=2) + "\n")
    if len(answers) != evidence["earlier_count"] or actual != extent:
        raise Gap(f"rank {rank} expected one {extent} proof, found {len(answers)} checked proofs ({actual})")


@dataclass
class Probe:
    binary: Path
    base: Path
    budget: int
    limit: float
    inventory: Inventory
    label: str
    selection: str = "shortest"

    def save(self, role, program, request, choices=""):
        self.base.with_name(self.base.name + "." + role + ".tcalc").write_text(
            program + "\n" + request + "\n" + choices + "\n")

    def require(self, role, program, request, want="yes", replay=""):
        self.save(role, program, request, replay)
        if want is False:
            return no_answer(self.binary, program, request, self.budget, self.limit)
        result = (run(self.binary, program, request, self.budget, replay=replay, limit=self.limit) if replay else
                  recorded(self.binary, program, request, self.budget, self.limit, self.selection))
        if result.answer and not result.fault and (want is None or result.answer == want):
            return result
        raise ValueError(f"{self.label} {role} expected {want!r}, got {result.status} {result.fault or result.answer}")

    def witness(self, role, program, request, want="yes"):
        selected = self.require(role, program, request, want)
        self.require(role + "-replay", program, request, selected.answer, selected.steps)
        return selected

    def invalid(self, role, program, request, choices):
        self.save(role, program, request, choices)
        checked_failure(self.binary, program, request, choices, self.budget, self.limit)

    def wrong_citation(self, program, request, result, citations, *, hypothesis=False, judgment=False):
        choices = one(result.steps)
        names = [json.loads(entry[1]) for entry in choices[1:]]
        used = [self.inventory.origins.get(n) for n in names]
        if self.label not in used:
            raise Gap(f"{self.label} not in recorded source choices {used[:15]}")
        if judgment:
            if not set(citations).issubset(used):
                raise Gap(f"missing premise of {self.label} in {used[:15]}")
        else:
            actions = iter(used)
            if not all(name in actions for name in citations):
                raise Gap(f"missing ordered citations {citations} in {used[:15]}")
        selected = used.index(self.label) + 1
        forged = deepcopy(choices)
        forged[selected][1] = '"NoSuchSourceCitation!"'
        if forged == choices:
            raise ValueError("the citation mutation was ineffective")
        self.invalid("wrong-citation", program, request, render(forged))
        if hypothesis:
            pos = names.index("observation.hypothesis.1") + 1
            choices[pos][1] = '"observation.hypothesis.2"'
            self.invalid("wrong-hypothesis", program, request, render(choices))


def assumption(text):
    """One local step premise, under its given telescope of lexical binders."""
    item = one(text)
    bound = {}
    if item[0] == "scope":
        _, sorts, item = item
        for _ in sorts[1:]:
            binder, item = item
            if not binder.endswith("."):
                raise ValueError("malformed premise scope")
            # A context is the same nested pair passed by the focus compiler.
            parent = "(@apply e (p. (v. p)) (select. (otherwise. otherwise)))"
            bound = {var: re.sub(r"\be\b", parent, value) for var, value in bound.items()}
            bound[binder[:-1]] = "(@apply e (p. (v. v)) (bound))"
    step, sort, left, right = item
    if step != "step":
        raise Gap(f"unmapped local premise {step}")

    def close(term):
        if isinstance(term, list):
            return "(" + " ".join(map(close, term)) + ")"
        return bound.get(term, term)

    return (f'(transform "observation.hypothesis.1" (take (focus {close(sort)} (e. {close(left)}) $next)) '
            f'(make (* (@apply $next (e. {close(right)})))))\n')


def check_row(name, signature, sorts, values):
    """Instantiate a declared field using only the preceding tuple entries."""
    _, names, types = signature
    names = names or [None] * len(types)
    bindings = {}

    def instantiate(term):
        if isinstance(term, list):
            return list(map(instantiate, term))
        return bindings.get(term, term)

    for field, sort, value, template in zip(names, sorts, values, types, strict=True):
        if instantiate(trees(template)[0]) != sort:
            raise Gap(f"tuple sort {render(sort)} does not match {name} field {template}")
        if field:
            bindings["$" + field] = value


def provider(program, inventory, label, claim):
    """Use the declared port, including the context port of a local judgment."""
    call = inventory.call(claim)
    key = claim[0]
    scoped = re.search(r'\(transform "(Local_+)Start_' + re.escape(key) + r'" ', program)
    if scoped:
        # A fact from the caller holds under every extension of the context.
        call[:1] = [scoped[1] + "call_" + key, "(@apply $context e)"]
    if "(take (goal $p $k)) (make (under" in program:
        request = f"(under (e. {render(call)}) $next)"
    else:
        request = f"(goal {render(call)} $next)"
    return f'(transform {json.dumps("observation.given." + label)} (take {request}) (make (* $next)))'


def data(program, inventory, text):
    """Preserve every tuple. An undeclared port reads typed rows from the space."""
    rows, providers = [], []
    for field in trees(text):
        if field[0] == "constructor":
            # The typed session has admitted this constant and its result sort.
            continue
        if field[0] == "given":
            providers.append(provider(program, inventory, field[1], field[2]))
            continue
        if field[0] != "relation-table":
            raise Gap(f"no typed provider for {field[0]}")
        _, name, sorts, *entries = field
        key = json.loads(name)
        if not sorts or sorts[0] != "sorts":
            raise ValueError(f"ill-formed sorts of {key}")
        signature = inventory.ports.get(key)
        if signature and len(signature[2]) != len(sorts) - 1:
            raise Gap(f"tuple arity does not match {key} {signature}")
        for entry in entries:
            if entry[0] != "tuple" or len(entry) != len(sorts):
                raise ValueError(f"ill-formed tuple for {key}")
            if signature:
                check_row(key, signature, sorts[1:], entry[1:])
                providers.append(provider(program, inventory, str(len(providers)), [key, *entry[1:]]))
            else:
                rows.append(f'(row {name} {render(sorts)} (e. {render(entry)}))')
    return "\n".join([program, *providers, *rows, ""]), " ".join(rows)


def edge_question(goal):
    head, sort, left, relation, right = goal
    if head not in ("edge", "prove") or relation not in ("=", "~>"):
        raise ValueError(f"ill-formed edge {render(goal)}")
    s = render(sort)
    call = f"focus {s}" if relation == "~>" else f"exchange (e. {s})"
    return f'({call} (e. {render(left)}) (r. (@ (observation.result (@apply r unit) {render(right)}))))'


def edge(probe, selected, source, goal, images):
    program, rows = data(source, probe.inventory, selected.facts)
    # The observer takes all original persistent rows only when the requested
    # endpoint is reached. The engine requires a singleton terminal answer.
    program += f'(transform "observation.endpoint" (take (observation.result $v $v) {rows}) (make (answer yes)))\n'
    full = program + (assumption(selected.premise) if selected.premise else "")
    fixed = (goal[3] == "~>" and not (selected.facts or selected.premise or selected.witness)
             and (selected.negative or selected.negative_only or "(take (inhabitant " in source))

    def observe(target):
        if fixed:
            return images("ground", (source, render(target)))
        return full, edge_question(target)

    if selected.negative:
        negative, question = observe(one(selected.negative))
        probe.require("negative", negative, question, False)
    full, request = observe(goal)
    if selected.negative_only:
        probe.require("negative-only", full, request, False)
        return "negative"
    result = probe.witness("edge", full, request)
    probe.wrong_citation(full, request, result, selected.citations, hypothesis=bool(selected.premise))
    if selected.premise:
        probe.require("closed", program, request, False)
    if selected.changed:
        changed, other = observe(one(selected.changed))
        if other == request:
            raise ValueError("the changed endpoint was not changed")
        probe.invalid("changed", changed, other, result.steps)
    if selected.witness:
        supplied_edge(probe, selected, goal, full, request, result, images)
    return "conversion" if goal[3] == "=" else "replay"


def supplied_tree(probe, selected, goal, images):
    """Match the fixture's entire premise tree to a typed edge and replay it."""
    _, sort, left, _, right = goal
    claim = f"(at {render(sort)} (derivations {json.dumps(pattern(left))}))"
    blank, discover = images("presentation", claim)
    page, rows = data(blank, probe.inventory, selected.facts)
    page += f'\n(transform "observation.collect" (take (answer $a) {rows}) (make (answer $a)))\n'
    found = probe.witness("supplied-tree", page, discover, None)
    root = one(found.answer)
    if root[:-1] != ["edge", "ordinary", sort, left, sort, right]:
        raise Gap("supplied proof and typed endpoints differ")
    proof = root[6]
    if (len(proof) != 4 or not re.search(r"_edge_through_\d+$", json.loads(proof[0]))
            or proof[1][1:] != [left] or proof[3][1:] != [right]
            or any(not re.search(r"_edge_stay_\d+$", json.loads(proof[i][0])) for i in [1, 3])):
        raise Gap("supplied direct edge has unexpected conversions")
    observed = []

    def descend(witness, node, source, target, level):
        tag, (_, label, at, result, *premises) = witness
        if (tag != "witness" or witness[1][0] != "rewrite" or at != ["at"] or result != target
                or not json.loads(node[0]).endswith("_step_" + json.loads(label))):
            raise ValueError(f"wrong supplied citation at depth {level}")
        if len(premises) != 1 or premises[0][0] != "premises":
            raise ValueError("the supplied proof omits premises")
        children = iter(node[1:])
        for entry in premises[0][1:]:
            if entry[0] == "step":
                _, domain, before, after, body = entry
                if domain != sort:
                    raise Gap("nested proof needs another sort of conversion")
                child = next(children, None)
                if child is None:
                    raise ValueError("missing child in the computed proof")
                descend(body, child, before, after, level + 1)
            elif entry[0] == "fact":
                _, head, sorts, values = entry
                observed.append(["relation-table", head, sorts, values])
            else:
                raise Gap(f"unknown supplied premise {entry[0]}")
        if next(children, None) is not None:
            raise Gap("the recorded proof has an unmatched child")
        # A supplied child is checked at its own endpoints too. The
        # conversion paths on either side are the identities at this sort.
        through = [proof[0], [proof[1][0], source], node, [proof[3][0], target]]
        reading = ["edge", "ordinary", sort, source, sort, target, through]
        probe.witness(f"supplied-read-{level}", page, f"(read-step {render(reading)})", "checked")

    descend(one(selected.witness), proof[2], left, right, 0)
    if observed != trees(selected.facts) or found.used[probe.inventory.prefix + "supply"] != len(observed):
        raise ValueError("supplied table and recorded premise reads disagree")
    probe.require("absent-row", blank, f"(read-step {render(root)})", False)
    forged = deepcopy(root)
    forged[6][2][0] = '"proof:MissingRule!"'
    probe.require("supplied-wrong", page, f"(read-step {render(forged)})", False)


def supplied_edge(probe, selected, goal, program, request, result, images):
    """The supplied one-edge fixture fixes direction, location and target."""
    tag, citation = one(selected.witness)
    direction, name, location, target, *conditions = citation
    expected = "forward" if goal[3] == "=" else "rewrite"
    if (tag != "witness" or direction != expected or location != ["at"]
            or json.loads(name) != probe.label or target != goal[4]):
        raise ValueError("supplied evidence does not state the requested root edge")
    if conditions:
        return supplied_tree(probe, selected, goal, images)
    [first, *more] = one(result.steps)[1:]
    site = json.loads(first[1])
    if expected == "forward" and re.fullmatch(re.escape(probe.inventory.prefix) + r"sort\.law\.\d+", site):
        # A declaration sort can be spelled as a name at the boundary
        # and a nullary constructor inside the typed exchange. Skip only
        # the exact alias preserving the subject and continuation.
        tag = render(goal[1])
        alias = one(f'(transform {first[1]} (take (exchange $s $v $k)) (check (= $s (e. {tag}))) '
                    f'(make (exchange (e. ({tag})) $v $k)))')
        if alias not in trees(program) or not more:
            raise Gap("unverified sort transport before the supplied citation")
        site = json.loads(more[0][1])
    if probe.inventory.origins.get(site) != probe.label:
        raise Gap("the recorded witness does not use the supplied root citation")
    probe.require("supplied", program, request, replay=result.steps)


def formation(probe, selected, source, goal):
    labels(source, probe.inventory.formation)
    if selected.facts or selected.premise:
        raise Gap("formation with external facts or assumptions")
    request = render(["formation", *goal[1:]])
    negative = one(selected.negative)[1:] if selected.negative else ['"NoSuchSort!"', goal[2]]
    probe.witness("formation", source, request, "formed")
    probe.require("wrong-sort", source, render(["formation", *negative]), False)
    return "formation"


def altered_proof(proof):
    """Use a real earlier child at the wrong position when there is one."""
    forged = deepcopy(proof)
    for i, term in enumerate(proof[2:], 2):
        if isinstance(term, list) and term != proof[1] and isinstance(proof[1], list):
            forged[i] = proof[1]
            return forged
    forged[0] = '"proof:MissingInference!"'
    return forged


def judgment(probe, selected, source, claim, observations, images, forms):
    if selected.facts or selected.premise or selected.witness:
        raise Gap("judgment needs additional proof inputs")
    modes = {item[0]: item[1:] for item in observations}
    if set(modes) - {"proofs", "shared", "suggest"} or len(modes) != len(observations):
        raise Gap(f"unknown judgment observation {observations}")
    if bool(selected.extent) != ("proofs" in modes):
        raise ValueError("each ranked question needs its expected extent")
    head, args, arity = probe.inventory.arguments(claim)
    call = render(probe.inventory.call(claim))
    request = f"(goal {call} (@ (answer yes)))"
    if not selected.extent:
        probe.selection = "first"
        principal = probe
        if "suggest" in modes:
            principal, source = guided(probe, source, forms.read_text(), modes["suggest"])
        source = images("witness", source)
        answer = principal.witness("judgment", source, request)
        principal.wrong_citation(source, request, answer, selected.citations, judgment=True)
    if "shared" not in modes and "suggest" not in modes:
        if selected.changed:
            other = render(probe.inventory.call(one(selected.changed)))
            if other == call:
                raise ValueError("the judgment was not changed")
            probe.invalid("changed", source, f"(goal {other} (@ (answer yes)))", answer.steps)
        return "derivation"
    [rank] = modes.get("proofs", [None])
    recording, checking = images("proofs", int(rank) if rank is not None else None)
    projected = probe.inventory.call(claim)
    cut = 1 + len(probe.inventory.modes.get(head, range(arity)))
    inputs = render([*projected[:cut], "$p", *projected[cut:]])
    discovery = f"(goal {inputs} (@ (answer $p)))"
    if "suggest" in modes:
        probe, recording = guided(probe, recording, forms.read_text(), modes["suggest"],
                                  bounded=bool(selected.extent))
    if not selected.extent:
        recording = images("witness", recording)
    result = probe.witness("proof", recording, discovery, None)
    probe.wrong_citation(recording, discovery, result, selected.citations, judgment=True)
    proof = one(result.answer)
    if not isinstance(proof[0], str) or not json.loads(proof[0]).endswith(":" + probe.label):
        raise Gap(f"selected proof has wrong final citation {proof[0]}")

    def read(target, proof):
        name, arguments, _ = probe.inventory.arguments(target)
        return f"(goal {render([probe.inventory.heads[name], proof, *arguments])} (@ (answer yes)))"

    def validate(term, key):
        question = read(claim, term)
        receiver = checking if selected.extent else images("witness", checking)
        probe.witness(f"{key}-read", receiver, question)
        wrong = read(claim, altered_proof(term))
        if question == wrong:
            raise ValueError("the proof citation was not changed")
        probe.require(f"{key}-wrong", checking, wrong, False)
        if selected.changed:
            other = read(one(selected.changed), term)
            if other == question:
                raise ValueError("the proof claim was not changed")
            probe.require(f"{key}-changed", checking, other, False)

    if selected.extent:
        proof_family(probe, recording, discovery, selected.extent, rank, proof, validate)
    else:
        validate(proof, "proof")
    return "derivation"


def pattern(term):
    """Print a closed constructor expression in the GSLT Pattern grammar."""
    if isinstance(term, str):
        if term.startswith(("$", "@")):
            raise Gap(f"open parameter in a closed computation claim {term}")
        return term
    if len(term) == 2 and isinstance(term[0], str) and term[0].endswith("."):
        return "^" + term[0] + pattern(term[1])
    if isinstance(term[0], str) and term[0].startswith('"'):
        return term[0] + "(" + ",".join(map(pattern, term[1:])) + ")"
    raise Gap(f"no source notation for {render(term)}")


def computation(probe, selected, source, claim, images):
    """Check the independently compiled source claim and the explicit proof of its edge."""
    _, sort, left, relation, right = claim
    if relation != "~>" or selected.facts or selected.premise:
        raise Gap("computed proof has external requirements")
    first, last = sort[1:] if isinstance(sort, list) and sort[:1] == ["sorts"] else (sort, sort)
    a, b = map(json.dumps, (pattern(left), pattern(right)))
    page, query = images("claim", f'(at {render(sort)} (prove {a} "~>" {b}))')
    got = probe.witness("claim", page, query, render(right))
    probe.wrong_citation(page, query, got, selected.citations)
    proved, discover = images("claim", f"(at {render(first)} (derivations {a}))")
    proof = one(probe.witness("computed", proved, discover, None).answer)
    if len(proof) != 7 or proof[:-1] != ["edge", "ordinary", first, left, last, right]:
        raise Gap(f"missing selected computed edge {proof[:6]}")
    # A converted step has an input path, the contraction and an output path.
    # Mutate the contraction itself while retaining both conversion proofs.
    node = proof[6]
    through = re.search(r"_edge_through_\d+$", json.loads(node[0]))
    if through:
        if len(node) != 4:
            raise Gap("missing conversion tree at a step boundary")
        node = node[2]
    if not json.loads(node[0]).endswith("_step_" + probe.label):
        raise Gap(f"expected source contraction {probe.label}, got {node[0]}")
    probe.witness("computed-read", proved, f"(read-step {render(proof)})", "checked")
    wrong = deepcopy(proof)
    (wrong[6][2] if through else wrong[6])[0] = '"proof:MissingRule!"'
    probe.require("computed-wrong", proved, f"(read-step {render(wrong)})", False)
    if selected.changed:
        _, sort2, left2, relation2, right2 = one(selected.changed)
        if sort != sort2 or relation != relation2:
            raise Gap("changed computation has a different signature")
        wrong = deepcopy(proof)
        wrong[3], wrong[5] = left2, right2
        if proof == wrong:
            raise ValueError("the computed proof target was not changed")
        probe.require("computed-changed", proved, f"(read-step {render(wrong)})", False)
    return "derivation"


def list_term(items):
    result = "LNil"
    for item in reversed(list(items)):
        result = ["LCons", item, result]
    return result


def pattern_value(term, scope):
    """The constructor vocabulary of a checked GSLT declaration."""
    if isinstance(term, str):
        if term not in scope:
            raise ValueError(f"name {term} has no binder in the question")
        return ["bvar", str(scope.index(term))]
    if not term or not isinstance(term[0], str):
        raise Gap(f"unsupported sequent term {render(term)}")
    if len(term) == 2 and term[0].endswith("."):
        name = term[0][:-1]
        return ["lambda", ["some", json.dumps(name)], pattern_value(term[1], [name, *scope])]
    if not term[0].startswith('"'):
        raise Gap(f"not a constructor in a scoped question {term[0]}")
    return ["apply", term[0], list_term(pattern_value(value, scope) for value in term[1:])]


def sequent_statement(context, claim, scope=()):
    def judgment(row):
        return ["judgment", json.dumps(row[0]), list_term(pattern_value(value, scope) for value in row[1:])]

    if not context:
        return judgment(claim)
    item, *tail = context
    if item[0] == "binding":
        _, name, sort = item
        if name in scope or not re.fullmatch(r"@\d+", name):
            raise ValueError("invalid or duplicate sequent binding")
        domain = sort if isinstance(sort, str) else pattern_value(sort, scope)
        # Restore the module reader's representation of a constant sort.
        if isinstance(domain, list) and domain[0] == "apply" and domain[2] == "LNil":
            domain = domain[1]
        inner = sequent_statement(tail, claim, (name, *scope))
        return ["opening", json.dumps("v" + name[1:]), ["tbase", domain], list_term([inner])]
    if item[0] != "given" or len(item) != 2:
        raise ValueError(f"unrecognised assumption {item}")
    inner = sequent_statement(tail, claim, scope)
    return ["assuming", judgment(item[1]), list_term([inner])]


def sequent(probe, selected, goal, images, forms):
    _, context, claim, *options = goal
    modes = {item[0]: item[1:] for item in options}
    if (context[0] != "context" or "shared" not in modes or len(options) != len(modes)
            or set(modes) - {"shared", "proofs", "suggest"}):
        raise Gap("invalid sequent options")
    if bool(selected.extent) != ("proofs" in modes):
        raise ValueError("each ranked sequent needs its expected extent")
    [rank] = modes.get("proofs", ["none"])
    statement = render(sequent_statement(context[1:], claim))

    def discover(height, role):
        head, rule, page = images("sequent", (probe.base, statement, role, height))
        question = f"(goal ({head} $p) (@ (answer $p)))"
        attempt = probe
        if height == "none":
            page = images("ordered", page)
            attempt.selection = "first"
        if "suggest" in modes:
            attempt, page = guided(attempt, page, forms.read_text(), modes["suggest"], context[1:],
                                   bounded=height != "none")
        witness = attempt.witness("sequent", page, question, None)
        return head, rule, attempt, page, question, witness

    # Combining hypotheses can enter a cycle of introduction and
    # elimination. Try short proofs first. Exhausting this finite
    # family never proves absence in the unbounded question.
    result = None
    if rank == "none" and sum(item[0] == "given" for item in context[1:]) > 1:
        try:
            result = discover("4", "short")
        except NoWitness:
            pass
    head, rule, probe, recording, query, answer = result or discover(rank, "discover")
    _, _, checking = images("sequent", (probe.base, statement, "read", "none"))
    probe.wrong_citation(recording, query, answer, selected.citations, judgment=True)
    proof = one(answer.answer)
    if len(proof) != 2 or json.loads(proof[0]) != "proof:" + rule:
        raise ValueError(f"wrong scope in sequent proof {proof[0]}")
    leaf = proof[1]
    for _ in context[1:]:
        if not isinstance(leaf, list) or len(leaf) != 2 or not leaf[0].endswith("."):
            raise ValueError("proof did not abstract over the full context")
        leaf = leaf[1]
    if not isinstance(leaf, list) or json.loads(leaf[0]) != "proof:" + probe.label:
        raise ValueError(f"wrong root proof {leaf!s}"[:160])

    def receiving(term):
        return f"(goal ({head} {render(term)}) (@ (answer yes)))"

    different = None
    if selected.changed:
        other = render(sequent_statement(context[1:], one(selected.changed)))
        if statement == other:
            raise ValueError("unchanged statement in the sequent control")
        h, r, different = images("sequent", (probe.base, other, "altered", "none"))
        if (head, rule) != (h, r):
            raise ValueError("changing the statement changed the proof vocabulary")

    def validate(term, key):
        probe.witness(f"{key}-read", checking, receiving(term))
        forged = deepcopy(term)
        bad = forged[1]
        for _ in context[1:]:
            bad = bad[1]
        bad[:] = altered_proof(bad)
        if forged == term:
            raise ValueError("unchanged proof in the citation control")
        probe.require(f"{key}-wrong", checking, receiving(forged), False)
        if different is not None:
            probe.require(f"{key}-changed", different, receiving(term), False)

    if selected.extent:
        proof_family(probe, recording, query, selected.extent, rank, proof, validate)
    else:
        validate(proof, "sequent")
    return "sequent"


def manual_sequent(probe, selected, goal, images):
    """Feed the supplied proof and explicit context to the typed lemma reader."""
    program, table, dialect = images("typed")
    _, context, proof = goal
    head, absent, original = one(selected.negative)
    if head != "read-sequent" or proof != original or context == absent:
        raise ValueError("missing-hypothesis fixture changed the supplied proof")
    if any(node[1][-1] != context for node in proof[1:]):
        raise Gap("the supplied proof has a different local context")
    clauses = [f[1] for f in trees(table.read_text()) if f[0] == "clause"]
    if clauses[int(proof[-1][2])] != probe.label:
        raise ValueError("the typed signature changed the selected clause")
    # The receipt encodes each node's context. Transport it along the deletion
    # without changing the branch, source position or any hypothesis citation.
    missing = deepcopy(proof)
    for node in missing[1:]:
        node[1][-1] = absent
    wrong = deepcopy(proof)
    wrong[-1][2] = "999999"
    jobs = [("intact", proof), ("absent", missing), ("wrong", wrong)]
    script = ['!(import! &self tcalc)', '!(import! &self fs)']
    for name, argument in jobs:
        script.append(f'''!(let* (($program (fs:read-text {json.dumps(str(program))}))
        ($table (fs:read-text {json.dumps(str(table))}))
        ($session (tcalc:open (typed $program $table) "budget={probe.budget}")))
   (println! (tcalc:lemma $session {name} {render(argument)})))''')
    driver = probe.base.with_name(probe.base.name + ".sequent.metta")
    driver.write_text("\n".join(script))
    proc = subprocess.run([probe.binary, "--lang", dialect, "--profile", "extended", "--no-results", driver],
                          capture_output=True, text=True, timeout=probe.limit)
    expected = ["(lemma intact checked)", "(lemma absent invalid)", "(lemma wrong invalid)"]
    if proc.returncode or proc.stderr or proc.stdout.splitlines() != expected:
        raise ValueError(f"typed sequent verdicts changed {proc.stderr[:100]} {proc.stdout[:240]}")
    return "sequent"


def check(probe, selected, program, forms, images):
    goal = one(selected.question)
    if any(field[0] in ("constructor", "given") for field in trees(selected.facts)):
        images("inputs", selected.facts)
        # A supplied judgment may immediately discharge a directed step.
        # For symmetric equations use breadth-first choice to preserve access
        # to a direct law alongside nonterminating expansion.
        if goal[0] in ("prove", "edge") and goal[3] == "~>":
            probe.selection = "first"
    if goal[0] in ("canonical", "formation"):
        return formation(probe, selected, forms.read_text(), goal)
    if goal[0] in ("edge", "prove"):
        if selected.equational:
            if images("equational") != program:
                raise ValueError("the default compiler changed the equational reading")
            result = edge(probe, selected, images("presentation"), goal, images)
            for index, other in enumerate(selected.equational):
                name = probe.base.with_name(probe.base.name + f".equational-{index}")
                alternate = replace(probe, base=name, label=other.label)
                edge(alternate, other, program, one(other.question), images)
            return result
        return edge(probe, selected, program, goal, images)
    if goal[0] == "read-sequent":
        return manual_sequent(probe, selected, goal, images)
    if goal[0] == "derive-sequent":
        return sequent(probe, selected, goal, images, forms)
    if goal[0] != "derive":
        raise Gap(f"unmapped observation {goal[0]}")
    if isinstance(goal[1], list):
        _, claim, *observations = goal
    else:
        claim, observations = goal[1:], []
    if claim[0] == "prove":
        if observations:
            raise Gap(f"computed proof observations {observations}")
        edge(probe, selected, program, claim, images)
        return computation(probe, selected, program, claim, images)
    return judgment(probe, selected, program, claim, observations, images, forms)
