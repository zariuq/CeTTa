#!/usr/bin/env python3
"""Check ordered proof transport against independent native firings and fresh recipients."""

import argparse
from dataclasses import dataclass, replace
import json
from pathlib import Path
import re
import subprocess

from check_contextual_gslt import refuses_calls
from guest_derivations import compile_theory, display, forms


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = HERE / "modules/ordered"
LIBRARY = ROOT / "lib/tcalc_gslt_schedules.metta"
BUDGET = "budget=50000"
EQUATIONAL = BUDGET + ",internal=equational"

STAGES = {
    "CheckedBatch": ("Source", "Target"),
    "SplitRequests": ("Jobs",),
    "SplitInterface": ("Declared",),
    "SplitCopies": ("Copied",),
    "SplitAgain": ("Continue",),
    "QueryPorts": ("Caller", "Receiver", "AuditSource", "AuditTarget"),
    "QueryIndices": ("Old", "New"),
    "Conversion": ("Client", "Server"),
    "ConversionInterface": ("Earlier", "Later"),
}


def check_sources(directory, extra=()):
    # These fixtures are the literal module texts elaborated by Lean.
    for module, stem in (("CheckedBatch", "Batch"), ("SplitRequests", "Split"),
                         ("SplitCopies", "Copy"), ("SplitAgain", "CopyDivergence"), *extra):
        text = (directory / f"Ordered{stem}Source.lean").read_text()
        match = re.search(r'^def text := "((?:[^"\\]|\\.)*)"', text, re.M)
        assert match, module
        literal = json.loads('"' + match[1].replace("\n", "\\n") + '"')
        assert literal == (MODULES / f"{module}.module").read_text(), module


def ctor(label, *args):
    return f'("{label}"' + "".join(" " + value for value in args) + ")"


A, B, D = map(ctor, ("A", "B", "D"))
SEALED = ctor("Seal", A)
DEEP = ctor("Seal", SEALED)
WRAPPED = ctor("Wrap", ctor("C"))
FREE = '((Free "T") "external")'


def table(label, *values):
    rows = "".join(f" (tuple {value})" for value in values)
    return f'(relation-table "{label}" (sorts "T"){rows})'


MARKED = table("marked", A, B)
APPROVED = table("approved", A, SEALED)
MISSING = table("approved", A)
DOUBLED = table("approved", A, A, SEALED, SEALED)
WIDENED = table("approved", A, SEALED, DEEP)


def declaration(stage, stages=STAGES):
    [module] = [name for name, entries in stages.items() if stage in entries]
    return f'({json.dumps(str(MODULES / (module + ".module")))} "{stage}")'


def action(operations, queries=(), rewrites=()):
    def entries(items):
        return "".join(f" ({json.dumps(a)} {json.dumps(b)})" for a, b in items)
    rules = f" (rewrites{entries(rewrites)})" if rewrites else ""
    return f"(interpret (sorts) (operators{entries(operations.items())}) (judgments{entries(queries)}){rules})"


def phase(image, slots=(), *, rule="Together", local=False):
    layout = f' ("{rule}" ' + " ".join(map(str, slots)) + ")" if slots else ""
    kind = "firing" if local else "phase"
    return f"({kind} {image} (layout{layout}))"


def plan(boundary, *phases):
    return f"(schedule {boundary} {' '.join(phases)})"


def image(batch, leg, *, wider=False, front="Front", wrong=False):
    first, last = leg == "front", leg == "back"
    mid = '"Middle"(x)' if batch else '"Mid"(x)'
    operators = {
        "B": '"Seal"("Seal"("A"()))' if wider else '"Seal"("A"())',
        "Step": mid if last else '"Pair"(x,x)',
        "Return": mid if first else '"Result"(x)',
    }
    if wider:
        operators["A"] = '"Seal"("A"())'
    if batch:
        operators.update(Sweep='"Pending"(xs)' if last else '"Inspect"("A"(),xs)',
                         Finished='"Pending"(xs)' if first else '"Good"(xs)')
    else:
        operators.update(Run='"Pending"(v,x,y)' if last else '"Start"(v,x,y)',
                         Out='"Pending"(v,x,y)' if first else '"End"(v,x,y)')
    if wrong and last:
        operators["Step"] = '"Return"(x)'
    sites = {"front": (front, "First"), "back": ("Back", "Last"), "direct": ("Every", "PairLeaf")}
    rules = () if leg == "boundary" else zip(("Each" if batch else "Together", "Leaf"), sites[leg])
    return action(operators, [("marked", "approved")], rules)


def split_plan(early=(0, 1, 2), late=(0, 3), *, bad_boundary=False, **changes):
    boundary = image(False, "boundary", **changes)
    if bad_boundary:
        boundary = boundary.replace("(x,x)", r'(\"A\"(),x)')
    return plan(boundary, phase(image(False, "front", **changes), early),
                phase(image(False, "back", **changes), late))


def batch_plan(*legs):
    return plan(image(True, "boundary"), *(phase(image(True, leg)) for leg in legs))


@dataclass(frozen=True)
class Request:
    source: str
    target: str
    schedule: str
    proof: str
    before: str = MARKED
    after: str = APPROVED
    view: str = "rows"
    profile: str = BUDGET

    def command(self, record=None, stages=STAGES):
        verb = "transport" if record is None else "check"
        receipt = "" if record is None else " " + display(record)
        return (f"!(gslt:{verb}-schedule-in {self.view} {declaration(self.source, stages)} {declaration(self.target, stages)}"
                f" LNil {self.schedule} {self.proof}{receipt}"
                f' (relations {self.before}) (relations {self.after}) "{self.profile}")')


class Runner:
    def __init__(self, binary, work, modules=STAGES):
        self.modules = modules
        self.binary = binary
        self.work = work
        self.files = {stage: work / f"{stage}.tcalc" for stages in modules.values() for stage in stages}
        commands = [compile_theory(MODULES / f"{name}.module", stage, self.files[stage])
                    for name, stages in modules.items() for stage in stages]
        statuses = self.guest("programs", *commands)
        assert len(statuses) == len(self.files)
        for stage, status in zip(self.files, statuses, strict=True):
            assert status[:2] == ("compiled", json.dumps(stage)), status
        # The external signature modules extend the modes only.
        for source, old, target, new in (("SplitRequests", "Jobs", "SplitInterface", "Declared"),
                                         ("Conversion", "Client", "ConversionInterface", "Earlier"),
                                         ("Conversion", "Server", "ConversionInterface", "Later")):
            if old in modules.get(source, ()) and new in modules.get(target, ()):
                assert self.files[new].read_text().startswith(self.files[old].read_text())

    def guest(self, name, *commands):
        path = self.work / f"{name}.metta"
        initial = f"!(import! &self {json.dumps(str(LIBRARY))})"
        path.write_text("\n".join((initial, *commands, "")))
        result = subprocess.check_output([self.binary, path], cwd=ROOT, text=True)
        path.with_suffix(".out").write_text(result)
        loaded, *answers = forms(result)
        assert loaded == "true" and len(answers) == len(commands), (name, result[:300])
        return answers

    def submit(self, name, request, record, part):
        refuses_calls(self.binary, self.work / f"{name}.metta", f"!(import! &self {json.dumps(str(LIBRARY))})",
                      request[1:], record, part)

    def native(self, stage, provider, goal, profile=BUDGET):
        program = self.files[stage].read_text() + "\n" + provider + "\n" + goal + "\n"
        result = subprocess.check_output([self.binary, "--lang", "tcalc", "--profile", profile, "/dev/stdin"],
                                         input=program, text=True, cwd=ROOT)
        return forms(result)

    def replay(self, stage, provider, claim, profile=BUDGET, expected="checked"):
        [status] = self.native(stage, provider, f"(check-proof {claim})", profile)
        assert status[:2] == ("proof", expected), (status, stage, claim[:150])

    def derive(self, stage, provider, left, right):
        goal = f'(prove "T" {left} ~> {right})'
        witness, status = self.native(stage, provider, goal, "budget=100000")
        assert status[:2] == ("proof", "proved"), (stage, goal, status)
        claim = goal[:-1] + " " + display(witness) + ")"
        self.replay(stage, provider, claim)
        return claim

    def reading(self, stage, provider, claim, profile=BUDGET):
        # Distinguish an authored declaration number from its local
        # native specialization. All firings here have specialization 0.
        [tree] = forms(claim)
        if tree[-1][0] == "derivation":
            [_, computation] = tree[-1]
            assert computation[0] == "computed"
            claim = display(computation[-1])
        [reading, status] = self.native(stage, provider, f"(read-proof {claim})", profile)
        assert reading[0] == "proof-reading" and status[:2] == ("proof", "checked")
        [graph, status] = self.native(stage, provider, f"(read-proof {claim} (citations occurrences))", profile)
        assert status[:2] == ("proof", "checked")
        labels = re.findall(r'\(rewrite "([^"]+)"', display(reading))
        instances = re.findall(r'\(rewrite \(occurrence (\d+) "([^"]+)"\)', display(graph))
        assert set(instances) == {("0", label) for label in labels} and labels
        return reading[1]

    def send(self, name, req, *, kind="event"):
        [record] = self.guest(name, req.command(stages=self.modules))
        assert record[0] == "Scheduled", (name, display(record)[:240])
        _, origin, path = record
        if origin[0] == "supported":
            _, support, origin = origin
            assert support[0] == "firings" and len(support) > 1
        if origin[0] == "joined":
            _, joins, origin = origin
            assert joins[0] == "joins" and len(joins) > 1
        assert origin[0] == kind and path[0] == "prove" and path[3] == "~>*"
        (self.work / f"{name}.proof").write_text(display(path) + "\n")
        receipt = self.work / f"{name}.record"
        receipt.write_text(display(record) + "\n")
        self.replay(req.target, req.after, display(path), req.profile)
        return forms(receipt.read_text())[0]

    def accept(self, name, req, record):
        assert self.guest(name, req.command(record, self.modules)) == [("schedule-checked",)], name

    def refuse(self, name, req, reason, record=None):
        [answer] = self.guest(name, req.command(record, self.modules))
        assert answer[0] == "gslt:refused" and reason in answer[1], (name, display(answer)[:240])


def alter(record, before, after):
    text = display(record)
    assert before in text and before != after, before
    return forms(text.replace(before, after, 1))[0]


def segments(record):
    return record[2][-1][1:]


def sites(trace, phase_index=None):
    """Expand the ordered sites including all copies, groups and lifted steps."""
    kind = trace[0]
    if kind in ("joined", "supported"):
        return sites(trace[2], phase_index)
    if kind == "under":
        return sites(trace[2], phase_index)
    if kind == "group":
        members = trace[2][1:]
        assert [int(item[1]) for item in members] == list(range(len(members)))
        visits = [sites(child, phase_index) for _, _, child in members]
        if phase_index is not None and len(trace) == 4:
            assert trace[3][0] == "ranks"
            [positions] = [row[2] for row in trace[3][1:] if int(row[1]) == phase_index]
            assert positions[0] == "positions"
            ordered = {}
            for rank, child_sites in zip(map(int, positions[1:]), visits, strict=True):
                if rank in ordered:
                    assert ordered[rank] == child_sites
                ordered[rank] = child_sites
            visits = [ordered[i] for i in range(len(ordered))]
        return [i for child_sites in visits for i in child_sites]
    if kind in ("query-use", "membership-use", "fresh-at"):
        return []
    assert kind == "event", kind
    _, number, _, place, actions, ports = trace
    positions = range(len(ports) - 1)
    if phase_index is not None:
        [commit] = [step for step in actions[1:] if int(step[1]) == phase_index]
        _, _, number, _, place, slots = commit
        positions = map(int, slots[1:])
    contexts = place[2][1:]
    assert all(frame == ("frame-site", "0", '"Body"', '"Box"', "0",
                         ("BinderField", '"T"', '"T"')) for frame in contexts)
    assert place[1] == ("at", *("0" for _ in range(2 * len(contexts))))
    result = [int(frame[1]) for frame in contexts] + [int(number)]
    for position in positions:
        _, index, child = ports[position + 1]
        assert int(index) == position
        result.extend(sites(child, phase_index))
    return result


def providers(run, name, request, sent):
    # A native fact cites a tuple. The rows view also compares how many
    # times this tuple occurs in the two finite tables.
    native = replace(request, after=DOUBLED, view="native")
    repeated = run.send(f"{name}-membership", native)
    assert repeated[2] == sent[2] and repeated[1] != sent[1]
    run.refuse(f"{name}-extra", replace(request, after=DOUBLED), "number of matching replies")
    run.refuse(f"{name}-missing", replace(request, after=MISSING), "target does not replay")
    run.replay(request.target, MISSING, display(sent[2]), expected="invalid-witness")


def box(body, variable="r"):
    return ctor("Box", f"({variable}. {body})")


def sweep(label, data):
    vector = '((Vec "T")' + "".join(" " + value for value in data) + ")"
    return box(ctor(label, A, vector) if label == "Inspect" else ctor(label, vector))


def batch(run):
    phases = batch_plan("front", "back")
    for name, old, new in (("batch", [A, B, A], [A, SEALED, A]),
                           ("reverse", [B, A, B], [SEALED, A, SEALED]),
                           ("empty", [], [])):
        source = run.derive("Source", MARKED, sweep("Sweep", old), sweep("Finished", old))
        run.reading("Source", MARKED, source)
        request = Request("Source", "Target", phases, source)
        sent = run.send(name, request)
        assert sites(sent[1]) == [0, 3] + [2] * len(old)
        assert sites(sent[1], 0) == [0, 4] + [5] * len(old)
        assert sites(sent[1], 1) == [0, 6] + [7] * len(old)
        queries = len(old) + len(old) ** 2
        assert display(sent[1]).count("(query-use ") == queries
        assert display(sent[2]).count('(fact "approved"') == 2 * queries
        start, middle, end = [sweep(label, new) for label in ("Inspect", "Pending", "Good")]
        for segment, (left, right) in zip(segments(sent), ((start, middle), (middle, end)), strict=True):
            independent = run.derive("Target", APPROVED, left, right)
            assert run.reading("Target", APPROVED, independent) == run.reading("Target", APPROVED, display(segment))
        if name != "batch":
            continue
        run.accept("batch-check", request, sent)
        wrong = alter(sent, "at-member 0", "at-member 2")
        run.refuse("batch-wrong-index", request, "supplied origins", wrong)
        single = replace(request, schedule=batch_plan("direct"))
        short = run.send("batch-direct", single)
        assert short[2][:5] == sent[2][:5]
        assert sites(short[1], 0) == [0, 2, 3, 3, 3]
        [direct] = segments(short)
        independent = run.derive("Target", APPROVED, start, end)
        assert run.reading("Target", APPROVED, independent) == run.reading("Target", APPROVED, display(direct))
        run.refuse("batch-too-short", request, "omits a scheduled step", short)
        run.refuse("batch-too-long", single, "more steps than phases", sent)
        providers(run, "batch", single, short)

    apart = ctor("Check", FREE, B)
    fresh = run.derive("Source", MARKED, apart, ctor("Done"))
    req = Request("Source", "Target", batch_plan("direct"), fresh)
    good = run.send("apart", req)
    assert sites(good[1]) == sites(good[1], 0) == [1]
    clash = fresh.replace(apart, ctor("Check", FREE, FREE))
    run.replay("Source", MARKED, clash, expected="invalid-witness")
    run.refuse("clash", replace(req, proof=clash), "does not replay")
    print("Batch direct and phased paths, ordered nested groups, freshness and row counts checked.", flush=True)


def job(label, last, argument="r", ambient=False):
    inner = box(ctor(label, FREE, argument, last))
    return box(inner, "ambient") if ambient else inner


def split(run):
    source = run.derive("Jobs", MARKED, job("Run", B), job("Out", B))
    run.reading("Jobs", MARKED, source)
    request = Request("Declared", "Declared", split_plan(), source)
    sent = run.send("split", request)
    assert sites(sent[1]) == [0, 3, 2, 1]
    assert sites(sent[1], 0) == [0, 6, 4, 1]
    assert sites(sent[1], 1) == [0, 7, 5]
    assert '(step "T" ("Pair" ^0 ^0) ("Mid" ^0)' in display(sent[2])
    assert '(step "T" ("Mid" ^0) ("Result" ^0)' in display(sent[2])
    run.replay("Jobs", APPROVED, display(sent[2]))
    for segment, (left, right) in zip(segments(sent), (("Start", "Pending"), ("Pending", "End")), strict=True):
        independent = run.derive("Jobs", APPROVED, job(left, SEALED), job(right, SEALED))
        assert run.reading("Jobs", APPROVED, independent) == run.reading("Jobs", APPROVED, display(segment))
    run.accept("split-check", request, sent)
    run.submit("record-call", request.command("$record"), display(sent), '"First"')
    run.submit("schedule-call", replace(request, schedule="$record").command(), request.schedule, "(sorts)")
    run.submit("source-call", replace(request, proof="$record").command(), source, '("B")')
    swapped = replace(request, schedule=split_plan((0, 1, 3), (0, 2)))
    other = run.send("split-swapped", swapped)
    assert other[2] == sent[2] and other[1] != sent[1]
    run.accept("split-swapped-check", swapped, other)
    run.refuse("split-crossed", swapped, "supplied origins", sent)
    run.refuse("split-reused", replace(request, schedule=split_plan(late=(0, 2))), "no phase carries", sent)
    run.refuse("split-place", request, "supplied origins", alter(sent, "frame-site 0", "frame-site 1"))
    run.refuse("split-step", request, "submitted path does not replay",
               alter(sent, 'rewrite "First"', 'rewrite "Last"'))
    run.refuse("split-wrong", replace(request, schedule=split_plan(wrong=True)), "selected rewrite", sent)
    run.refuse("split-child", replace(request, schedule=split_plan(bad_boundary=True)),
               "starts outside its scheduled boundary", sent)
    run.refuse("split-unknown", replace(request, source="Jobs", target="Jobs"), "needs a source and target")
    for name, slots in (("reordered", (1, 0, 2)), ("outside", (0, 1, 9))):
        run.refuse(name, replace(request, schedule=split_plan(slots)), "ordered premise positions")
    [low] = run.guest("low", replace(request, profile="budget=1").command())
    assert low[:2] == ("TransportPending", "source")
    providers(run, "split", request, sent)

    copied = replace(request, target="Copied")
    for name, slots, expected in (("RepeatedGuard", (0, 1, 2, 2), [0, 8, 4, 1]),
                                  ("RepeatedBoth", (0, 0, 1, 2, 2), [0, 9, 4, 4, 1])):
        selected = replace(copied, schedule=split_plan(slots, front=name))
        expanded = run.send(name, selected)
        assert sites(expanded[1], 0) == expected
        assert sites(expanded[1], 1) == [0, 7, 5]
        assert display(segments(expanded)[0]).count('(rewrite "First"') == expected.count(4)
        assert display(segments(expanded)[0]).count('(fact "approved"') == 2
        assert segments(expanded)[1] == segments(sent)[1]
        run.accept(name + "-check", selected, expanded)
        run.refuse(name + "-wrong-rule", copied, "another declaration", expanded)
    print("Split guard routes, recursive boundaries, copies and checked declaration sites passed.", flush=True)
    return request, sent


def further(run, original, sent):
    # A second interpretation can see Mid only at the two cuts of the
    # slow child. Replacing it by a different declared term breaks both.
    wide = action({"A": '"Seal"("A"())'})
    changed = action({"A": '"Seal"("A"())', "Mid": '"Step"(x)'})
    results = []
    for i, segment in enumerate(segments(sent)):
        req = Request("Declared", "Declared", plan(wide, phase(wide)), display(segment), APPROVED, WIDENED)
        value = run.send(f"wider-{i}", req)
        [step] = segments(value)
        results.append(step)
        run.refuse(f"stale-{i}", replace(req, after=APPROVED), "target does not replay")
        reason = "misses the mapped finish" if i == 0 else "starts outside its scheduled boundary"
        run.refuse(f"detour-{i}", replace(req, schedule=plan(changed, phase(wide))), reason, value)
    composite = replace(original, schedule=split_plan(wider=True), after=WIDENED)
    received = run.send("composite", composite)
    assert tuple(results) == segments(received)
    assert DEEP in display(received[2])
    run.replay("Jobs", WIDENED, display(received[2]))
    print("Both independently widened legs agreed with the composite. Both detours failed.", flush=True)


def open_jobs(run):
    # In the nested case a second Body context supplies the ambient
    # variable, distinct from the local binder under which it is copied.
    for name, old, new, ambient in (("literal", B, SEALED, False),
                                    ("nested", "ambient", "ambient", True),
                                    ("mapped", ctor("Pair", B, "ambient"), ctor("Pair", SEALED, "ambient"), True),
                                    ("unstable", ctor("Step", B), None, False)):
        argument = ctor("Pair", "r", old)
        start, end = [job(label, B, argument, ambient) for label in ("Run", "Out")]
        source = run.derive("Jobs", MARKED, start, end)
        request = Request("Declared", "Declared", split_plan(), source)
        if new is None:
            run.refuse(name, request, "starts outside its scheduled boundary")
            continue
        received = run.send(name, request)
        assert sites(received[1]) == [0] * (1 + ambient) + [3, 2, 1]
        argument = ctor("Pair", "r", new)
        for segment, (left, right) in zip(segments(received), (("Start", "Pending"), ("Pending", "End")), strict=True):
            independent = run.derive("Jobs", APPROVED, job(left, SEALED, argument, ambient),
                                     job(right, SEALED, argument, ambient))
            assert run.reading("Jobs", APPROVED, independent) == run.reading("Jobs", APPROVED, display(segment))
        if ambient:
            run.accept(name + "-check", request, received)
            local = argument.replace(" r ", " ^0 ").replace("ambient", "^1")
            copied = ctor("Pair", local, local)
            assert copied in display(segments(received)[0])
            changed = copied.replace("^1", "^0", 1)
            forged = alter(received, copied, changed)
            run.refuse(name + "-capture", request, "submitted path does not replay", forged)
    print("Stable substitutions, local and outer bindings and a nonjoining assignment checked.", flush=True)


def divergence(run):
    # The first image creates two occurrences of the same proof.
    source = run.derive("Jobs", MARKED, job("Run", B), job("Out", B))
    image1 = image(False, "front", front="RepeatedBoth")
    make = plan(image1, phase(image1, (0, 0, 1, 2, 3)))
    first = run.send("fork", Request("Declared", "Copied", make, source))
    assert sites(first[1], 0) == [0, 9, 4, 4, 1]
    [step] = segments(first)

    # Each later phase selects a different copy. An unrelated Back
    # declaration blocks a total map, so restrict the second action
    # explicitly to the firing and its context permissions.
    early = action({}, rewrites=[("RepeatedBoth", "Front")])
    late = action({"Start": '"Pending"(v,x,y)', "Pending": '"End"(v,x,y)'},
                  rewrites=[("RepeatedBoth", "Resume")])
    ends = action({"Pending": '"End"(v,x,y)'})

    def route(local):
        return plan(ends, phase(early, (0, 2, 3), rule="RepeatedBoth"),
                    phase(late, (1, 4), rule="RepeatedBoth", local=local))

    request = Request("Copied", "Continue", route(False), display(step), APPROVED, APPROVED)
    [total] = run.guest("fork-total", request.command())
    assert total == ("TransportPending", "rewrite-premises", '"Back"')
    selected = replace(request, schedule=route(True))
    path = run.send("fork-selected", selected)
    assert sites(path[1]) == [0, 9, 4, 4, 1]
    assert sites(path[1], 0) == [0, 6, 4, 1]
    assert sites(path[1], 1) == [0, 10, 4]
    assert display(path[2]).count('(step "T" ("Pair" ^0 ^0) ("Mid" ^0)') == 2
    run.accept("fork-check", selected, path)
    crossed = alter(path, "(slots 1 4)", "(slots 0 4)")
    run.refuse("fork-crossed", selected, "supplied origins", crossed)

    # Compressing the two copies back to one source address would
    # concatenate two Pair→Mid children. Neither can follow the other.
    common = {"B": '"Seal"("A"())', "Step": '"Pair"(x,x)', "Return": '"Mid"(x)', "Out": '"End"(v,x,y)'}
    boundary = action(dict(common, Run='"Start"(v,x,y)'), [("marked", "approved")])
    last = action(dict(common, Run='"Pending"(v,x,y)'), [("marked", "approved")],
                  [("Together", "Resume"), ("Leaf", "First")])
    direct = plan(boundary, phase(image(False, "front"), (0, 1, 2)), phase(last, (0, 3)))
    merged = Request("Declared", "Continue", direct, source)
    [answer] = run.guest("fork-merged", merged.command(path))
    assert answer == ("gslt:refused", '"a phase starts outside its scheduled boundary"',
                      ("1", '"T"', ('"Mid"', "^0"), '"T"', ('"Pair"', "^0", "^0"))), answer
    print("Both copies replayed independently. Concatenating their children failed at the join.", flush=True)


def converted(label, term, request, *, literal=False):
    reply = request if literal else term
    fact = f'(fact "{label}" (sorts "T") (tuple {reply}))'
    if not literal:
        equality = f'(prove "T" {term} = {request} (witness (forward "Alias" (at) {request})))'
        fact = f"(presented-fact {fact} {equality})"
    inner = f'(step "T" {request} {term} (witness (rewrite "Use" (at) {term} (premises {fact}))))'
    return f'(prove "T" {term} ~> {request} (witness (rewrite "Parent" (at) {request} (premises {inner}))))'


def conversion(run):
    # The source records reply B to known(A), converting it by Alias.
    # The target can also answer literally, with the same outer proof.
    source = converted("known", B, A)
    target = converted("recorded", D, WRAPPED)
    alternative = converted("recorded", D, WRAPPED, literal=True)
    ops = action({"A": '"Wrap"("C"())', "B": '"D"()'}, [("known", "recorded")],
                 [("Use", "Use"), ("Parent", "Parent")])
    req = Request("Earlier", "Later", plan(ops, phase(ops)), source,
                  table("known", B), table("recorded", D), profile=EQUATIONAL)
    run.replay("Client", req.before, source, EQUATIONAL)
    run.reading("Client", req.before, source, EQUATIONAL)
    sent = run.send("converted", req)
    assert sites(sent[1]) == [1, 0] and sites(sent[1], 0) == [0, 1]
    [step] = segments(sent)
    assert display(step) == target
    run.replay("Server", req.after, display(sent[2]), EQUATIONAL)
    run.reading("Server", req.after, target, EQUATIONAL)
    run.accept("converted-check", req, sent)
    rival = table("recorded", WRAPPED)
    run.replay("Server", rival, alternative, EQUATIONAL)
    run.replay("Server", rival, target, EQUATIONAL, "invalid-witness")
    run.refuse("converted-rival", replace(req, after=rival), "target does not replay")
    run.refuse("converted-no-alias", replace(req, profile=BUDGET), "does not replay")

    # Both submitted paths are native proofs over the very same table.
    # The second path fails the source-relative check at the query.
    both = replace(req, after=table("recorded", D, WRAPPED))
    literal = alter(sent, target, alternative)
    for record in (sent, literal):
        run.replay("Server", both.after, display(record[2]), EQUATIONAL)
    run.accept("both-check", both, sent)
    run.refuse("both-other-reply", both, "lost the selected reply", literal)
    run.refuse("converted-forgery", req, "supplied origins",
               alter(sent, 'forward "Alias"', 'forward "Different"'))
    print("The explicit conversion survived. A second valid path with another reply was refused.", flush=True)


BLUE = ctor("Blue")


def typed_values(label, sorts, rows):
    signature = "(sorts " + " ".join(map(json.dumps, sorts)) + ")"
    tuples = "".join(" (tuple " + " ".join(row) + ")" for row in rows)
    return f'(relation-table "{label}" {signature}{tuples})'


def boxed(term):
    return box(ctor("Tie", "v", term), "v")


def projection(x):
    return BLUE, ctor("Pair", x, x), box(ctor("Pair", "v", x), "v"), x


def want(presented, *, nested=False):
    a, b = (boxed(A), boxed(B)) if nested else (A, B)
    reply = b if presented else a
    fact = f'(fact "want" (sorts "T" "Tag") (tuple {reply} {BLUE}))'
    if not presented:
        return fact
    place = "(at 0 0 1)" if nested else "(at)"
    convert = f'(prove "T" {b} = {a} (witness (forward "Alias" {place} {a})))'
    same = f'(prove "Tag" {BLUE} = {BLUE} (witness))'
    return f"(presented-fact {fact} {convert} {same})"


def query_plan(collect=False):
    fields = ("port1", '"Pair"(port0,port0)', '"Box"(^v."Pair"(v,port0))', "port0")
    ports = " ".join(map(json.dumps, fields))
    rules = [("Grant", "Issued")]
    if collect:
        rules.append(("Collect", "Log"))
    mapping = action({"A": '"Wrap"("C"())', "B": '"D"()'}, rewrites=rules)
    return mapping.replace("(judgments)", f'(judgments ("want" "got" (ports {ports})))')


def direct_image(run, name, request, mapping, scheduled):
    check = (f'(gslt:check-transform-map {declaration(request.source)} {declaration(request.target)}'
             f' LNil {mapping} "{request.profile}")')
    command = (f'!(gslt:transport-theory-path-in {check} {request.proof}'
               f' (relations {request.before}) (relations {request.after}) "{request.profile}")')
    [(tag, path)] = run.guest(name, command)
    assert tag == "Transported"
    run.replay(request.target, request.after, display(path), request.profile)
    left = run.reading(request.target, request.after, display(path), request.profile)
    right = run.reading(request.target, request.after, display(scheduled[2]), request.profile)
    assert left == right


def query_ports(run):
    # The source supplies T,Tag. The target asks for Tag,T,T,T, with
    # one value duplicated and another under a new lexical binder.
    mapping = query_plan()
    out = ctor("Out", BLUE)
    for name, presented, nested in (("plain", False, False), ("alias", True, False), ("under", True, True)):
        x = boxed(A) if nested else A
        reply = boxed(B) if nested else B if presented else A
        y = boxed(D) if nested else D if presented else WRAPPED
        source = (f'(prove "T" {ctor("Run", x, BLUE)} ~> {out} (witness (rewrite "Grant" (at) {out}'
                  f' (premises {want(presented, nested=nested)}))))')
        before = typed_values("want", ["T", "Tag"], [(reply, BLUE)])
        after = typed_values("got", ["Tag", "T", "T", "T"], [projection(y)])
        request = Request("Caller", "Receiver", plan(mapping, phase(mapping)), source,
                          before, after, profile=EQUATIONAL)
        run.replay("Caller", before, source, EQUATIONAL)
        sent = run.send("ports-" + name, request)
        assert '(fact "got" (sorts "Tag" "T" "T" "T")' in display(sent[2])
        run.accept("ports-check-" + name, request, sent)
        direct_image(run, "ports-direct-" + name, request, mapping, sent)
        if not presented:
            continue
        addresses = re.findall(r'forward "Rename" \((at[^)]*)\)', display(sent[2]))
        suffix = " 0 0 1" if nested else ""
        assert addresses == [prefix + suffix for prefix in ("at 0", "at 1", "at 0 0 1", "at")]
        assert '(prove "Tag" ("Blue") = ("Blue") (witness))' in display(sent[2])
        if nested:
            captured = '("Pair" ^0 ("Box" (lam ("Tie" ^0 ("D")))))'
            forged = alter(sent[2], captured, captured.replace('"Tie" ^0', '"Tie" ^1'))
            run.replay("Receiver", after, display(forged), EQUATIONAL, "invalid-witness")
        else:
            # The same two moves in the opposite order give another
            # native equality. The transported proof selects its order.
            old = (f'(forward "Rename" (at 0) {ctor("Pair", WRAPPED, D)}) '
                   f'(forward "Rename" (at 1) {ctor("Pair", WRAPPED, WRAPPED)})')
            other = (f'(forward "Rename" (at 1) {ctor("Pair", D, WRAPPED)}) '
                     f'(forward "Rename" (at 0) {ctor("Pair", WRAPPED, WRAPPED)})')
            alternative = alter(sent[2], old, other)
            run.replay("Receiver", after, display(alternative), EQUATIONAL)
            run.refuse("ports-alternative", request, "lost the selected reply", (*sent[:2], alternative))
            stale = typed_values("got", ["Tag", "T", "T", "T"], [projection(WRAPPED)])
            run.refuse("ports-stale", replace(request, after=stale), "target does not replay")

    # The first member is also the index of the second. Its type changes
    # along with the value it classifies.
    zero = ctor("Zero")
    succ = ctor("Succ", zero)
    def signature(x):
        return f'(sorts "Nat" ("TagValue" {x})) (tuple {x} ("Tag" {x}))'

    before = f'(relation-table "mark" {signature(zero)})'
    after = f'(relation-table "view" {signature(succ)})'
    source = (f'(prove "Nat" {zero} ~> {succ} (witness (rewrite "Call" (at) {succ}'
              f' (premises (fact "mark" {signature(zero)})))))')
    next_index = r'(interpret (sorts) (operators) (judgments ("mark" "view" (ports "\"Succ\"(port0)" "\"Tag\"(\"Succ\"(port0))"))))'
    request = Request("Old", "New", plan(next_index, phase(next_index)), source, before, after)
    sent = run.send("ports-indexed", request)
    assert f'(fact "view" {signature(succ)})' in display(sent[2])
    direct_image(run, "ports-indexed-direct", request, next_index, sent)
    ill = next_index.replace(r'"\"Tag\"(\"Succ\"(port0))"', '"port1"')
    run.refuse("ports-wrong-index", replace(request, schedule=plan(ill, phase(ill))), "ill-typed argument")

    # Two equal guards followed by two equal vector members can select
    # different replies. Exchange first the guards, then only the members.
    before = typed_values("want", ["T", "Tag"], [(A, BLUE), (B, BLUE)])
    after = typed_values("got", ["Tag", "T", "T", "T"], [projection(WRAPPED), projection(D)])
    audit = ctor("Audit", BLUE, f'((Vec "T") {A} {A})')
    mapping = query_plan(collect=True)
    records = []
    for i, word in enumerate(("abba", "baba", "abab")):
        w, x, y, z = [want(letter == "b") for letter in word]
        source = (f'(prove "T" {audit} ~> {out} (witness (rewrite "Collect" (at) {out}'
                  f' (premises {w} {x} (each-proof {y} {z})))))')
        req = Request("AuditSource", "AuditTarget", plan(mapping, phase(mapping)), source,
                      before, after, profile=EQUATIONAL)
        run.replay("AuditSource", before, source, EQUATIONAL)
        record = run.send("ports-" + word, req)
        run.accept("ports-check-" + word, req, record)
        if i:
            first, issued = records[0]
            assert issued[2][:5] == record[2][:5] and issued[2][-1] != record[2][-1]
            run.refuse("ports-crossed-" + word, first, "lost the selected reply", record)
        records.append((req, record))
    print("Port images preserved changed arities, binder scopes, dependent sorts and individual replies.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--lean-source", type=Path, help="directory containing Ordered{Batch,Split,Copy}Source.lean")
    parser.add_argument("--only", choices=("batch", "split", "open", "conversion", "divergence", "ports"))
    args = parser.parse_args()
    if args.lean_source:
        check_sources(args.lean_source)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    run = Runner(args.cetta.resolve(strict=True), work)
    if args.only in (None, "batch"):
        batch(run)
    if args.only in (None, "split"):
        request, record = split(run)
        further(run, request, record)
    if args.only in (None, "open"):
        open_jobs(run)
    if args.only in (None, "conversion"):
        conversion(run)
    if args.only in (None, "divergence"):
        divergence(run)
    if args.only in (None, "ports"):
        query_ports(run)


if __name__ == "__main__":
    main()
