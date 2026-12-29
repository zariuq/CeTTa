"""Supply closed inputs to a compiled higher-order language definition.

Every observation supplies a separate choice. An ordinary request
tries its input transform directly. Under a negative search a later
premise may still fail, so a retry must be able to visit every other
matching key, including for a subgoal whose input remains open.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
import json
from pathlib import Path
import subprocess
import tempfile
import threading

from transform_program import ROOT, TOKEN, trees


@dataclass(frozen=True)
class Signature:
    words: frozenset[str]
    ports: dict[str, tuple[int, int]]
    clauses: frozenset[str] = frozenset()


def signature(text):
    [row] = trees(text)
    if row[0] != "signature" or len(row) != 4:
        raise ValueError(f"expected a checked guest signature, got {text[:120]}")
    words = frozenset(json.loads(name) for name in row[1])
    ports = {json.loads(j): (int(ni), int(no)) for j, ni, no in row[2]}
    clauses = frozenset(json.loads(label) for label in row[3])
    if (not words or ports.get("runs") != (2, 3) or len(ports) != len(row[2])
            or not clauses or len(clauses) != len(row[3])):
        raise ValueError("the guest signature has missing or ambiguous declarations")
    return Signature(words, ports, clauses)


@lru_cache(maxsize=2)
def read_signature(binary, page):
    """The actual constructors, judgment modes and inference labels, including imports."""
    script = '''
!(import! &self "lib/tcalc_gslt_transform.metta")
(= (guest:words LNil) LNil)
(= (guest:words (LCons (grule $l $s $ps $_ $_1) $terms))
   (let $t (guest:words $terms) (if (== ($s $ps) ("Name" LNil)) (LCons $l $t) $t)))
(= (guest:ports LNil) LNil)
(= (guest:ports (LCons (JudgmentPorts $j $_ $in $out $_1) $rest))
   (LCons ($j (gslt:length $in) (gslt:length $out)) (guest:ports $rest)))
(= (guest:clauses LNil) LNil)
(= (guest:clauses (LCons (dinference $name $_ $_1 $_2) $rest))
   (LCons $name (guest:clauses $rest)))
(= (guest:signature $page)
   (let* (((gslt:theory-document $name $value $blocks) (gslt:read-theory-in $page "Language" LNil))
          ((Presentation $language (gvalue $items $_ $_1 $_2 $_3)) (gslt:program-presentation $name $value () $blocks))
          ($words (gslt:list-to-tuple (guest:words (gslt:language-terms $language))))
          ($modes (gslt:read-judgment-ports LNil (gslt:items-of-kind judgment $items)))
          ($ports (gslt:list-to-tuple (guest:ports $modes)))
          ($labels (gslt:list-to-tuple (guest:clauses (gslt:items-of-kind inference $items)))))
     (println! (signature $words $ports $labels))))
'''
    request = f'!(guest:signature {json.dumps(str(Path(page).resolve()))})'
    p = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "--no-results",
                        "-e", script + request], text=True, capture_output=True, timeout=1200, cwd=ROOT)
    if p.returncode or p.stderr or not p.stdout:
        raise RuntimeError(f"cannot obtain guest signature ({p.returncode}, {p.stderr[-300:]})")
    return signature(p.stdout)


@dataclass(frozen=True)
class Fact:
    label: str
    relation: str
    inputs: tuple[str, ...]
    outputs: tuple[str, ...]


def render(term):
    return term if isinstance(term, str) else "(" + " ".join(map(render, term)) + ")"


def label_of(name):
    return json.loads(name) if name.startswith('"') else name


@dataclass(frozen=True)
class Offer:
    index: int
    rule: list
    alternatives: tuple[str, ...]

    def updated(self, labels):
        choices = "".join(f"(alt {label} " for label in labels) + "stop" + ")" * len(labels)
        return render([*self.rule[:-1], ["make", ["pick", choices, *self.rule[-1][1][2:]]]])


@dataclass(frozen=True)
class Dispatch:
    lines: tuple[str, ...]
    labels: frozenset[str]
    sites: dict[str, int]
    misses: dict[str, int]
    offers: dict[str, tuple[Offer, ...]]

    def edited(self, changes):
        return "".join(changes.get(i, line) + "\n" for i, line in enumerate(self.lines))


@lru_cache(maxsize=3)
def dispatch(program):
    """Identify the call sites, alternatives and negative branches structurally."""
    labels, sites, misses, offers = set(), {}, {}, {}
    indexed, buckets = {}, defaultdict(list)
    lines = tuple(program.splitlines())
    for i, line in enumerate(lines):
        if not line.strip():
            continue
        [rule] = trees(line)
        if rule[0] in ("step", "native-binder", "collection", "normal-carrier", "normal-cancel"):
            continue
        if rule[0] != "transform":
            raise ValueError(f"unexpected guest declaration {rule[0]}")
        name = label_of(rule[1])
        if name in labels:
            raise ValueError(f"duplicate guest transform {name}")
        labels.add(name)
        if rule[2][0] != "take" or len(rule[2]) != 2:
            continue
        ticket = rule[2][1]
        if ticket[0] == "try" and len(ticket) == 5:
            source = label_of(ticket[1])
            if source == name:
                sites[name] = i
            elif any(clause[0] == "absent" for clause in rule[3:]):
                misses[source] = i
        elif (ticket[0] == "run" and len(ticket) == 3 and
              isinstance(ticket[2], list) and ticket[2][0] == "dispatch"):
            sites[name] = i
        elif ((ticket[0] == "run" and isinstance(ticket[1], list) and ticket[1][0] == "scan"
               and ticket[1][3] == "end" and ticket[2][0] == "under")
              or (ticket[0] == "pick" and isinstance(ticket[1], list) and ticket[1][0] == "by")):
            if rule[-1][0] != "make" or len(rule[-1]) != 2 or rule[-1][1][0] != "pick":
                raise ValueError(f"invalid search selector {name}")
            chain, labels_here = rule[-1][1][1], []
            if isinstance(chain, list) and chain[0] == "by":
                relation = ticket[2][1][1][0]
                if chain[1] in indexed:
                    raise ValueError(f"duplicate search index for {relation}")
                indexed[chain[1]] = relation
                continue
            while isinstance(chain, list) and chain[0] == "alt":
                _, label, chain = chain
                labels_here.append(label)
            if chain != "stop":
                raise ValueError(f"invalid search alternatives for {name}")
            offer = Offer(i, rule, tuple(labels_here))
            if ticket[0] == "pick":
                buckets[ticket[1][1]].append(offer)
            else:
                relation = ticket[2][1][1][0]
                if relation in offers:
                    raise ValueError(f"duplicate search alternatives for {relation}")
                offers[relation] = (offer,)
    if indexed.keys() != buckets.keys():
        raise ValueError("the search indexes and their entries disagree")
    for key, relation in indexed.items():
        if relation in offers:
            raise ValueError(f"duplicate search alternatives for {relation}")
        offers[relation] = tuple(buckets[key])
    if not sites or not offers:
        raise ValueError("expected the compiled guest's scoped choice protocol")
    return Dispatch(lines, frozenset(labels), sites, misses, offers)


def without(program, source):
    """Remove a source clause and its entries in the negative search protocol."""
    image = dispatch(program)
    edits = {image.sites[source]: ""}
    if source in image.misses:
        edits[image.misses[source]] = ""
    for selectors in image.offers.values():
        for offer in selectors:
            rest = [label for label in offer.alternatives if label_of(label) != source]
            if len(rest) != len(offer.alternatives):
                edits[offer.index] = offer.updated(rest)
    return image.edited(edits)


def input_rules(fact, selector):
    """The input pattern and its exact complement share the same scope."""
    ok = f'(try {selector} $observer $skip'
    probe = f'(try {selector} $observer (jump $skip)'
    output = [f"(@apply $value{i} e)" for i in range(len(fact.outputs))]
    arguments = " ".join([*fact.inputs, *output])
    asked = f'(under (e. ({fact.relation} {arguments})) $k)'
    reply = (f'(return-values (e. (values {" ".join(fact.outputs)})) (e. (values {" ".join(output)})) $k)'
             if output else '(* $k)')
    yield f'(transform {selector} (take {ok} {asked})) (make (run $observer {reply})))'
    missed = json.dumps("input.miss." + fact.label)
    yield (f'(transform {missed} (take {probe} (under $subject $k))) '
           f'(absent {probe} {asked})) (make (@apply $skip (under $subject $k))))')


def provide(program, interface, facts):
    """Attach the guest's observations as transforms, leaving no rows at termination."""
    image = dispatch(program)
    tables, seen = defaultdict(list), set()
    for fact in facts:
        if interface.ports.get(fact.relation) != (len(fact.inputs), len(fact.outputs)):
            raise ValueError(f"observation does not fit the declared ports of {fact.relation}")
        if any(t.startswith("$") for field in fact.inputs + fact.outputs for t in TOKEN.findall(field)):
            raise ValueError(f"an observation must supply closed terms to {fact.relation}")
        key = fact.relation, fact.inputs
        if key in seen:
            raise ValueError(f"multiple observations at one {fact.relation} key")
        seen.add(key)
        tables[fact.relation].append(fact)
    edits, extra, names = {}, [], set(image.labels)
    for relation, table in tables.items():
        selectors = image.offers.get(relation)
        if not selectors:
            raise ValueError(f"no compiled alternative selector for {relation}")
        choices = []
        for fact in table:
            pair = ("input." + fact.label, "input.miss." + fact.label)
            if names.intersection(pair):
                raise ValueError(f"duplicate input label {fact.label}")
            names.update(pair)
            selector = json.dumps(pair[0])
            choices.append(selector)
            extra.extend(input_rules(fact, selector))
        # A later input did not participate in the static partition.
        # Each possible bucket must therefore consider it in order.
        for offer in selectors:
            edits[offer.index] = offer.updated([*offer.alternatives, *choices])
    return image.edited(edits) + "\n".join(extra) + "\n"


# A selected answer is a witness. Only a closed negative search can
# establish absence. The selected path is checked against the original
# program, with no supplied choices during the initial search.
NO_RUN = "no reachable answer"


@dataclass(frozen=True)
class Result:
    answer: str = ""
    fault: str = ""
    steps: str = ""
    used: Counter = None
    failure: str = ""
    exhaustive: bool = False
    other_outcomes: int = 0
    states: int = 0
    work: int = 0

    @property
    def status(self):
        if self.fault == NO_RUN:
            return "no-answer"
        if self.fault or not self.answer:
            return self.failure or "unexpected"
        return "derived" if self.exhaustive else "witness"


def step_labels(row):
    """Count a native path without building a syntax tree of the entire trace."""
    tokens = (m.group(0) for m in TOKEN.finditer(row))
    if next(tokens, None) != "(" or next(tokens, None) != "steps":
        raise ValueError("expected a native choice record")
    labels = Counter()
    names = {}
    while True:
        opening = next(tokens, None)
        if opening == ")" and next(tokens, None) is None:
            return labels
        if opening != "(":
            raise ValueError("expected one complete native choice record")
        index, name = next(tokens, ""), next(tokens, "")
        if not index.isdecimal() or not name.startswith('"') or next(tokens, None) != ")":
            raise ValueError("a recorded step needs its successor index and transform label")
        if name not in names:
            names[name] = json.loads(name)
        labels[names[name]] += 1


def observe(lines, *, first, record, replay, budget):
    """Check all framing, cardinality, completion and replay signals."""
    answers, records, checked, invalid, summary, interpretations = [], [], 0, 0, None, 0
    for raw in lines:
        line = raw.rstrip("\n")
        if summary is not None:
            return Result(fault="output following the exploration summary")
        if line.startswith("(interpretation "):
            [header] = trees(line)
            profile = [option for option in header[1:] if option
                       and option[0] in ("observe", "budget", "first", "shortest", "outcomes")]
            expected = [["observe", "outcomes"], ["budget", str(budget)],
                        ["first" if first else "outcomes", "answer"]]
            if sorted(profile) != sorted(expected):
                return Result(fault="the runner changed the requested profile")
            interpretations += 1
        elif line == "(steps)" or line.startswith("(steps "):
            records.append(line)
        elif line == "(checked steps)":
            checked += 1
        elif line == "(invalid steps)":
            invalid += 1
        elif line.startswith("(explored "):
            [summary] = trees(line)
        elif line.startswith("(selected " if first else "(outcome "):
            [state] = trees(line)
            if (len(state) != 2 or not isinstance(state[1], list)
                    or len(state[1]) != 2 or state[1][0] != "answer"):
                return Result(fault="expected one answer in the terminal store")
            # Keep the original text so large worlds do not have to
            # be reprinted and the term reader can restore binder scopes.
            prefix = "(selected (answer " if first else "(outcome (answer "
            if not line.startswith(prefix) or not line.endswith("))"):
                return Result(fault="malformed answer")
            value = line[len(prefix):-2]
            if any(token.startswith("?") and token[1:].isdecimal() for token in TOKEN.findall(value)):
                return Result(fault="open answer in a terminal store")
            answers.append(value)
        else:
            return Result(fault=f"unexpected Transform response {line[:180]}")
    if interpretations != 1 or not summary or summary[0] != "explored":
        return Result(fault="missing or repeated interpretation or summary")
    exhausted = ["memory", "exhausted"] in summary[1:]
    if exhausted:
        summary.remove(["memory", "exhausted"])
    if len(summary) != (5 if first else 6) or any(len(part) != 2 for part in summary[1:]):
        return Result(fault=f"indeterminate exploration {summary}", failure="unknown")
    fields = dict(summary[1:])
    other = fields.pop("other-outcomes", "0" if first else "")
    if (fields.keys() != {"states", "work", "cycle", "finished"}
            or any(not fields[k].isdecimal() for k in ("states", "work"))
            or not other.isdecimal() or int(other) + len(answers) > int(fields["states"])
            or any(fields[k] not in ("true", "false") for k in ("finished", "cycle"))):
        return Result(fault=f"malformed exploration summary {summary}")
    stats = dict(other_outcomes=int(other), states=int(fields["states"]), work=int(fields["work"]))
    if exhausted:
        return Result(fault="the Transform search exhausted memory", failure="memory", **stats)
    if invalid:
        if invalid == 1 and replay and not (answers or records or checked):
            return Result(fault="the recorded path does not match the program and question", failure="invalid", **stats)
        return Result(fault="inconsistent native replay verdict")
    if fields["cycle"] == "true":
        return Result(fault="cyclic exploration", failure="unknown", **stats)
    if fields["finished"] == "false" and not (first and len(answers) == 1):
        if int(fields["work"]) >= budget:
            return Result(fault=f"exploration reached its work budget of {budget}", failure="budget", **stats)
        return Result(fault=f"unfinished exploration {summary}", failure="unknown", **stats)
    if len(answers) > 1:
        return Result(fault=f"{len(answers)} results of one run", failure="ambiguous", **stats)
    if checked != int(replay):
        return Result(fault="missing or unexpected native replay verdict")
    if len(records) != int(record and bool(answers)):
        return Result(fault="missing or unexpected native choice record")
    if not answers:
        return Result(fault="replay produced no answer" if replay else NO_RUN, **stats)
    if records:
        return Result(answers[0], steps=records[0], used=step_labels(records[0]),
                      exhaustive=not first, **stats)
    return Result(answers[0], used=Counter(), exhaustive=not first, **stats)


def run(binary, program, request, budget, *, first=None, record=False, replay="", limit=1200,
        session=None):
    """A record alone selects one witness. Explicit first=False keeps
    the exhaustive observation and records one path in that search.
    """
    if record and replay:
        raise ValueError("record and replay are separate runs")
    if first is None:
        first = record
    first = first or bool(replay)
    options = [f"budget={budget}"]
    options.append("first=answer" if first else "outcomes=answer")
    if replay:
        options.append("replay=steps")
    elif record:
        options.append("record=steps")
    profile = ",".join(options)
    command = request + "\n" + replay + "\n"
    mode = dict(first=first, record=record, replay=bool(replay), budget=budget)
    if session:
        # A fresh document for each guest file. A replay includes the goal
        # and choices together in one length-delimited session command.
        with tempfile.NamedTemporaryFile() as document:
            document.write(program.encode())
            document.flush()
            cmd = [session, document.name, "/dev/stdin", profile]
            if replay:
                command = f"#{len(command.encode())}\n{command}"
            return invoke(cmd, command, limit, mode)
    cmd = [binary, "--lang", "tcalc", "--profile", profile, "/dev/stdin"]
    return invoke(cmd, program + "\n" + command, limit, mode)


def invoke(cmd, source, limit, mode):
    expired = threading.Event()
    with tempfile.TemporaryFile() as errors, subprocess.Popen(
            cmd, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors, text=True) as proc:
        def cancel():
            expired.set()
            proc.kill()
        timer = threading.Timer(limit, cancel)
        timer.start()
        try:
            proc.stdin.write(source)
            proc.stdin.close()
            result = observe(proc.stdout, **mode)
            if proc.poll() is None and not proc.stdout.closed:
                # A malformed response can finish the reader early.
                for _ in proc.stdout:
                    pass
        except (ValueError, TypeError, IndexError, OSError, AttributeError) as err:
            if proc.poll() is None:
                proc.kill()
            result = Result(fault=f"unreadable Transform response {err}")
        finally:
            proc.wait()
            timer.cancel()
            timer.join()
        errors.seek(0)
        error = errors.read(500).decode(errors="replace").strip()
        if expired.is_set():
            return Result(fault="Transform run timed out", failure="timeout")
        if result.failure == "memory":
            return result
        if proc.returncode or error:
            return Result(fault=f"Transform runner exited {proc.returncode} {error or result.fault}",
                          failure="process")
        return result


def verify(binary, program, request, result, budget, *, limit=1200, session=None):
    if not result.steps or not result.answer or result.fault:
        return "missing recorded answer"
    try:
        step_labels(result.steps)
    except (AttributeError, IndexError, TypeError, ValueError):
        return "malformed step record"
    replay = run(binary, program, request, budget, replay=result.steps, limit=limit, session=session)
    if replay.fault:
        return replay.fault
    if replay.answer != result.answer:
        return "native replay changed the selected answer"
    return ""
