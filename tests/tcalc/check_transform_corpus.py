#!/usr/bin/env python3
"""Exercise the direct higher-order compiler on authored modules and CeTTa fixtures."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from functools import lru_cache

from check_compiler_coverage import declarations
from direct_observations import Gap, Probe, check, inventory, labels, one
from guest_transform import NO_RUN, label_of, render, run
from transform_program import trees
from direct_cases import CASES, INVALID_CASES, TYPED_ENTRIES, Case, composed_numeral


FIXTURES = Path(__file__).resolve().parent
COMPILER = FIXTURES.parents[1] / "lib/tcalc_gslt_transform.metta"
APPLY = ('((definition "Apply" ("f" "x") "?f[x]") '
         '(definition "Apply3" ("f" "x" "y" "z") "?f[x,y,z]"))')


@dataclass
class Reading:
    source: str
    theory: str
    result: str
    rewrites: int = 0
    rules: int = 0
    frames: int = 0
    context_rules: int = 0
    mixed_rules: int = 0
    positions: int = 0
    equations: int = 0
    explicit_equations: int = 0
    inferences: int = 0
    emitted_rewrites: int = 0
    emitted_inferences: int = 0
    emitted_equations: int = 0
    observation: str = ""
    checked_cases: int = 0
    other_reading: str = ""
    detail: str = ""
    interpreted_in: str = ""


def directories(paths):
    result = "LNil"
    for path in reversed(paths):
        result = f"(LCons {json.dumps(str(path))} {result})"
    return result


def entry_point(root, name, source, theory):
    """Some source fragments take their signatures from a surrounding application."""
    if name == "module/MeTTaToMegalodon.module" and theory == "ComposeOver":
        return root / "examples/MeTTaMegalodonComposition.module", "Translation", "()"
    if name in ("module/IndexedNatVecAppend.module", "fixtures/modules/gslt/IndexedNatVecAppend.module"):
        return FIXTURES / "indexed_append.module", "Converted", "()"
    if name in ("module/IndexedSearchTreeFold.module", "fixtures/indexed_folds.module"):
        return FIXTURES / "indexed_folds.module", "Search", APPLY
    if name == "module/IndexedVectorTreeFold.module":
        return FIXTURES / "indexed_folds.module", "VectorTree", APPLY
    return source, theory, "()"


def compiler_input(source, theory, library, notation, inputs, destination, wanted="automatic"):
    quoted = json.dumps
    return f'''!(import! &self {quoted(str(COMPILER))})
!(import! &self {quoted(str(FIXTURES / "direct_probes.metta"))})
!(corpus:compile {quoted(str(source))} {quoted(theory)} {library} {notation} {inputs}
    {quoted(str(destination))} {quoted(str(destination.with_suffix(".formations.tcalc")))} {wanted})
'''


def execute(binary, arguments, timeout):
    result = subprocess.run([binary, *arguments], capture_output=True, text=True, timeout=timeout)
    if result.returncode or result.stderr:
        raise ValueError(f"exit {result.returncode} " + (result.stderr or result.stdout)[-500:])
    return result.stdout.splitlines()


def selected_case(reading, probe):
    if reading.source == "fixtures/apart_open_rest_rewrite.module":
        return Case("Diff", '(derive (prove "Item" ("GoDiff" ("C" ("A"))) ~> ("Ok")))',
                    changed='(prove "Item" ("GoSwap" ("C" ("A"))) ~> ("Bad"))')
    if reading.source == "fixtures/apart_nonhomogeneous_unit.module":
        return Case("AB", '(derive (ab) (shared))', changed='(emptyEq)')
    if reading.source == "fixtures/short_forms.module":
        if reading.theory in ("AnyReply", "TermReply"):
            # Twice needs two steps from ok. Neither theory supplies even one.
            return Case("Twice", '(prove "Term" ("App" ("ok") ("ok")) ~> ("App" ("bad") ("bad")))',
                        negative_only=True)
        if reading.theory in ("Signs", "SignsInFull"):
            return Case("NotSame", '(derive (prove "Term" ("App" ("ok") ("bad")) ~> ("bad")))',
                        changed='(prove "Term" ("App" ("ok") ("bad")) ~> ("ok"))')
        if reading.theory in ("Contexts", "ContextsInFull"):
            return Case("Pair", '(canonical "Term" ("Pair" ("A") ("A")))')
        if reading.theory == "Nameless":
            return Case('"value(ok)"', '(derive (value ("ok")))', changed='(value ("bad"))')
    if reading.source == "fixtures/short_forms_in_words.module" and reading.theory in ("Short", "InFull", "Nameless"):
        label = '"data((a ...b))"' if reading.theory == "Nameless" else "One"
        return Case(label, '(derive (data ("Cons" ("Basic" ("Nil")) ("Basic" ("Nil")))))',
                    changed='(data ("Basic" ("Nil")))')
    if reading.source == "module/MeTTaToMegalodon.module" and reading.theory == "ComposeOver":
        return composed_numeral()
    authored = CASES.get(reading.source.removesuffix(".module"))
    if authored or probe == "none":
        return authored
    # A built-in constructor such as Vec is a symbol, an authored name a string.
    name, goal = re.fullmatch(r'\(Probe ("(?:[^"\\]|\\.)*"|\S+) (".*")\)', probe).groups()
    return Case(json.loads(name) if name.startswith('"') else name, json.loads(goal))


def observe(options, program, reading, metadata, inputs, proof_images):
    source = program.read_text()
    table = inventory(reading, metadata[1:-1], source, inputs)
    forms = program.with_suffix(".formations.tcalc")
    if table.formation:
        labels(forms.read_text(), table.formation)
    if reading.source in TYPED_ENTRIES and reading.theory == TYPED_ENTRIES[reading.source].theory:
        cases = TYPED_ENTRIES[reading.source].cases
    else:
        cases = selected_case(reading, render(metadata[-1]))
        if not isinstance(cases, tuple):
            cases = (cases,)
    if not cases or None in cases:
        raise Gap("missing observation for compiled theory")
    errors = []
    statuses = []
    for index, selected in enumerate(cases):
        label = label_of(selected.label)
        reading.observation = f"{reading.observation},{label}" if index else label
        probe = Probe(options.binary, program.with_suffix(f".{index}"), options.budget,
                      options.timeout or 1200, table, label)
        try:
            reading.result = check(probe, selected, source, forms, proof_images)
            reading.checked_cases += 1
            statuses.append((index, label, reading.result, ""))
        except Gap as error:
            errors.append(f"{label} {error}")
            statuses.append((index, label, error.kind, str(error)))
        except subprocess.TimeoutExpired as error:
            errors.append(f"{label} timeout")
            statuses.append((index, label, "timeout", f"exceeded {error.timeout} seconds"))
        except (ValueError, OSError, IndexError, AttributeError, TypeError) as error:
            errors.append(f"{label} {error}")
            statuses.append((index, label, "error", str(error)))
    with program.with_suffix(".observations.tsv").open("w") as evidence:
        rows = csv.writer(evidence, delimiter="\t")
        rows.writerow(("index", "label", "result", "detail"))
        rows.writerows(statuses)
    if errors:
        category = ValueError if any(row[2] == "error" for row in statuses) else Gap
        raise category(" | ".join(errors))


def order_projection(options, program, source, *, witness=False):
    """Use the library traversal order only for witnesses. Compare all forms."""
    from hashlib import sha256
    parts = trees(source)
    slots = sum(t[0] == "transform" for t in parts)
    stem = program.stem + "." + sha256(source.encode()).hexdigest()[:16]
    path = program.with_name(stem + ".input.tcalc")
    target = program.with_name(stem + (".search.tcalc" if witness else ".ordered.tcalc"))
    path.write_text(source)
    operation, tag = ("gslt:witness-order", "Search") if witness else ("gslt:specific-first", "Compiled")
    code = f'''!(import! &self {json.dumps(str(COMPILER))})
!(import! &self fs)
!(let* (($text (fs:read-text {json.dumps(str(path))}))
        (({tag} $rules 0 $result) ({operation} (Compiled {slots} 0 $text)))
        (() (fs:write {json.dumps(str(target))} $result)))
   (println! $rules))'''
    result = execute(options.binary, ["--lang", options.language, "--profile", "extended",
                                      "--no-results", "-e", code], options.timeout)
    arranged = target.read_text()
    expected = Counter(map(render, parts))
    if witness and any(t[0] == "transform" and t[2][1][0] == "convert" and t[3][:1] == ["make"]
                       and t[3][1][0] == "exchange" for t in parts):
        shortcut = "witness.exchange"
        while shortcut in source:
            shortcut += "_"
        offer = (f'(transform "{shortcut}" (take (convert $s $p (v. (@ (return-values $q v $k))))) '
                 '(make (exchange (e. $s) $q (v. (@ (return-values $p v $k))))))')
        call = "under" if "(take (under " in source else "goal"
        prior = (f'(transform "{shortcut}.before" (take ({call} $claim '
                 '(@ (convert $s $p (v. (@ (return-values $q v $k))))))) '
                 f'(make (exchange (e. $s) $q (r. (@ (return-values $p r (@ ({call} $claim $k))))))))')
        expected[offer] += 1
        expected[prior] += 1
        slots += 2
    if result != [str(slots)] or expected != Counter(map(render, trees(arranged))):
        raise ValueError("the traversal order changed the Transform multiset")
    return arranged


def ground_projection(options, program, source, goal):
    """Check the closed observer's source labels, support rows and complete request."""
    from hashlib import sha256
    _, tag, left, relation, right = goal
    if relation != "~>":
        raise ValueError("the ground-step observer needs a directed edge")
    key = sha256((source + render(goal)).encode()).hexdigest()[:16]
    raw = program.with_name(f"{program.stem}.{key}.base.tcalc")
    target = program.with_name(f"{program.stem}.{key}.fixed.tcalc")
    raw.write_text(source)
    original = [row for row in trees(source) if row[0] == "transform"]
    arguments = " ".join(json.dumps(render(term)) for term in (tag, left, right))
    code = f'''!(import! &self {json.dumps(str(COMPILER))})
!(import! &self fs)
!(let $text (fs:read-text {json.dumps(str(raw))})
   (println! (case (gslt:ground-step (Compiled {len(original)} 0 $text) {arguments})
     (((Search $rules 0 $result) (let () (fs:write {json.dumps(str(target))} $result) $rules))
      ($bad $bad)))))'''
    result = execute(options.binary, ["--lang", options.language, "--profile", "extended",
                                      "--no-results", "-e", code], options.timeout)
    if len(result) != 1 or not result[0].isdecimal():
        raise Gap("missing ground observation " + repr(result[:1])[:180])
    body, query = target.read_text().rstrip().rsplit("\n", 1)
    prefix = "decision_"
    while prefix in source + arguments:
        prefix += "_"
    expected = ["focus", tag, ["e.", left], ["r.", ["@", [prefix + "result", ["@apply", "r", "unit"], right]]]]
    if one(query) != expected:
        raise ValueError("the closed step changed the requested endpoints")
    forms = trees(body)
    extra = [row for row in forms if row[0] == prefix + "supported"]
    if any(len(row) != 2 or not isinstance(json.loads(row[1]), str) for row in extra):
        raise ValueError("malformed productivity evidence")
    rules = labels("\n".join(render(row) for row in forms if row not in extra), int(result[0]))
    retained = {json.loads(row[1]) for row in original}
    additions = set(rules) - retained
    if (retained - set(rules) or prefix + "endpoint" not in additions or
            any(not re.fullmatch(re.escape(prefix) + r"(?:endpoint|finish|parameter\.\d+)", name)
                for name in additions)):
        raise Gap("the ground observer lost or invented a source clause")
    return body, query


def compile_proofs(options, source, theory, library, notation, program, inputs, rank):
    if notation != "()":
        raise Gap("proof projection does not preserve supplied notation")
    paths, script = [], [f'!(import! &self {json.dumps(str(COMPILER))})',
                         f'!(import! &self {json.dumps(str(FIXTURES / "direct_probes.metta"))})']
    args = f"{json.dumps(str(source))} {json.dumps(theory)} {library}"
    if inputs != "()":
        record = f"(corpus:proof-file {args} record-proof {inputs} {rank if rank is not None else 'none'})"
    elif rank is not None:
        record = f"(gslt:compile-proof-family {args} {rank})"
    else:
        record = f"(gslt:compile-recording {args})"
    imports = len(script)
    stem = program.stem + (f".rank-{rank}" if rank is not None else "")
    # Synthesize intermediate statements from the proof before checking
    # their common forward reduct. Pin an all-input statement for a
    # symmetric comparison that could otherwise explore infinitely many
    # expansions before noticing a mismatched conclusion.
    symmetric = any("(@ (convert " in line and ("(take (under " in line or "(take (goal " in line)
                    for line in program.read_text().splitlines())
    reader = (f"(corpus:proof-file {args} check-statement () none)"
              if inputs == "()" and symmetric else f"(gslt:compile-with-proofs {args})")
    for name, request in [("recording", record), ("with-proofs", reader)]:
        output = program.with_name(f"{stem}.{name}.tcalc")
        paths.append(output)
        script.append(f'''!(case {request}
  (((Compiled $rules $n $text) (let () (fs:write {json.dumps(str(output))} $text) (built $rules $n)))
   ($other $other)))''')
    driver = program.with_name(f"{stem}.proofs.metta")
    driver.write_text("\n".join(script))
    trace = execute(options.cetta, [driver], options.timeout)
    if len(trace) != imports + 2 or trace[:imports] != ["true"] * imports:
        raise ValueError("unexpected proof compiler output " + repr(trace)[:240])
    images = []
    for path, message in zip(paths, trace[imports:], strict=True):
        counts = re.fullmatch(r"\(built (\d+) (\d+)\)", message)
        if not counts:
            raise Gap(f"proof projection did not compile {message[:230]}")
        image = path.read_text()
        labels(image, sum(map(int, counts.groups())))
        images.append(image)
    return images


def compile_sequent(options, source, theory, library, notation, inputs, job):
    if notation != "()":
        raise Gap("sequent observation needs supplied notation")
    base, statement, role, rank = job
    path = base.with_name(base.name + ".scope-" + role + ".tcalc")
    driver = path.with_suffix(".metta")
    # A mode may synthesize a field used by a later premise. In the
    # ordinary all-input reading, constrain the theorem immediately.
    direction = "record-proof" if role in ("discover", "short") else (
        "check-statement" if inputs == "()" else "check-proof")
    driver.write_text(f'''!(import! &self {json.dumps(str(COMPILER))})
!(import! &self {json.dumps(str(FIXTURES / "direct_probes.metta"))})
!(corpus:sequent {json.dumps(str(source))} {json.dumps(theory)} {library} {inputs}
  {statement} {direction} {rank} {json.dumps(str(path))})''')
    trace = execute(options.cetta, [driver], options.timeout)
    if len(trace) != 3 or trace[:2] != ["true", "true"]:
        raise ValueError(f"unexpected sequent compiler response {trace[:2]!s}"[:240])
    reply = one(trace[2])
    if len(reply) != 5 or reply[0] != "question":
        raise Gap(f"sequent projection did not compile {trace[2][:230]}")
    _, head, rule, rules, frames = reply
    image = path.read_text()
    labels(image, int(rules) + int(frames))
    return json.loads(head), json.loads(rule), image


def compile_claim(options, source, theory, library, notation, program, claim, mode=None):
    if notation != "()":
        raise Gap("claim projection does not preserve supplied notation")
    selector = json.dumps(theory)
    if mode:
        selector = f"(internal {mode} {selector})"
    if claim is None:
        operation = f"gslt:compile-transform {json.dumps(str(source))} {selector} {library}"
        role = mode
    else:
        operation = f"gslt:compile-claim {json.dumps(str(source))} {selector} {library} {claim}"
        role = "record-step" if "(derivations " in claim else "prove"
        if mode:
            role += "." + mode
    path = program.with_suffix("." + role + ".tcalc")
    driver = path.with_suffix(".metta")
    driver.write_text(f'''!(import! &self {json.dumps(str(COMPILER))})
!(case ({operation})
  (((Compiled $rules $n $text) (let () (fs:write {json.dumps(str(path))} $text) (built $rules $n)))
   ($other $other)))''')
    trace = execute(options.cetta, [driver], options.timeout)
    if len(trace) != 2 or trace[0] != "true":
        raise ValueError(f"claim projection did not produce one request {trace[:2]!s}"[:240])
    counts = re.fullmatch(r"\(built (\d+) (\d+)\)", trace[1])
    if not counts:
        raise Gap(f"claim projection did not compile {trace[1][:230]}")
    if claim is None:
        image = path.read_text()
        labels(image, sum(map(int, counts.groups())))
        return image
    image, request = path.read_text().rstrip().rsplit("\n", 1)
    labels(image, sum(map(int, counts.groups())))
    return image, request


def typed_inputs(options, source, theory, library, notation, program, fields):
    """Check all new symbols and givens against the same source signature."""
    driver = program.with_suffix(".providers.metta")
    sidecar = program.with_suffix(".providers.signature")
    signatures = COMPILER.parent / "gslt/interpretation/checker_signatures.metta"
    script = f'''!(import! &self {json.dumps(str(COMPILER.with_name("tcalc_gslt_computed.metta")))})
!(import! &self {json.dumps(str(signatures))})
!(import! &self tcalc)
!(import! &self fs)
!(let* (((gslt:theory-document $name $value $blocks)
          (gslt:read-theory-file {json.dumps(str(source))} {json.dumps(theory)} {library}))
        ((Presentation $lang (gvalue $items $_ $_1 $_2 $_3))
          (gslt:program-presentation $name $value {notation} $blocks))
        ($table (signature:table $lang $items LNil))
        (() (fs:write {json.dumps(str(sidecar))} $table))
        ($program (fs:read-text {json.dumps(str(program))}))
        ($s (tcalc:open (typed $program $table) "budget={options.budget}"))'''
    checks, names = [], []
    for field in trees(fields):
        head, *parts = field
        if head == "constructor":
            name, sort = parts
            # This is the type of a new constant in the signature table.
            command = f"(tcalc:extend $s (result-sort {name} {render(sort)}) ())"
            checks.append(["extended", name])
        elif head == "given":
            label, statement = parts
            command = f"(tcalc:given $s {label} {render(statement)})"
            checks.append(["given", label])
        elif head == "relation-table":
            continue
        else:
            raise Gap(f"unknown provider {head}")
        names.append(f"$given{len(names)}")
        script += f"\n        ({names[-1]} {command})"
    driver.write_text(script + f')\n    (println! (verified {" ".join(names)})))\n')
    proc = subprocess.run([options.binary, "--lang", options.language, "--profile", "extended",
                           "--no-results", driver], capture_output=True, text=True, timeout=options.timeout)
    if proc.returncode or proc.stderr or proc.stdout.splitlines() != [render(["verified", *checks])]:
        raise Gap(f"provider types not established {proc.stderr[:120]} {proc.stdout[:200]}")


def typed_page(options, source, theory, library, notation, program):
    """Produce the proof-receiving image and its *separate* typed signature."""
    path = program.with_suffix(".typed.tcalc")
    sidecar = program.with_suffix(".signature")
    driver = path.with_suffix(".metta")
    signatures = COMPILER.parent / "gslt/interpretation/checker_signatures.metta"
    driver.write_text(f'''!(import! &self {json.dumps(str(COMPILER.with_name("tcalc_gslt_computed.metta")))})
!(import! &self {json.dumps(str(signatures))})
!(case (gslt:read-theory-file {json.dumps(str(source))} {json.dumps(theory)} {library})
   (((gslt:theory-document $name $value $blocks)
     (case (gslt:program-presentation $name $value {notation} $blocks)
       (((Presentation $lang $named)
         (case (signature:proofs $lang $named)
           (((Typed $program $table)
             (let* ((() (fs:write {json.dumps(str(path))} $program))
                    (() (fs:write {json.dumps(str(sidecar))} $table))) built))
            ($why $why))))
        ($bad $bad))))
    ($error $error)))''')
    trace = execute(options.cetta, [driver], options.timeout)
    if trace != ["true", "true", "built"]:
        raise Gap(f"typed proof page did not compile {trace[-1:]!s}"[:240])
    image = path.read_text()
    labels(image, sum(term[0] == "transform" for term in trees(image)))
    return path, sidecar, options.language


def compare_logic(options, source, work, reading):
    """Ask the separate logic client the same ground question as the step probe."""
    implementation = COMPILER.with_name("tcalc_gslt_logic_query.metta")
    declaration = '(logic (holds "Yes") (mode "Edge" (in out)) (mode "Path" (in out)) (universal "Forall") (fuel 200))'
    target = json.dumps('"Path"("A", "C")')
    check = work / "logic.metta"
    check.write_text(f'!(import! &self {json.dumps(str(implementation))})\n'
                     f'!(tcalc:logic-query {json.dumps(str(source))} "" LNil {declaration} ({target}))\n')
    trace = execute(options.cetta, [check], options.timeout)
    if trace != ["true", "(logic-proved ())"]:
        raise ValueError(f"logic observation changed {trace[:2]}")
    if reading.result != "replay" or "PathStep" not in reading.observation.split(","):
        raise ValueError("the direct probe must replay Path(A,C) before comparing the logic client")
    reading.detail = "Direct Transform and the logic client both derive Path(A,C)."


def invalid_at(name, theory):
    source = name.removesuffix(".module")
    if source in ("fixtures/short_forms", "fixtures/short_forms_in_words"):
        # These are negative selectors in a file with many positive ones.
        # The independent paired reader test specifies the declaration and reason.
        for line in (FIXTURES / "short_forms.expected").read_text().splitlines():
            prefix = f'(invalid {json.dumps(theory)} '
            if line.startswith(prefix):
                reason = line[len(prefix):-1]
                return "reader", f"(reader (gslt:invalid {reason}))"
    if source == "fixtures/refused_inductive_cross_block_shadow" and theory in ("", "Vecs"):
        reason = 'the telescope repeats a name or shadows a family or constructor'
        return "reader", f'(reader (gslt:invalid "{reason}" ("Cons" "Zero")))'
    expected = INVALID_CASES.get(source.removeprefix("fixtures/modules/")) if source.startswith("fixtures/modules/") else None
    if expected and not theory:
        phase, reason, detail = expected
        return phase, f'({phase} (gslt:invalid "{reason}" {detail}))'
    return None


def classify(reading):
    expected = invalid_at(reading.source, reading.theory)
    if expected:
        if (reading.result, reading.detail) == expected:
            reading.result = "expected-invalid"
        else:
            reading.detail = f"expected {expected[1]}, got {reading.result} {reading.detail}"
            reading.result = "control-error"
    return reading


def check_module(options, entry):
    name, source = entry
    work = options.work / name
    work.mkdir(parents=True, exist_ok=True)
    results = []
    selectors = [""]
    if name in TYPED_ENTRIES:
        selectors.append(TYPED_ENTRIES[name].theory)
    for index, theory in enumerate(selectors):
        reading = Reading(name, theory, "loaded")
        driver = work / f"{index}.metta"
        program = work / f"{index}.tcalc"
        module, selected, notation = entry_point(options.gslt_source, name, source, theory)
        typed = name in TYPED_ENTRIES and theory == TYPED_ENTRIES[name].theory
        inputs = TYPED_ENTRIES[name].inputs if typed else "()"
        if module != source or selected != theory:
            reading.interpreted_in = f"{module.name} {selected}"
        library = f"(LCons {json.dumps(str(source.parent))} {options.library})"
        cases = TYPED_ENTRIES[name].cases if typed else selected_case(reading, "none")
        known = cases if isinstance(cases, tuple) else (cases,)
        formation = any(case and case.question.startswith("(canonical ") for case in known)
        suggested = any(case and "(suggest " in case.question for case in known)
        wanted = "suggest" if suggested else "formation" if formation else "provided" if cases else "automatic"
        driver.write_text(compiler_input(module, selected, library, notation, inputs, program, wanted))
        phase = "compile"
        try:
            trace = execute(options.cetta, [driver], options.timeout)
            if len(trace) != 3 or trace[:2] != ["true", "true"]:
                raise ValueError("unexpected compiler output " + repr(trace)[:360])
            message = trace[2]
            metadata = one(message)
            if not theory and metadata[0] == "reader" and metadata[1][:2] == [
                    "gslt:invalid", '"a module with several theories and no entry: name the theory to read"']:
                names, rest = [], metadata[1][2]
                while isinstance(rest, list) and rest[0] == "LCons":
                    names.append(json.loads(rest[1]))
                    rest = rest[2]
                if rest != "LNil" or not names or len(names) != len(set(names)):
                    raise ValueError("invalid theory menu")
                if name == "fixtures/modules/gslt/refused_no_entry.module" and names != ["First", "Second"]:
                    raise ValueError(f"expected First and Second in the library, got {names}")
                declared, default = declarations(source.read_text())
                if default is not None or set(names) != {key for key, _ in declared}:
                    raise Gap(f"selector menu changed {names} versus {declared}")
                for key, arity in declared:
                    if key not in selectors:
                        if arity and entry_point(options.gslt_source, name, source, key)[0] == source:
                            results.append(Reading(name, key, "application-gap", detail=f"needs {arity} parameters"))
                        else:
                            selectors.append(key)
                continue
            if name == "fixtures/modules/gslt/refused_no_entry.module" and not theory:
                raise ValueError("the library must decline an unnamed selection and offer both theories")
            if metadata[0] in ("reader", "presentation", "lowering"):
                if (len(metadata) != 2 or not isinstance(metadata[1], list)
                        or len(metadata[1]) != 3 or metadata[1][0] != "gslt:invalid"):
                    raise Gap("uninterpreted compilation " + message[:360])
                reading.result = metadata[0]
                reading.detail = message
                results.append(reading)
                continue
            if len(metadata) != 13 or metadata[0] != "compiled":
                raise ValueError("unexpected compilation result " + message[:360])
            phase = "load"
            loaded = run(options.binary, program.read_text(), "", options.budget, limit=options.timeout or 1200)
            if loaded.fault != NO_RUN:
                raise ValueError("unexpected load result " + repr(loaded)[:360])
            phase = "probe"
            @lru_cache(maxsize=None)
            def images(role="proofs", claim=None):
                args = options, module, selected, library, notation, program
                if role in ("ordered", "witness"):
                    return order_projection(options, program, claim, witness=role == "witness")
                if role == "ground":
                    text, question = claim
                    return ground_projection(options, program, text, one(question))
                if role == "sequent":
                    return compile_sequent(options, module, selected, library, notation, inputs, claim)
                if role == "inputs":
                    return typed_inputs(*args, claim)
                if role == "typed":
                    return typed_page(*args)
                if role == "claim":
                    return compile_claim(*args, claim)
                if role in ("presentation", "equational"):
                    return compile_claim(*args, claim, role)
                return compile_proofs(*args, inputs, claim)
            observe(options, program, reading, metadata, inputs, images)
            if name == "fixtures/modules/logic/RelationalLogic.module":
                phase = "logic"
                compare_logic(options, source, work, reading)
        except subprocess.TimeoutExpired:
            reading.result = phase + "-timeout"
        except Gap as exc:
            reading.result = phase + "-gap"
            reading.detail = str(exc).replace("\n", " ")[:720]
        except (ValueError, OSError, IndexError, AttributeError, TypeError) as exc:
            reading.result = phase + "-error"
            reading.detail = str(exc).replace("\n", " ")[:480]
        results.append(reading)
    return [classify(reading) for reading in results]


def authored_cases(pattern=None):
    """Keep distinct questions with the same root label in their original order."""
    groups = {(name + ".module", ""): cases if isinstance(cases, tuple) else (cases,)
              for name, cases in CASES.items()}
    for path, entry in TYPED_ENTRIES.items():
        if (path, entry.theory) in groups:
            raise ValueError(f"duplicate group of questions for {path} {entry.theory}")
        groups[path, entry.theory] = entry.cases
    return {key: tuple(label_of(case.label) for case in cases) for key, cases in groups.items()
            if not pattern or re.search(pattern, key[0])}


def check_authored(requirements, results):
    wanted = Counter((source, theory, ",".join(labels), len(labels))
                     for (source, theory), labels in requirements.items())
    actual = Counter((r.source, r.theory, r.observation, r.checked_cases)
                     for r in results if (r.source, r.theory) in requirements)
    if wanted != actual:
        raise Gap(f"missing authored results {list(wanted - actual)} and unexpected results {list(actual - wanted)}")
    return sum(map(len, requirements.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("gslt_source", type=Path, help="Mettapedia/metta/gslt")
    parser.add_argument("work", type=Path)
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--only", help="regular expression on the source path")
    parser.add_argument("--authored", action="store_true",
                        help="require every handwritten question and its selected theory")
    parser.add_argument("--require-complete", action="store_true", help="also check full grammar coverage on an unfiltered run")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--timeout", type=float)
    parser.add_argument("--language", choices=("petta", "he"), default="petta",
                        help="the dialect that runs the programs (default petta)")
    parser.add_argument("--budget", type=int, default=20000000, help="work allowance per Transform query")
    options = parser.parse_args()
    options.binary = options.cetta = options.cetta.resolve(strict=True)
    if options.language == "he":
        os.environ["CETTA_ENGINE"], options.cetta = str(options.cetta), FIXTURES / "he_engine.py"
    root = options.gslt_source.resolve(strict=True)
    options.gslt_source = root
    options.work = options.work.resolve()
    options.work.mkdir(exist_ok=True, parents=True)
    os.environ["HE_CALLS"] = str(options.work / "corpus.calls")
    libraries = [path.resolve(strict=True) for path in options.library]
    options.library = directories([root / "module", root / "examples", *libraries])
    files = [(f"{label}/{path.relative_to(folder)}", path)
             for label, folder in (("module", root / "module"), ("fixtures", FIXTURES))
             for path in sorted(folder.rglob("*.module"))]
    if options.only:
        files = [entry for entry in files if re.search(options.only, entry[0])]
    if options.authored:
        required = authored_cases(options.only)
        paths = {source for source, _ in required}
        files = [entry for entry in files if entry[0] in paths]
        missing = paths - {source for source, _ in files}
        if missing:
            parser.error(f"missing authored sources {sorted(missing)}")
    if not files:
        parser.error("no modules selected")
    counts = Counter()
    totals = Counter()
    accepted = {"conversion", "formation", "replay", "sequent", "derivation", "negative", "expected-invalid"}
    failed = False
    results = []
    with (options.work / "coverage.tsv").open("w") as ledger, ThreadPoolExecutor(options.jobs) as pool:
        report = csv.DictWriter(ledger, fieldnames=Reading.__annotations__, delimiter="\t")
        report.writeheader()
        futures = [pool.submit(check_module, options, entry) for entry in files]
        for future in futures:
            for reading in future.result():
                results.append(reading)
                counts[reading.result] += 1
                totals.update({k: v for k, v in asdict(reading).items() if isinstance(v, int)})
                if reading.other_reading:
                    print(reading.source, reading.other_reading, file=sys.stderr)
                    failed = True
                if reading.result not in accepted:
                    print(reading.source, reading.theory, reading.result, reading.detail, file=sys.stderr)
                    failed = True
                report.writerow(asdict(reading))
            ledger.flush()
    print(len(files), "files", dict(counts))
    print(totals["rewrites"], "source rewrites =", totals["emitted_rewrites"] - totals["mixed_rules"],
          "contraction only +", totals["mixed_rules"], "both +", totals["context_rules"],
          "context only,", totals["positions"], "typed positions")
    if options.authored:
        try:
            checked = check_authored(required, results)
            print(f"{checked} authored questions checked across {len(required)} selected theories")
        except Gap as error:
            print(str(error), file=sys.stderr)
            failed = True
    if options.require_complete and not (options.only or options.authored):
        subprocess.run([sys.executable, "-B", FIXTURES / "check_module_inventory.py",
                        options.cetta, root, options.work], check=True)
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
