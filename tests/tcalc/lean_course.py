"""Read the Lean curriculum in source order, naming otherwise anonymous declarations."""

from dataclasses import dataclass
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
from time import perf_counter_ns

from guest_derivations import ComputationError, compile_source, computed, render
import lean_declarations as kernel


HERE = Path(__file__).parent.resolve()
DECLARATION = re.compile(r"^(def|theorem|inductive|structure|class|example|instance)\s+")
BLOCK = {"inductive", "structure", "class"}


@dataclass(frozen=True)
class Entry:
    name: str
    kind: str
    number: int


def inventory(path):
    body, entries = [], []
    namespace = None
    for line_number, line in enumerate(path.read_text().splitlines(), 1):
        if line == "import Lean":
            continue  # Already imported by the stock expression exporter.
        if line.startswith("namespace "):
            if namespace is not None:
                raise ValueError(f"{path.name} requires nested namespace support")
            namespace = line.split()[1]
        found = DECLARATION.match(line)
        if found:
            assert namespace
            kind = found[1]
            if kind in {"instance", "example"}:
                name = f"lesson{line_number}"
                command = "theorem" if kind == "example" else kind
                line = f"{command} {name} " + line[found.end() :]
            else:
                name = line[found.end() :].split()[0]
            entries.append(Entry(namespace + "." + name, kind, line_number))
        body.append(line)
    if not entries:
        raise ValueError(f"no declarations read in {path.name}")
    return "\n".join(body), entries


def source(path):
    body, entries = inventory(path)
    lines = [
        (HERE / "lean_terms.lean").read_text(),
        "#eval TransformReadback.KernelSource.before [" + ", ".join("`" + e.name for e in entries) + "]",
        body,
    ]
    for entry in entries:
        ref = "`" + entry.name
        call = "block " + ref if entry.kind in BLOCK else f"emit {ref} false"
        lines.append("#eval TransformReadback.KernelSource." + call)
    return "\n".join(lines) + "\n", entries


def exported(lines, entries):
    [host] = [json.loads(line[5:]) for line in lines if line.startswith("HOST ")]
    packet = [json.loads(line.split(" ", 1)[1]) for line in lines if line.startswith(("BLOCK ", "DECL "))]
    assert [item["label"] for item in packet] == [e.name for e in entries]
    return host, packet


def prelude(stock, binary, program, directory):
    """Reconstruct the eliminator equations needed by the chapters."""
    roots = [
        "Nat",
        "Bool",
        "Eq",
        "And",
        "Or",
        "False",
        "Exists",
        "Decidable",
        "Int",
        "List",
        "Option",
        "PSigma",
        "Prod",
        "Nat.le",
        "List.Mem",
        "ByteArray",
        "Lean.Omega.Constraint",
    ]
    code = "\n".join(
        [
            (HERE / "lean_terms.lean").read_text(),
            "#eval TransformReadback.KernelSource.before []",
            *(f"#eval TransformReadback.KernelSource.block `{n}" for n in roots),
            "#eval TransformReadback.KernelSource.quotient",
            "#eval TransformReadback.KernelSource.imported [`String, `Char, `Char.ofNat, `List, `List.nil, `List.cons, `String.ofList]",
        ]
    )
    outputs = stock("prelude", code)
    [host] = [json.loads(line[5:]) for line in outputs if line.startswith("HOST ")]
    blocks = [json.loads(line[6:]) for line in outputs if line.startswith("BLOCK ")]
    assert [b["label"] for b in blocks] == [*roots, "Quot"]
    env = kernel.Environment()
    directory.mkdir(exist_ok=True)
    for item in blocks:
        for raw in item.get("dependencies", ()):
            info = env.encode(raw)
            if info[0] in {"ci.recInfo", "ci.quotInfo"}:
                assert env.constants.get(info[1]) == info
            env.install(info)
        kernel.block(binary, program, host, env, item, directory)
    for line in outputs:
        if line.startswith("IMPORTED "):
            env.install(env.encode(json.loads(line[9:])))
    env.check_quotient(host)
    return env


def references(value):
    """The actual body references of an expression or a block."""
    work = [value]
    while work:
        item = work.pop()
        if not isinstance(item, list) or not item or not isinstance(item[0], str):
            continue
        if item[0] in ("e.const", "e.proj"):
            yield tuple(item[1][1])
        if item[0] not in ("name", "binder", "let"):
            work.extend(reversed(item[1:]))


def name_of(record):
    return tuple(record[1][1])


def local_declarations(items):
    """Identify generated declarations by their membership in the local environment."""
    local, constants = {}, {}
    for item in items:
        hints = {tuple(symbol[1]): hint for kind, symbol, hint in item["localHints"] if kind == "hint"}
        for tag, symbol, params, axioms in item["local"]:
            assert tag == "local"
            name = tuple(symbol[1])
            metadata = params, axioms, hints[name]
            assert local.setdefault(name, metadata) == metadata
        for info in item["dependencies"]:
            key = name_of(info)
            assert constants.setdefault(key, info) == info

    owned = {
        name_of(record)
        for item in items
        for record in (item["records"] if "records" in item else [item["record"]])
    }
    generated = {}
    for i, (n, (params, axioms, hints)) in enumerate(local.items()):
        if n in owned:
            continue
        generated[n] = {
            "label": f"aux{i}",
            "parameters": params,
            "record": constants[n],
            "axioms": axioms,
            "hints": hints,
        }
    return generated, owned | set(local)


def constant_references(term):
    """Names at actual kernel expression occurrences in an encoded call."""
    pending = [term]
    while pending:
        node = pending.pop()
        if not isinstance(node, tuple) or not node:
            continue
        if node[0] in ("e.const", "e.proj"):
            yield node[1]
        pending.extend(reversed(node[1:]))


def missing_references(env, query):
    """Return only references to as yet unread declarations."""
    return list(
        dict.fromkeys(
            env.names[n] for n in constant_references(query)
            if n in env.names and n not in env.constants
        )
    )


def fetch_imports(stock, env, local, names, tag):
    """Read exact stock records of names already cited by the active host."""
    permitted = set()
    for entry in env.constants.values():
        permitted.update(constant_references(entry[3]))
        if entry[0] in ("ci.defnInfo", "ci.thmInfo"):
            permitted.update(constant_references(entry[4]))
    for name in names:
        code = env.by_name.get(name)
        if name in local or code in env.constants or code not in permitted:
            raise ValueError(f"{name} is not an unread dependency of this host")
    script = (HERE / "lean_terms.lean").read_text()
    arguments = ", ".join(kernel.original_name(name) for name in names)
    script += f"\nopen Lean in\n#eval TransformReadback.KernelSource.imported [{arguments}]\n"
    results = stock(tag, script)
    records = [json.loads(line[9:]) for line in results if line.startswith("IMPORTED ")]
    if [name_of(entry) for entry in records] != names:
        raise ValueError("the stock input names changed")
    for entry in records:
        if entry[0] in ("ci.recInfo", "ci.quotInfo"):
            raise ComputationError("source", "pending", f"{name_of(entry)} needs its checked block")
    for entry in records:
        env.install(env.encode(entry))


def with_imports(stock, env, local, tag, check, hints=()):
    """Resume a sparse reading with the exact stock declarations it uses."""
    calls = []

    def extend(names):
        fetch_imports(stock, env, local, names, f"{tag}-import-{len(calls)}")
        calls.append(names)

    # A proposal records only which names were needed. The records
    # always come from stock, at their original structured names.
    for batch in hints:
        extend([tuple(name) for name in batch])
    while True:
        try:
            return check(), calls
        except ComputationError as reason:
            names = missing_references(env, getattr(reason, "unanswered", ()))
            if not names:
                raise
            # The next attempt constructs a fresh setting. A missing
            # input never stands for an absent declaration.
            extend(names)


def verify_sparse_lookup(binary, program, base, stock, directory):
    """Check a lookup used when reducing an imported cancellation proof."""
    from lean_typed_derivation import EMPTY, TypedDerivation

    script = (HERE / "lean_terms.lean").read_text()
    script += "\n#eval TransformReadback.KernelSource.before []\n"
    script += "#eval TransformReadback.KernelSource.imported [`Nat.add_right_cancel]\n"
    rows = stock("sparse-source", script)
    [host] = [json.loads(row[5:]) for row in rows if row.startswith("HOST ")]
    [owner] = [json.loads(row[9:]) for row in rows if row.startswith("IMPORTED ")]
    assert name_of(owner) == ("Nat", "add_right_cancel")
    env = deepcopy(base)
    env.check_quotient(host)
    env.install(env.encode(owner))
    name = "Nat", "add_left_cancel"
    code = env.by_name[name]
    env.constants = {c: record for c, record in env.constants.items() if c != code}
    initial = dict(env.constants)
    states = []
    x = "e.const", code, ("lvs.nil",)

    def check():
        states.append(program + "\n" + env.tables(host))
        run = TypedDerivation(binary, states[-1], kernel.HOST[2], kernel.count(0), 32, 500_000)
        return run, run.synthesis(EMPTY, x, x)

    (run, proof), calls = with_imports(stock, env, set(), "sparse", check)
    assert calls == [[name]] and len(states) == 2
    assert len(env.constants) == len(initial) + 1 and initial.items() <= env.constants.items()
    assert proof.term[5] == env.constants[code][3]
    run.graph.submit(binary, states[1], directory / "demand.receipt", proof, 500_000)
    run.graph.submit(binary, states[0], directory / "demand.refused", proof, 500_000, change=proof.term)


def certified_operations(stock, binary, program, env, directory, families):
    """Check all premises at the immutable prelude before checking a chapter."""
    from check_typed_calls import arithmetic

    directory.mkdir(parents=True, exist_ok=True)
    families.report(directory)
    declared = families.declarations
    code = "\n".join(
        [
            (HERE / "lean_terms.lean").read_text(),
            "#eval TransformReadback.KernelSource.before []",
            *(f"#eval TransformReadback.KernelSource.emit `{label} false" for label in declared),
        ]
    )
    outputs = stock("arithmetic-prelude", code)
    [host] = [json.loads(line[5:]) for line in outputs if line.startswith("HOST ")]
    items = [json.loads(line[5:]) for line in outputs if line.startswith("DECL ")]
    assert [item["label"] for item in items] == declared
    owned = {name_of(item["record"]) for item in items}
    for item in items:
        assert not item["local"] and not item["axioms"]
        for raw in item["dependencies"]:
            dep = env.encode(raw)
            if name_of(raw) in owned or dep[0] in {"ci.recInfo", "ci.quotInfo"}:
                assert env.constants.get(dep[1]) == dep
            env.install(dep)
        # Stock constants supply the surrounding prelude. Each operation's
        # own definition must be admitted before it can support a recurrence.
        ci = env.encode(item["record"])
        declaration = kernel.submitted(ci)
        state = program + "\n" + env.tables(host, [ci[1]])
        label = item["label"]
        (directory / (label + ".environment.tcalc")).write_text(state)
        kernel.record_proof(
            binary, state, directory, label, "Bool", kernel.check_declaration(declaration), kernel.truth(True)
        )
        kernel.publish(binary, state, env, directory, label, declaration, [ci])
        print(label, "admitted with arithmetic disabled", flush=True)
    source = directory / "prelude.tcalc"
    source.write_text(program + "\n" + env.tables(host))
    return arithmetic(
        binary, program, source, directory / "steps", directory, 4000000000, families, env.by_name
    )


def digest(path):
    fingerprint = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            fingerprint.update(chunk)
    return fingerprint.hexdigest()


def readback_times(lines, labels):
    """Match the stock checker's clock samples by declaration, including generated helpers."""
    times = {}
    for line in lines:
        if result := re.fullmatch(r"READBACK_NS (.+) ([0-9]+)", line):
            label = result[1]
            if label in times:
                raise ValueError(f"repeated stock check for {label}")
            times[label] = int(result[2])
    if set(times) != set(labels):
        raise ValueError(f"unmatched stock checks: {sorted(set(times) ^ set(labels))}")
    return times


def check_chapter(
    binary, program, base, stock, path, work, search_budget, fuel, operations, typed=False, proposals=None
):
    """Each authored root includes its local helper obligations.

    An optional proposal directory has one numbered subdirectory per
    chapter. A name-codes.json there can permute the chapter's binary
    name codes. A label's .typed.receipt or .typed.proposal supplies a
    candidate for replay. Its .comparisons directory and .typed.calls
    database can guide search when no whole proof is available.
    """
    number = path.name[:2]
    directory = work / number
    directory.mkdir(exist_ok=True)
    code, entries = source(path)
    source_start = perf_counter_ns()
    host, items = exported(stock("chapter-" + number, code), entries)
    source_ns = perf_counter_ns() - source_start
    env = deepcopy(base)
    generated, local = local_declarations(items)
    failed, active, replies = {}, set(), []
    routes = {}
    hint = {}
    alignment = None
    if proposals:
        # A proposed proof can use different binary indices. Only the
        # indices move. Every declaration still comes from this chapter.
        order = proposals / number / "name-codes.json"
        if order.is_file():
            index = json.loads(order.read_text())
            env.relabel(index)
            record = directory / "name-codes.json"
            if order.resolve() != record.resolve():
                record.write_text(json.dumps(index, indent=2) + "\n")
            alignment = digest(record)
        prior = proposals / number / "claims.json"
        if prior.is_file():
            for record in json.loads(prior.read_text()):
                for key, route in record.get("derivations", {}).items():
                    if route.get("checked") and route.get("imports"):
                        hint[key] = route["sha256"], route["imports"]

    def algorithm(state, label, decl):
        call = kernel.check_declaration(decl, fuel, operations)
        (directory / (label + ".goal")).write_text(render(call) + "\n")
        value, proof = computed(binary, state, "Bool", render(call), 1000000000, search_budget=search_budget)
        receipt = f'(prove "Bool" {render(call)} ~> {value} {proof})'
        (directory / (label + ".receipt")).write_text(receipt + "\n")
        if value == render(kernel.truth(False)):
            diagnostic = (
                "decl.diagnose",
                *kernel.MODE,
                *kernel.HOST[:2],
                operations,
                kernel.number(fuel),
                decl,
            )
            try:
                reason, evidence = computed(
                    binary, state, "Diagnosis", render(diagnostic), 1000000000, search_budget=search_budget
                )
            except ComputationError as error:
                if error.stage != "proposal":
                    raise
                raise ComputationError(
                    "diagnosis", error.verdict, f"decl.check returned false, diagnosis pending: {error}"
                ) from error
            (directory / (label + ".reason.receipt")).write_text(
                f'(prove "Diagnosis" {render(diagnostic)} ~> {reason} {evidence})\n'
            )
            raise ComputationError("kernel", reason, f"stock accepted, diagnostic {reason}")
        assert value == render(kernel.truth(True))
        return receipt

    def admission(state, label, decl):
        if proposals:
            target = directory / (label + ".typed.receipt")
            file = proposals / number / target.name
            if not file.is_file():
                file = file.with_suffix(".proposal")
            if file.is_file():
                from lean_typed_derivation import replay_typed

                receipt = replay_typed(binary, state, decl, operations, file, directory=directory)
                routes[label] = {"admission": "judge.safe", "supplied": True}
                if file.resolve() != target.resolve():
                    target.write_text(receipt)
                return receipt
        try:
            return algorithm(state, label, decl)
        except ComputationError as error:
            exhausted = error.stage == "kernel" and error.verdict.endswith('Out")')
            missing = error.stage == "proposal" and error.verdict == "incomplete"
            if not typed or not (exhausted or missing):
                raise
            routes[label] = {
                "bounded": str(error), "boundedStage": error.stage, "boundedVerdict": error.verdict,
                "admission": "pending",
            }
        from lean_typed_derivation import typed_receipt

        print(number, label, "trying a typed derivation", routes[label]["bounded"], flush=True)
        comparisons = calls = None
        if proposals:
            calls = proposals / number / (label + ".typed.calls")
            suggested = proposals / number / (label + ".comparisons")
            if suggested.is_dir():
                comparisons = suggested
                routes[label]["comparisonProposals"] = {
                    file.name: digest(file) for file in sorted(comparisons.glob("*.receipt"))
                }
        receipt = typed_receipt(
            binary, state, decl, operations, fuel, search_budget, directory / (label + ".typed.receipt"),
            comparisons=comparisons, calls=calls,
        )
        routes[label]["admission"] = "judge.safe"
        return receipt

    def apply(item):
        nonlocal env
        label = item["label"]
        if label in failed:
            raise ComputationError("dependency", "pending", f"{label} pending: {failed[label]}")
        if label in active:
            raise ValueError(f"cyclic requests for {label}")
        active.add(label)
        started = perf_counter_ns()
        try:
            if "records" in item:
                candidate = deepcopy(env)
                receipt = kernel.block(binary, program, host, candidate, item, directory)
                returned = kernel.readback(candidate, item, receipt, timed=True)
                env = candidate
                routes[label] = {"admission": "inductive block"}
            else:
                # The first visit determines the check order. A projection
                # also needs declarations used inside its subject.
                for dep in dict.fromkeys(references(item["record"])):
                    if dep not in local:
                        continue
                    if dep in generated and env.by_name.get(dep) not in env.constants:
                        apply(generated[dep])
                    if env.by_name.get(dep) not in env.constants:
                        raise ComputationError("dependency", "pending", f"missing prior declaration {dep}")
                ci = env.encode(item["record"])
                decl = kernel.submitted(ci)
                def check():
                    state = program + "\n" + env.tables(host, [ci[1]])
                    (directory / (label + ".environment.tcalc")).write_text(state)
                    return state, admission(state, label, decl)

                imports = ()
                if label in hint:
                    target = proposals / number / (label + ".typed.receipt")
                    if not target.is_file():
                        target = target.with_suffix(".proposal")
                    if target.is_file() and digest(target) == hint[label][0]:
                        imports = hint[label][1]
                (state, receipt), calls = with_imports(
                    stock, env, local, f"{number}-{label}", check, imports
                )
                routes.setdefault(label, {"admission": "decl.check"})
                if calls:
                    routes[label]["imports"] = calls
                returned = kernel.readback(env, item, receipt, timed=True)
                kernel.publish(
                    binary, state, env, directory, label, decl, [ci], search_budget=search_budget
                )
            # Retain the checked declaration in Lean syntax. The full
            # receipt remains on disk and need not live for a chapter.
            route = routes[label]
            filename = label + (".typed.receipt" if route["admission"] == "judge.safe" else ".receipt")
            result = directory / filename
            route.update(
                checked=True, stage="replay", verdict="checked",
                receipt=filename, receiptBytes=result.stat().st_size, sha256=digest(result),
            )
            replies.append((label, returned))
        except (RuntimeError, ValueError) as error:
            failed[label] = str(error)[:320]
            route = routes.setdefault(label, {"admission": "pending"})
            route.update(
                checked=False, reason=failed[label],
                stage=getattr(error, "stage", "adapter"),
                verdict=getattr(error, "verdict", type(error).__name__),
            )
            if isinstance(error, ComputationError) and error.request:
                (directory / (label + ".unverified")).write_text(error.request + "\n")
                error.request = None
            raise
        finally:
            if label in routes:
                routes[label]["inclusiveNs"] = perf_counter_ns() - started
            active.remove(label)

    rows = []
    for entry, item in zip(entries, items, strict=True):
        before = set(routes)
        started = perf_counter_ns()
        try:
            for dep in item["dependencies"]:
                if name_of(dep) in local:
                    continue
                ci = env.encode(dep)
                if ci[0] in {"ci.recInfo", "ci.quotInfo"} and env.constants.get(ci[1]) != ci:
                    raise ValueError(f"uninterpreted stock eliminator {name_of(dep)}")
                env.install(ci)
            apply(item)
            status, reason, stage, observed = "verified", "", "replay", "checked"
        except ComputationError as error:
            reason, stage, observed = str(error), error.stage, error.verdict
            if stage == "kernel" and not observed.endswith('Out")'):
                status = "disagreed"
            elif stage == "replay" and observed == "invalid-witness":
                status = "invalid"
            else:
                status = "pending"
        except (RuntimeError, ValueError) as error:
            status, reason = "unresolved", str(error).replace("\n", " ")[:320]
            stage, observed = "adapter", type(error).__name__
        elapsed = perf_counter_ns() - started
        print(number, entry.name, status, reason, f"{elapsed / 1e9:.3f}s", flush=True)
        rows.append(
            {
                "chapter": number,
                "line": entry.number,
                "inclusiveNs": elapsed,
                "kind": entry.kind,
                "name": entry.name,
                "status": status,
                "reason": reason,
                "stage": stage,
                "verdict": observed,
                "derivations": {name: route for name, route in routes.items() if name not in before},
                "searchBudget": search_budget,
                "fuel": fuel,
                "operations": operations if entry.kind not in BLOCK else kernel.HOST[2],
            }
        )
        (directory / "claims.json").write_text(json.dumps(rows, indent=2) + "\n")
    answer = kernel.RETURN + "".join(code for _, code in replies)
    stock_start = perf_counter_ns()
    returned = stock("returned-" + number, answer)
    stock_ns = perf_counter_ns() - stock_start
    times = readback_times(returned, [label for label, _ in replies])
    summary = {
        "chapter": number, "sourceSha256": digest(path), "sourceCheckNs": source_ns,
        "readbackProcessNs": stock_ns,
    }
    if alignment is not None:
        summary["nameCodesSha256"] = alignment
    (directory / "chapter.json").write_text(json.dumps(summary, indent=2) + "\n")
    for result in rows:
        for label, route in result["derivations"].items():
            if route["checked"]:
                route["stockNs"] = times[label]
        if result["status"] == "verified":
            name = result["name"]
            if f"RETURNED {name}" not in returned:
                raise ValueError(f"no stock readback for {name}")
            result["status"] = "returned"
            result["stage"] = "readback"
    (directory / "claims.json").write_text(json.dumps(rows, indent=2) + "\n")
    return rows


def chapter_files(course, chapters):
    """Keep the caller's order when several chapters share the same prelude."""
    paths = sorted(course.glob("[01][0-9]_*.lean"))
    assert [p.name[:2] for p in paths] == [f"{i:02}" for i in range(1, 17)]
    if not chapters:
        return paths
    by_number = {p.name[:2]: p for p in paths}
    return [by_number[n] for n in dict.fromkeys(chapters)]


def run(
    binary,
    module,
    course,
    stock,
    work,
    search_budget,
    chapters,
    fuel,
    certificates,
    typed=False,
    requested=None,
    proposals=None,
):
    work.mkdir(parents=True, exist_ok=True)
    original = compile_source(binary, module, work)
    program = original
    if certificates or typed or proposals:
        program = compile_source(binary, module.parent.parent / "examples/CheckedCalls.module", work)
        imported = iter(program.splitlines())
        assert all(line in imported for line in original.splitlines() if line)
    manifest = {
        "cettaSha256": digest(binary), "programSha256": hashlib.sha256(program.encode()).hexdigest(),
        "chapters": chapters, "fuel": fuel, "searchBudget": search_budget,
        "typed": typed, "requestedOperations": requested,
    }
    (work / "run.json").write_text(json.dumps(manifest, indent=2) + "\n")
    base = prelude(stock, binary, program, work / "prelude")
    operations = kernel.HOST[2]
    if certificates:
        from lean_literal_claims import LiteralFamilies

        families = LiteralFamilies(module, requested)
        operations = certified_operations(stock, binary, program, base, certificates, families)
    ledger = []
    for chapter in chapter_files(course, chapters):
        rows = check_chapter(
            binary, program, base, stock, chapter, work, search_budget, fuel, operations, typed, proposals
        )
        ledger.extend(rows)
        (work / "claims.json").write_text(json.dumps(ledger, indent=2) + "\n")
    count = sum(r["status"] == "returned" for r in ledger)
    print(f"Lean curriculum returned {count}/{len(ledger)} source declarations")
    if count != len(ledger):
        raise SystemExit(1)
