#!/usr/bin/env python3
"""Read Megalodon's exported proof terms into the ordinary authored Transform rules."""

import argparse
import json
from pathlib import Path
import re
import runpy
import subprocess
import time

from guest_derivations import compile_source, display, execute, observe, premise_inputs, render


ROOT = Path(__file__).resolve().parents[2]
parse = runpy.run_path(str(ROOT / "tests/megalodon/compare_gslt_reader.py"))["parse_sexprs"]
DOCUMENTS = (
    "examples/tcalc_hotg_checked_source.mg",
    "tests/megalodon/verdict/checked-identity.mg",
    "tests/megalodon/verdict/transitive.mg",
    "tests/megalodon/verdict/budget.mg",
    "tests/megalodon/elab/sections_ok.mg",
    "tests/megalodon/elab/binders_ok.mg",
    "tests/megalodon/elab/tac_basic_ok.mg",
    "tests/megalodon/elab/tac_type_megaauto_ok.mg",
)

# The two elaboration exercises contain deliberate holes. They also stop
# before their last source declarations. Check each stock diagnostic.
REFUSALS = {
    "sections_ok.mg": ("no poly in pfg", "Type Error found set expected (set -> set)"),
    "binders_ok.mg": ("Type Error found prop expected set",) * 2,
}


def read(text):
    def value(x):
        if isinstance(x, list):
            return tuple(value(a) for a in x)
        return json.loads(x) if x.startswith('"') or x.isdecimal() else x

    return list(map(value, parse(text)))


def nat(n):
    v = ("nat.z",)
    for _ in range(n):
        v = ("nat.s", v)
    return v


def name(n):
    v = ("nm.nil",)
    while n:
        v = ("nm.i" if n % 2 else "nm.o", v)
        n //= 2
    return v


def wrap(head, count, value):
    for _ in range(count):
        value = (head, value)
    return value


HEADS = {
    "PROP": "Tp.prop",
    "TPVAR": "Tp.var",
    "AR": "Tp.arr",
    "DB": "Tm.db",
    "TMH": "Tm.named",
    "PRIM": "Tm.prim",
    "AP": "Tm.app",
    "LAM": "Tm.lam",
    "IMP": "Tm.imp",
    "ALL": "Tm.all",
    "TPAP": "Tm.typeApp",
    "HYP": "Pf.hyp",
    "KNOWN": "Pf.known",
    "PTMAP": "Pf.termApp",
    "PPFAP": "Pf.proofApp",
    "PLAM": "Pf.proofLam",
    "TLAM": "Pf.termLam",
    "PTPAP": "Pf.typeApp",
}
BACK = {value: key for key, value in HEADS.items()}


def dependencies(term):
    if term[0] in ("TMH", "KNOWN", "PRIM"):
        yield term
    for part in term[1:]:
        if isinstance(part, tuple):
            yield from dependencies(part)


def term(t, names):
    if isinstance(t, int):
        return nat(t)
    h, *args = t
    if h == "SET":
        return ("Tp.base", nat(0))
    if h in ("TMH", "KNOWN"):
        return (HEADS[h], names[args[0]])
    return (HEADS[h], *(term(x, names) for x in args))


def decode(t, ids):
    h, *args = t
    if h == "Tp.base" and args == [nat(0)]:
        return ("SET",)
    if h == "nat.z":
        return 0
    if h == "nat.s":
        return 1 + decode(args[0], ids)
    if h in ("Tm.named", "Pf.known"):
        return (BACK[h], ids[args[0]])
    return (BACK[h], *(decode(x, ids) for x in args))


def request(claim, proof, declarations):
    """The finite transitive support, retaining the two namespaces."""
    pending = list(dependencies(claim))
    if proof:
        pending.extend(dependencies(proof))
    order, selected = [], set()
    while pending:
        key = pending.pop()
        if key[0] == "PRIM":
            key = "TMH", declarations[key][3]
        if key in selected:
            continue
        selected.add(key)
        order.append(key)
        item = declarations[key]
        for field in item[3:]:
            if isinstance(field, tuple):
                pending.extend(dependencies(field))
    names = {}
    for _, symbol in order:
        names.setdefault(symbol, name(len(names)))
    primitives = {}
    items = ("ds.nil",)
    for key in reversed(order):
        d = declarations[key]
        kind, symbol = d[0], names[key[1]]
        if kind == "PRIM":
            primitives[d[1]] = term(d[4], names)
            entry = "d.def", symbol, primitives[d[1]], ("Tm.prim", nat(d[1]))
        elif kind == "PARAM":
            entry = "d.param", symbol, wrap("Tp.all", d[3], term(d[4], names))
        elif kind == "DEF":
            entry = (
                "d.def",
                symbol,
                wrap("Tp.all", d[3], term(d[4], names)),
                wrap("Tm.typeLam", d[3], term(d[5], names)),
            )
        elif kind == "AXIOM":
            entry = "d.axiom", symbol, wrap("Tm.typeAll", d[3], term(d[4], names))
        elif kind == "THM":
            entry = "d.thm", symbol, wrap("Tm.typeAll", d[4], term(d[5], names))
        else:
            raise ValueError(f"unknown declaration {kind}")
        items = "ds.cons", entry, items
    ps = ("prims.nil",)
    for idx in reversed(range(max(primitives, default=-1) + 1)):
        p = ("prim.some", primitives[idx]) if idx in primitives else ("prim.none",)
        ps = "prims.cons", p, ps
    theory = "thy", ps, ("names.nil",), items, ("ss.nil",)
    if proof is None:
        return theory, term(claim, names)
    code = "thm.check", theory, term(claim, names), term(proof, names)
    return code, {v: k for k, v in names.items()}


def exports(stock, exporter, source, imports):
    refusal = REFUSALS.get(source.name)

    def report(tool, index):
        run = subprocess.run([tool, "-sexprinfo", *imports, source], capture_output=True, text=True)
        lines = run.stdout.splitlines()
        if refusal:
            assert run.returncode == 1 and lines[-1].endswith(refusal[index]), (tool, lines[-1:])
            print(source.name, lines.pop())
        elif run.returncode:
            raise ValueError(f"{source.name} failed: {run.stdout[-260:]} {run.stderr[-260:]}")
        return lines

    original, events = report(stock, 0), report(exporter, 1)
    declarations = [line for line in events if not line.startswith("(PROOF ")]
    if refusal and refusal[0] != refusal[1]:
        # A polymorphic conjecture is exported only by the extended reader.
        assert declarations[len(original)].startswith('(THM "imgeq" ')
        declarations = declarations[: len(original)]
    if original != declarations:
        raise ValueError(f"the stock declarations or proof dependencies changed for {source.name}")
    return read("\n".join(s for s in events if not re.match(r"^Line \d+ Char \d+: Use \?", s)))


def claims(events, verify_alias=None, conjecture=None):
    declarations, labels = {}, {}
    pending = None
    for event in events:
        k = event[0]
        if k == "PRIM":
            declarations["TMH", event[3]] = event
            labels["TMH", event[3]] = event[2]
            declarations["PRIM", event[1]] = event
            labels["PRIM", event[1]] = event[2]
        elif k in ("DEF", "PARAM", "AXIOM"):
            kind = "KNOWN" if k == "AXIOM" else "TMH"
            key = kind, event[2]
            if k == "DEF" and key in set(dependencies(event[5])):
                # The stock exporter gives an eta-expanded alias the
                # content identifier of the earlier name. Keep the existing
                # declaration only after the emitted body normalizes to it.
                prior = declarations.get(key)
                if not prior or prior[0] not in ("PARAM", "DEF", "PRIM"):
                    raise ValueError(f"{event[1]} has no matching earlier declaration")
                prior_type = (0, prior[4]) if prior[0] == "PRIM" else prior[3:5]
                if prior_type != event[3:5]:
                    raise ValueError(f"alias {event[1]} changed type")
                if verify_alias:
                    verify_alias(event)
                continue
            declarations[kind, event[2]] = event
            labels[kind, event[2]] = event[1]
        elif k == "THM" and pending is None:
            pending = event
        elif k == "QEDWITHADMITS" and pending and len(pending) == 7:
            # Its statement may be formed, but it does not supply a proof.
            if conjecture:
                conjecture(pending, declarations)
            pending = None
        elif k == "PROOF" and pending and event[1] == pending[1] and len(pending) == 7 and pending[4] == 0:
            pending = (*pending, event[2])
        elif k == "QED" and pending and len(pending) == 8:
            yield pending[1], pending[5], pending[7], labels, declarations
            declarations.setdefault(("KNOWN", pending[2]), pending)
            labels.setdefault(("KNOWN", pending[2]), pending[1])
            pending = None
        elif k not in ("DELTA", "USESKNOWN"):
            raise ValueError(f"unsupported proof event {event[:2]}")
    if pending:
        raise ValueError("unclosed theorem")


def written(t, labels, terms=(), hypotheses=()):
    h, *pieces = t
    if h in ("PROP", "SET"):
        return h.lower()
    if h == "DB":
        return terms[pieces[0]]
    if h == "HYP":
        return hypotheses[pieces[0]]
    if h in ("TMH", "KNOWN", "PRIM"):
        return labels[t]
    if h in ("AR", "IMP", "AP", "PTMAP", "PPFAP", "TPAP", "PTPAP"):
        op = " -> " if h in ("AR", "IMP") else " "
        return "(" + op.join(written(x, labels, terms, hypotheses) for x in pieces) + ")"
    if h in ("ALL", "LAM", "TLAM", "PLAM"):
        hyp = h == "PLAM"
        variable = f"hp{len(hypotheses)}" if hyp else f"vr{len(terms)}"
        annotation = written(pieces[0], labels, terms, hypotheses)
        body = written(
            pieces[1],
            labels,
            terms if hyp else (variable, *terms),
            (variable, *hypotheses) if hyp else hypotheses,
        )
        prefix, sep = ("forall", ", ") if h == "ALL" else ("fun", " => ")
        return f"({prefix} {variable} : {annotation}{sep}{body})"
    raise ValueError(f"unsupported proof head {h}")


def returned_term(witness, original, ids):
    # The protection premise cites the exact proof operand.
    [argument] = next(premise_inputs(witness, "Bool", "pf.prot"))
    payload = display(argument)
    if payload != render(original):
        raise ValueError("missing or changed proof argument")
    [result] = read(payload)
    return decode(result, ids)


def explicit_support(stock, exporter, source, imports, work):
    """Some tactic elaborations cite an earlier theorem by content identifier.

    Recover its body from the introductory chapter. Stock checks the extra
    declarations together with the original file, and Transform must derive
    their proofs before they can be used as lemmas.
    """
    events = exports(stock, exporter, source, imports)
    declared = {e[2] for e in events if e[0] in ("AXIOM", "THM")}
    missing = {
        key
        for e in events
        if e[0] == "PROOF"
        for kind, key in dependencies(e[2])
        if kind == "KNOWN" and key not in declared
    }
    text = source.read_text()
    if not missing:
        return events, text, 0
    basics = exports(stock, exporter, source.with_name("01_basics.mg"), [])
    identifiers = {e[1]: e[2] for e in basics if e[0] == "THM"}
    extra = []
    for label, claim, proof, labels, _ in claims(basics):
        digest = identifiers[label]
        if digest in missing:
            missing.remove(digest)
            extra.append(
                f"Theorem imported{label} : {written(claim, labels)}.\n"
                f"exact {written(proof, labels)}.\nQed.\n"
            )
    if missing:
        raise ValueError(f"{source.name} missing named proof bodies {sorted(missing)}")
    start = text.index("Theorem ")
    expanded = work / ("expanded_" + source.name)
    text = text[:start] + "".join(extra) + text[start:]
    expanded.write_text(text)
    combined = exports(stock, exporter, expanded, imports)

    def proofs(items):
        return [(n, a, b) for n, a, b, _, _ in claims(items)]

    if proofs(combined)[len(extra) :] != proofs(events):
        raise ValueError("adding support changed the original proofs")
    return combined, text, len(extra)


def radix(kind, entries, absent):
    """The authored kernel uses the same labelled bit paths for names and sets."""
    if not entries:
        return (kind + ".nil",)
    here = absent
    children = {"nm.o": {}, "nm.i": {}}
    for path, entry in entries.items():
        if path == ("nm.nil",):
            here = entry
        else:
            children[path[0]][path[1]] = entry
    return (kind + ".node", *here, *(radix(kind, x, absent) for x in children.values()))


def support_requests(events):
    """Read the actual stock effect of each proof, keeping theorem and proof ids separate."""
    origins = {}
    uses = set()
    for entry in events:
        if entry[0] == "AXIOM":
            origins[entry[2]] = {entry[2]}
        elif entry[0] == "THM":
            label, key = entry[1:3]
            uses = set()
        elif entry[0] == "USESKNOWN":
            uses.add(entry[1])
        elif entry[0] == "PROOF":
            if label != entry[1] or uses != {x for tag, x in dependencies(entry[2]) if tag == "KNOWN"}:
                raise ValueError(f"{label} changed the known facts of its stock proof")
            support = set().union(*(origins[k] for k in uses))
            yield label, support, origins
            origins.setdefault(key, support)


def check_support(binary, program, code, identifiers, origins, expected, budget, discover):
    """Recheck the transitive grants of exactly the proof accepted by thm.check."""
    names = {identity: symbol for symbol, identity in identifiers.items()}

    def deps(items):
        values = {names[k]: (("bool.t",),) for k in items}
        return "deps", radix("ns", values, (("bool.f",),)), ("ns.nil",)

    context = {}
    declarations = code[1][3]
    while declarations[0] == "ds.cons":
        _, entry, declarations = declarations
        if entry[0] in ("d.axiom", "d.thm"):
            _, symbol, proposition = entry
            auth = ("ka.axiom",) if entry[0] == "d.axiom" else ("ka.thm",)
            context[symbol] = ("ke.known", proposition), auth, deps(origins[identifiers[symbol]])
    empty = ("ke.absent",), ("ka.thm",), deps(())
    table = radix("kt", context, empty)
    question = render(("pf.deps", table, code[3]))
    grants = render(deps(expected))
    witness = observe(binary, program, "Deps", question, grants, budget, suggest=not discover)
    if expected:
        forged = f'(prove "Deps" {question} ~> {render(deps(()))} {witness})'
        [status] = execute(binary, program, forged, budget)
        assert status.startswith("(proof invalid-witness "), status[:100]
    return len(expected)


def check_source(binary, program, source, stock, exporter, egal, work, budget, discover):
    pre = source.with_suffix(".mg.pre")
    imports = ["-I", egal / pre.read_text().splitlines()[0].strip()] if pre.exists() else []
    events, text, extra = explicit_support(stock, exporter, source, imports, work)
    expected = []
    holes = []
    supports = support_requests(events)

    def alias(entry):
        body = wrap("Tm.typeLam", entry[3], term(entry[5], {entry[2]: name(0)}))
        observe(
            binary,
            program,
            "Tm",
            render(("tm.nf", body)),
            render(("Tm.named", name(0))),
            budget,
            suggest=not discover,
        )

    def conjecture(statement, declarations):
        state, body = request(statement[5], None, declarations)
        claim = wrap("Tm.typeAll", statement[4], body)
        question = render(("thy.conjecture", state, claim))
        observe(binary, program, "Yes", question, '("yes")', budget, suggest=not discover)
        holes.append(statement[1])
        print(source.stem, statement[1], "conjecture only", flush=True)

    for label, claim, proof, labels, declarations in claims(
        events, verify_alias=alias, conjecture=conjecture
    ):
        code, ids = request(claim, proof, declarations)
        start = time.monotonic()
        suggest = not discover and (bool(ids) or source.name != "01_basics.mg")
        mode = "with call proposals" if suggest else "ordinary search"
        print(source.stem, label, len(ids), "names,", mode, flush=True)
        witness = observe(binary, program, "Yes", render(code), '("yes")', budget, suggest=suggest)
        if not expected:
            changed = (*code[:3], ("Pf.hyp", nat(0)))
            altered = f'(prove "Yes" {render(changed)} ~> ("yes") {witness})'
            [status] = execute(binary, program, altered, budget)
            assert status.startswith("(proof invalid-witness "), status[:100]
        actual = returned_term(witness, code[3], ids)
        if actual != proof:
            raise ValueError(f"readback changed {label}")
        proof_name, grants, origins = next(supports)
        assert proof_name == label
        count = check_support(binary, program, code, ids, origins, grants, budget, discover)
        print(f"  checked {count} transitive axioms and 0 holes", flush=True)
        proof_text = written(actual, labels)
        pattern = r"(^Theorem " + re.escape(label) + r"\b[^\n]*\n).*?^Qed\."
        text, changes = re.subn(
            pattern, lambda m: m[1] + "exact " + proof_text + ".\nQed.", text, count=1, flags=re.M | re.S
        )
        if changes != 1:
            raise ValueError(f"cannot locate proof of {label}")
        expected.append((label, claim, actual))
        print(f"  checked, {len(witness)} bytes in {time.monotonic() - start:.2f}s", flush=True)
    file = work / source.name
    assert next(supports, None) is None
    file.write_text(text)
    observed = exports(stock, exporter, file, imports)
    for (returned, a, b, _, declarations), (label, claim, proof) in zip(
        claims(observed), expected, strict=True
    ):
        if (returned, a) != (label, claim):
            raise ValueError(f"{label} changed its statement")
        if b != proof:
            # A tactic can emit a primitive directly. At the source its only
            # spelling is the declared name. Check this form again too.
            def spell(t):
                if not isinstance(t, tuple):
                    return t
                if t[0] == "PRIM":
                    return ("TMH", declarations[t][3])
                return tuple(map(spell, t))

            if spell(proof) != b:
                raise ValueError(f"{label} changed its proof")
            code, _ = request(a, b, declarations)
            observe(binary, program, "Yes", render(code), '("yes")', budget, suggest=not discover)
            print(source.stem, label, "returned primitive names checked again")
    return len(expected) - extra, len(holes)


def compare_reader(reader, exporter, files):
    """Compare every declaration, dependency and closure in the observed source prefix."""
    proofs = conjectures = 0
    for source in files:
        received = subprocess.run([reader, source], capture_output=True, text=True)
        expected = subprocess.run([exporter, "-sexprinfo", source], capture_output=True, text=True)
        status = int(source.name in REFUSALS)
        assert received.returncode == expected.returncode == status
        rows = [s for s in received.stdout.splitlines() if s.startswith("(")]
        exported = [s for s in expected.stdout.splitlines() if s.startswith("(")]
        if rows != exported:
            raise ValueError(f"{source.name} reader changed a declaration or proof event")
        proofs += rows.count("(QED)")
        assert rows.count("(QED)") == sum(s.startswith("(PROOF ") for s in rows)
        conjectures += sum(s.startswith("(QEDWITHADMITS") for s in rows)
    print("Source reader agreed on", proofs, "proof closures and", conjectures, "conjectures.")
    return proofs, conjectures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--stock", type=Path)
    parser.add_argument("--exporter", type=Path)
    parser.add_argument("--reader", type=Path, help="also compare declarations with mg-sexprinfo")
    parser.add_argument("--chapter", type=str, default="*")
    parser.add_argument("--documents", action="store_true", help="only inspect the eight benchmark documents")
    parser.add_argument("--discover", action="store_true", help="use ordinary search for every witness")
    parser.add_argument("--budget", type=int, default=4000000000)
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    binary, module = args.cetta.resolve(strict=True), args.module.resolve(strict=True)
    project = module.parents[3]
    stock = (args.stock or project.parent / "repos/megalodon-1.13/bin/megalodon").resolve()
    exporter = (args.exporter or project / "megalodon/bin/megalodon").resolve()
    course = project / "MettaKernel/Curriculum/Megalodon"
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    if not (stock.is_file() and exporter.is_file() and course.is_dir()):
        print("SKIP stock Megalodon, missing checker, proof exporter or curriculum")
        if args.require_complete:
            raise SystemExit(1)
        return
    program = compile_source(binary, module, work)

    def count(sources):
        results = [
            check_source(
                binary,
                program,
                file,
                stock,
                exporter,
                stock.parents[1] / "examples/egal",
                work,
                args.budget,
                args.discover,
            )
            for file in sources
        ]
        return tuple(map(sum, zip(*results, strict=True)))

    if not args.documents:
        sources = sorted(course.glob(f"0{args.chapter}*.mg"))
        if not sources:
            raise ValueError("missing Megalodon source chapters")
        total, holes = count(sources)
        assert not holes
        if args.chapter == "*":
            assert (len(sources), total) == (7, 44)
        print(f"{total} stock proofs checked, replayed and returned across {len(sources)} chapters.")
    if args.documents or args.chapter == "*":
        files = [ROOT / file for file in DOCUMENTS]
        total, holes = count(files)
        assert (total, holes) == (51, 14), (total, holes)
        reader = args.reader or ROOT / "runtime/megalodon/mg-sexprinfo"
        if args.reader or reader.is_file():
            assert compare_reader(reader, exporter, files) == (total, holes)
        else:
            print("SKIP extra source reader comparison, missing mg-sexprinfo.")
        print(
            "Eight documents, 51 returned proofs, 14 conjectures (13 shared by stock), two source refusals."
        )


if __name__ == "__main__":
    main()
