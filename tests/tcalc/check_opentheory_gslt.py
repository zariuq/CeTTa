#!/usr/bin/env python3
"""Replay stock OpenTheory inferences with the authored higher-order judgment rules."""

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from guest_derivations import compile_source, execute
from opentheory_article import Article, compare
from opentheory_derivation import Derivation, premises, schema, signature


HERE = Path(__file__).parent.resolve()


def articles(root):
    """Expand each imported theory once, in the order of its package blocks."""
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        directory = root / name
        declaration = (directory / (name + ".thy")).read_text()
        for block in re.findall(r"^[\w-]+\s*\{(.*?)^\}", declaration, re.M | re.S):
            package = re.search(r"^\s*package:\s*([\w-]+)-[\d.]+\s*$", block, re.M)
            article = re.search(r'^\s*article:\s*"([^"]+)"\s*$', block, re.M)
            if package:
                yield from visit(package[1])
            if article:
                yield directory / article[1]

    return list(visit("base"))


def reader(root):
    source = (root / "Makefile").read_text().split("SRC = ", 1)[1].split("src/Article.sml", 1)[0]
    files = [
        "src/Random.sig",
        "src/Random.sml",
        "src/Portable.sig",
        "src/PortablePolyml.sml",
        *re.findall(r"src/[\w]+\.(?:sig|sml)", source),
        "src/Article.sml",
    ]
    return subprocess.run(
        [root / "scripts/mlpp", "-c", "polyml", *files], cwd=root, check=True, capture_output=True, text=True
    ).stdout


def record(source):
    def insert(text, marker, replacement):
        if text.count(marker) != 1:
            raise ValueError(f"OpenTheory reader changed near {marker[:48]}")
        return text.replace(marker, replacement)

    ordered = "structure ThmOrdered ="
    source = insert(source, ordered, (HERE / "opentheory_terms.sml").read_text() + "\n" + ordered)
    hit = "SOME x => x\n              | NONE => Object.mkAxiom {savable = savable} objH objC seq"
    source = insert(
        source,
        hit,
        'SOME x => (ProofRecord.line "Import" (Thm.address (Object.destThm x) :: '
        "ProofRecord.sequent seq); x)\n"
        "              | NONE => Object.mkAxiom {savable = savable} objH objC seq",
    )
    export = "val export = ObjectExport.add export th"
    return insert(
        source,
        export,
        'val () = ProofRecord.line "Export" (Thm.address (ObjectThm.thm th) :: '
        "ProofRecord.sequent (Object.destSequent (objH,objC)))\n          " + export,
    )


def stock(poly, source, paths, work, trace):
    stem = "traced" if trace else "original"
    main = work / (stem + ".sml")
    begin = 'val () = ProofRecord.start (name ^ ".trace")' if trace else ""
    end = "val () = ProofRecord.stop ()" if trace else ""
    main.write_text(
        (record(source) if trace else source)
        + f"""
local
  fun compact s = String.concatWith " " (String.tokens Char.isSpace s)
  val out = TextIO.openOut "{stem}.exports"
  fun loop imports =
    case TextIO.inputLine TextIO.stdIn of
      NONE => ()
    | SOME line =>
        let val file = String.substring(line,0,size line - 1)
            val name = OS.Path.base (OS.Path.file file)
            {begin}
            val article = Article.fromTextFile
              {{savable=false, import=imports, interpretation=Interpretation.natural, filename=file}}
            val exports = ThmSet.toList (Thms.thms (Article.thms article))
            fun report th = TextIO.output (out, name ^ "\\t" ^ compact (Thm.toString th) ^ "\\n")
            val () = List.app report exports
            val () = TextIO.flushOut out
            {end}
        in loop (Article.union imports article) end
in
  val () = loop Article.empty
  val () = TextIO.closeOut out
end;
"""
    )
    feed = "".join(str(path) + "\n" for path in paths)
    p = subprocess.run([poly, "--script", main], cwd=work, input=feed, capture_output=True, text=True)
    if p.returncode:
        raise ValueError((p.stdout + p.stderr)[-3500:])
    return (work / f"{stem}.exports").read_text().splitlines()


def journal(poly, root, paths, work):
    source = reader(root)
    original = stock(poly, source, paths, work, False)
    traced = stock(poly, source, paths, work, True)
    if traced != original:
        raise ValueError("the stock export sequence changed under observation")
    print(f"Stock OpenTheory checked {len(paths)} articles, {len(original)} exported sequents.", flush=True)
    return source, len(original)


class Syntax:
    """Intern the stock reader's typed syntax. Only lexical binders introduce indices."""

    def __init__(self):
        self.items = [None]
        self.indices = {}
        self.names = {}
        self.symbols = {}
        self.operators = {}
        self.symbol_names = {}
        self.operator_names = {}
        self.refusals = []
        self.types = {}
        self.atoms = {}
        self.occurrences = {}
        self.sorts = {}
        self.bind = {}
        self.empty = self("Nil")
        self.bool = self("Bool")

    def __call__(self, *fields):
        saved = self.indices.get(fields)
        if saved is not None:
            return saved
        i = len(self.items)
        self.items.append(fields)
        self.indices[fields] = i
        return i

    def reclaim(self, start):
        while len(self.items) > start:
            del self.indices[self.items.pop()]
        self.bind.clear()

    def __getitem__(self, i):
        return self.items[i]

    def key(self, i):
        if i == 1:
            return self("Here")
        return self("Right" if i & 1 else "Left", self.key(i // 2))

    def chain(self, nil, cons, values):
        result = self(nil)
        for value in reversed(values):
            result = self(cons, *value, result) if isinstance(value, tuple) else self(cons, value, result)
        return result

    def variables(self, names):
        return self.chain("NoVars", "MoreVars", names)

    def hypotheses(self, values):
        return self.chain("Nil", "Add", sorted(set(values)))

    def sequence(self, value, cons):
        while self[value][0] == cons:
            _, first, value = self[value]
            yield first

    def change(self, value, variable, depth=0, closing=False):
        key = value, variable, depth, closing
        if key in self.bind:
            return self.bind[key]
        tag, *parts = self[value]
        result = value
        if closing and value == variable:
            result = self("bound", depth)
        elif not closing and tag == "bound" and parts == [depth]:
            result = variable
        elif tag == "Apply":
            result = self(tag, *(self.change(t, variable, depth, closing) for t in parts))
        elif tag == "Lambda":
            result = self(tag, parts[0], self.change(parts[1], variable, depth + 1, closing))
        self.bind[key] = result
        return result

    def term(self, tag, i, tid, *args):
        T = self.types[tid]
        if tag == "V":
            t = self("Var", self.names[args[0]], T)
        elif tag == "C":
            k = self.symbols[args[0]]
            if k == "Eq":
                t = self("Equal", self[T][1])
            elif k == "Select":
                t = self("Select", self[T][2])
            else:
                t = self("Const", k, T)
        elif tag == "F":
            t = self("Apply", *map(self.atoms.__getitem__, args))
        else:
            assert tag == "L"
            var, body = map(self.atoms.__getitem__, args)
            t = self("Lambda", self.sorts[var], self.change(body, var, closing=True))
        self.atoms[i] = t
        self.occurrences[i] = tuple(args)
        if self.sorts.setdefault(t, T) != T:
            raise ValueError(f"inconsistent source type at {i}")

    def substitution(self, params):
        step = iter(params)
        tys = [(self.names[next(step)], self.types[next(step)]) for _ in range(next(step))]
        tms = [(self.atoms[next(step)], self.atoms[next(step)]) for _ in range(next(step))]
        assert not list(step)
        return self.chain("NoTypeMap", "MapType", tys), self.chain("NoTermMap", "MapTerm", tms)

    def article(self, path):
        self.refusals.clear()
        self.types.clear()
        self.atoms.clear()
        self.occurrences.clear()
        self.bind.clear()
        with path.open() as stream:
            for line in stream:
                tag, *rest = line.split()
                i, *args = map(int, rest)
                if tag == "N":
                    quoted = bytes(args).decode()
                    assert quoted[0] == quoted[-1] == '"'
                    self.names[i] = self("free", quoted[1:-1])
                elif tag in ("Eq", "Select", "Defined", "AbsConst", "RepConst", "Parameter"):
                    self.symbols[i] = tag if tag in ("Eq", "Select") else self.key(2 * i + 1)
                    self.symbol_names[self.symbols[i]] = self.names[args[0]]
                elif tag in ("Bool", "Ind", "Fun", "DefinedType", "Abstract"):
                    self.operators[i] = self.key(2 * i + 2) if tag in ("DefinedType", "Abstract") else tag
                    self.operator_names[self.operators[i]] = self.names[args[0]]
                elif tag in ("RefusedAbs", "RefusedEqMp", "RefusedAxiom"):
                    self.refusals.append((tag, i, *args))
                elif tag == "YV":
                    self.types[i] = self("TVar", self.names[args[0]])
                elif tag == "YO":
                    k = self.operators[args[0]]
                    ts = [self.types[a] for a in args[1:]]
                    self.types[i] = (
                        self(k, *ts)
                        if isinstance(k, str)
                        else self("TyOp", k, self.chain("NoTypes", "MoreTypes", ts))
                    )
                elif tag in ("C", "V", "F", "L"):
                    self.term(tag, i, *args)
                else:
                    term, nhyp, *rest = args
                    h = self.hypotheses([self.atoms[t] for t in rest[:nhyp]])
                    p = self.atoms[term]
                    params = rest[nhyp:]
                    source = term, tuple(rest[:nhyp]), tuple(params)
                    if tag == "Abs":
                        params = [self.atoms[params[0]], params[1]]
                    elif tag in ("Assume", "Beta", "Refl"):
                        [x] = params
                        params = [self.atoms[x]]
                    elif tag == "Define":
                        k, t = params
                        params = [self.symbols[k], self.atoms[t], self.types_of(t)]
                    elif tag in ("AbsRep", "RepAbs"):
                        parent, k, a, r, *variables = params
                        params = [
                            parent,
                            self.operators[k],
                            self.symbols[a],
                            self.symbols[r],
                            self.variables([self.names[v] for v in variables]),
                        ]
                    elif tag == "Subst":
                        params = [params[0], *self.substitution(params[1:])]
                    yield Event(tag, i, h, p, tuple(params), source)

    def types_of(self, t):
        return self.sorts[self.atoms[t]]

    def signatures(self, roots):
        """Only syntax whose typing is requested can read an imported scheme."""
        keys, seen = set(), set()
        stack = list(roots)
        while stack:
            i = stack.pop()
            if i in seen:
                continue
            seen.add(i)
            kind, *args = self[i]
            if kind in ("bound", "free"):
                continue
            if kind in ("Const", "TyOp"):
                keys.add(args[0])
                stack.append(args[1])
            else:
                stack.extend(args)
        return keys


@dataclass(frozen=True)
class Event:
    kind: str
    address: int
    context: int
    conclusion: int
    arguments: tuple
    source: tuple

    def parents(self):
        if self.kind in ("App", "EqMp", "Deduct"):
            return self.arguments
        if self.kind in ("AbsRep", "RepAbs", "Subst"):
            return self.arguments[:1]
        if self.kind == "Abs":
            return self.arguments[1:]
        if self.kind in ("Import", "Export"):
            return (self.address,)
        return ()

    @property
    def claim(self):
        return self.context, self.conclusion


class Library:
    """Carry forward only independently replayed declarations and sequents."""

    def __init__(self, binary, program, work, budget):
        self.binary, self.program, self.work, self.budget = binary, program, work, budget
        self.schema = schema(program)
        self.g = Syntax()
        self.verified = {}
        self.exported = set()
        self.definitions = {}
        self.schemes = {}
        self.statistics = Counter()
        self.controls = set()

    def batch(self, events):
        g = self.g
        references = {}
        grants = []
        declarations = {}
        schemes = {}
        current = {}
        exports = set()
        requested = []
        for e in events:
            for i in e.parents():
                if i not in current:
                    claim = self.verified[i]
                    if e.kind == "Import" and claim not in self.exported:
                        raise ValueError(f"unavailable import at {i}")
                    references[i] = claim
            if e.kind in ("Export", "Import"):
                prior = current.get(e.address) or self.verified[e.address]
                if e.claim != prior:
                    raise ValueError(f"changed {e.kind} {e.address}")
                if e.kind == "Export":
                    exports.add(e.claim)
            else:
                if e.address in self.verified or e.address in current:
                    raise ValueError(f"duplicate source address {e.address}")
                current[e.address] = e.claim
            if e.kind == "Axiom":
                if e.arguments != (1,) or self.article not in (
                    "axiom-choice",
                    "axiom-extensionality",
                    "axiom-infinity",
                ):
                    raise ValueError("unlicensed axiom")
                grants.append(g("Authorized", *e.claim))
                requested.extend(e.claim)
            elif e.kind in ("Refl", "Assume", "Abs", "Beta"):
                requested.append(e.arguments[0])
            elif e.kind == "Subst":
                requested.extend(e.arguments[1:])
            elif e.kind == "Define":
                k, t, A = e.arguments
                requested.append(t)
                declarations[k] = g("Definition", t)
                schemes[k] = g("Scheme", A)
            elif e.kind == "AbsRep":
                parent, k, a, r, ns = e.arguments
                _, p, v = g[(current.get(parent) or references[parent])[1]]
                requested.append(v)
                ts = g.chain("NoTypes", "MoreTypes", [g("TVar", n) for n in g.sequence(ns, "MoreVars")])
                rep_ty, abs_ty = g.sorts[v], g("TyOp", k, ts)
                declarations[k] = g("TypeDefinition", ns, p, a, r)
                declarations[a] = g("Abstraction", k)
                declarations[r] = g("Representation", k)
                schemes[k] = g("Operator", ns)
                schemes[a] = g("Scheme", g("Fun", rep_ty, abs_ty))
                schemes[r] = g("Scheme", g("Fun", abs_ty, rep_ty))
        for k, d in declarations.items():
            if k in self.definitions and d != self.definitions[k]:
                raise ValueError("a declaration was replaced by a different one")
        mark = len(g.items)
        used = {k: self.schemes[k] for k in g.signatures(requested)}
        table = signature(g, {**used, **declarations})
        grants.extend(g("Imported", *pair) for pair in references.values())
        basis, paths = premises(g, grants)
        proof = Derivation(self.schema, g, table, basis)
        proof.grant_paths, proof.type_proofs = paths, {}
        proof.schemes = {k: g[d][1] for k, d in used.items()}
        prior = {
            i: proof.prove("Import", pair, proof.supplied(g("Imported", *pair)))
            for i, pair in references.items()
        }
        results = []
        claims = {**references, **current}
        for e in events:
            root, declared = proof.theorem(e, prior, claims)
            prior[e.address] = root
            results.extend(declared)
            results.append(proof.establish(g("Proven", *e.claim), root))
        proof.complete(results)
        self.verify(proof, events)
        self.definitions.update(declarations)
        self.schemes.update(schemes)
        self.verified.update(current)
        self.exported.update(exports)
        self.statistics.update(e.kind for e in events)
        self.statistics.update(nodes=len(proof.proof), batches=1)
        g.reclaim(mark)

    def verify(self, proof, events):
        query = proof.render()
        try:
            [status] = execute(self.binary, self.program, query, self.budget)
            if not status.startswith("(judgment-proof checked "):
                raise ValueError(status[:150])
            proof.terms.check_root(status, proof.expected)
        except Exception as exc:
            (self.work / "unverified.tcalc").write_text(self.program + "\n" + query + "\n")
            raise ValueError(
                f"{self.article} operations {events[0].address} to {events[-1].address}, "
                f"{len(proof.proof)} evidence nodes: {exc}"
            ) from exc
        for label in sorted((CHECKS - self.controls) & proof.samples.keys()):
            at = proof.samples[label]
            original = proof.proof[at]
            proof.proof[at] = re.sub(r"\(parents [0-9 ]+\)", "(parents)", original)
            self.refuse("omit-" + label, proof.render())
            proof.proof[at] = original
            self.controls.add(label)
            if label == "Axiom":
                self.refuse("unlicensed-axiom", query.replace('"Authorized"', '"Imported"'))
            if label == "ImageAbs":
                self.refuse(
                    "lost-scope",
                    query.replace(original, re.sub(r"\(fresh (\d+) 1\)", r"(fresh \1 0)", original), 1),
                )

    def refuse(self, label, query):
        [answer] = execute(self.binary, self.program, query, self.budget)
        if answer != "(judgment-proof invalid)":
            raise ValueError(f"control {label} gave {answer[:140]}")

    def replay(self, path, batch):
        self.article = path.stem
        operations = list(self.g.article(path))
        pending = []
        for e in operations:
            pending.append(e)
            if e.kind in ("Define", "RepAbs") or len(pending) >= batch and e.kind != "AbsRep":
                self.batch(pending)
                pending = []
        if pending:
            self.batch(pending)
        return operations


PRIMITIVES = {"Refl", "Assume", "App", "EqMp", "Deduct", "Abs", "Beta", "Subst", "Axiom"}
CHECKS = PRIMITIVES | {
    "Import",
    "Define",
    "DefineType",
    "AbsRep",
    "RepAbs",
    "ImageAbs",
    "Abstraction",
    "Check",
}


def write_state(work, **fields):
    temp = work / "running.json"
    temp.write_text(json.dumps(fields, indent=2, sort_keys=True) + "\n")
    temp.replace(work / "status.json")


def run_library(options, binary, root, paths, work, poly, program):
    returned = work / "articles"
    returned.mkdir(exist_ok=True)
    begun = time.monotonic()
    library = Library(binary, program, work, options.budget)
    source, expected = journal(poly, root, paths, work)
    details = []
    first = hashlib.sha256(binary.read_bytes()).hexdigest()
    metadata = dict(
        articles=len(paths),
        profile="full" if options.require_complete else "smoke",
        program=hashlib.sha256(program.encode()).hexdigest(),
        executable=first,
    )
    for position, path in enumerate(paths, 1):
        previously = library.statistics.copy()
        events = library.replay(work / (path.stem + ".trace"), options.batch)
        writer = Article(returned / path.name, library.g)
        for event in events:
            writer.emit(event)
        writer.close()
        delta = library.statistics - previously
        count = sum(delta[op] for op in PRIMITIVES)
        details.append(dict(article=path.stem, primitive=count, counts=dict(delta)))
        write_state(
            work,
            phase="replaying",
            finished=position,
            counts=dict(library.statistics),
            results=details,
            **metadata,
        )
        print(
            f"{position}/{len(paths)} {path.stem} | {count} primitive operations | "
            f"{delta['nodes']} checked nodes | {delta['Export']} exports | "
            f"{time.monotonic() - begun:.1f}s cumulative",
            flush=True,
        )
    assert library.controls == CHECKS, CHECKS - library.controls
    assert library.statistics["Export"] == expected
    write_state(
        work,
        phase="readback",
        finished=len(paths),
        counts=dict(library.statistics),
        results=details,
        **metadata,
    )
    equal = compare(poly, source, paths, returned)
    assert equal == expected
    if options.require_complete:
        assert (len(paths), equal, len(library.verified)) == (95, 1340, 403025)
        assert tuple(library.statistics[k] for k in ("Import", "Axiom", "Define", "AbsRep", "RepAbs")) == (
            3413,
            3,
            223,
            13,
            13,
        )
    else:
        assert (len(paths), equal, library.statistics["Axiom"]) == (7, 138, 2)
    if first != hashlib.sha256(binary.read_bytes()).hexdigest():
        raise ValueError("the interpreter changed during replay")
    write_state(
        work,
        phase="checked",
        finished=len(paths),
        verified_exports=equal,
        checked_commands=len(library.verified),
        counts=dict(library.statistics),
        controls=sorted(library.controls) + ["lost-scope", "unlicensed-axiom"],
        results=details,
        seconds=time.monotonic() - begun,
        **metadata,
    )
    print(
        f"{metadata['profile']} run: stock OpenTheory checked {equal} exports and their axiom "
        f"support from {len(paths)} regenerated articles. "
        f"{len(library.verified)} primitive and definition events replayed by Transform."
    )


def stock_tools(options, hub):
    root = (options.opentheory or hub / "repos/itp-curriculum-sources/opentheory").resolve()
    poly = Path(options.poly or shutil.which("poly") or hub / "CakeML/polyml-local/bin/poly").resolve()
    lib = poly.parent.parent / "lib"
    if (lib / "libpolyml.so").exists() or (lib / "libgmp.so").exists():
        os.environ["LD_LIBRARY_PATH"] = os.pathsep.join([str(lib), os.environ.get("LD_LIBRARY_PATH", "")])
    return root, poly


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--opentheory", type=Path, help="upstream OpenTheory checkout")
    parser.add_argument("--poly", type=Path, help="Poly/ML executable")
    parser.add_argument(
        "--batch", type=int, default=64, help="operations per proof, split also at definitions"
    )
    parser.add_argument("--budget", type=int, default=4000000000)
    parser.add_argument(
        "--require-complete", action="store_true", help="require stock and check all 95 base articles"
    )
    options = parser.parse_args()
    if options.batch < 1:
        parser.error("--batch must be positive")
    binary = options.cetta.resolve(strict=True)
    module = options.module.resolve(strict=True)
    hub = module.parents[4]
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    write_state(work, phase="starting")
    program = compile_source(binary, module, work)
    labels = re.findall(r"^      (\w+) \.", module.read_text().split("    Inferences {", 1)[1], re.M)
    assert list(schema(program)[2]) == labels
    print(len(labels), "authored inferences,", len(labels), "compiled inferences", flush=True)
    root, poly = stock_tools(options, hub)
    if (
        not poly.is_file()
        or not (root / "scripts/mlpp").is_file()
        or not (root / "data/theories/base/base.thy").is_file()
    ):
        print("SKIP OpenTheory, need Poly/ML and stock sources with base articles")
        write_state(work, phase="skipped")
        if options.require_complete:
            raise SystemExit(1)
        return
    paths = articles(root / "data/theories")
    if not options.require_complete:
        paths = paths[:7]
    run_library(options, binary, root, paths, work, poly, program)


if __name__ == "__main__":
    main()
