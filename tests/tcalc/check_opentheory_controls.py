#!/usr/bin/env python3
"""Compare standalone OpenTheory articles and exercise native binder refusals."""

import argparse
from pathlib import Path
import subprocess

from check_opentheory_gslt import Event, Library, reader, record, stock_tools
from guest_derivations import compile_source
from opentheory_article import Article, compare
from opentheory_derivation import Derivation, premises


def standalone(poly, code, paths, work, trace):
    stem = "recorded" if trace else "original"
    main = work / (stem + ".sml")
    setup = (
        """val () = ProofRecord.names := NameMap.new ()
         val () = ProofRecord.ops := TypeOpMap.new ()
         val () = ProofRecord.consts := ConstMap.new ()
         val () = ProofRecord.counter := 0
         val () = ProofRecord.reportFailures := true
         val () = ProofRecord.start (name ^ ".trace")"""
        if trace
        else ""
    )
    close = "val () = ProofRecord.stop ()" if trace else ""
    main.write_text(
        (record(code) if trace else code)
        + f"""
local
  fun compact msg = String.concatWith " " (String.tokens Char.isSpace msg)
  fun probe name file =
    let val article = Article.fromTextFile
          {{savable=false, import=Article.empty, interpretation=Interpretation.natural, filename=file}}
        val count = Thms.size (Article.thms article)
    in "ACCEPT " ^ Int.toString count end
    handle e => "REFUSE " ^ compact (General.exnMessage e)
  fun loop () =
    case TextIO.inputLine TextIO.stdIn of
      NONE => ()
    | SOME line =>
      let val file = String.substring(line,0,size line - 1)
          val name = OS.Path.base (OS.Path.file file)
          {setup}
          val result = probe name file
          {close}
          val () = print ("TEST " ^ name ^ " " ^ result ^ "\\n")
      in loop () end
in val () = loop () end;
"""
    )
    feed = "".join(str(path) + "\n" for path in paths)
    p = subprocess.run([poly, "--script", main], cwd=work, input=feed, text=True, capture_output=True)
    if p.returncode:
        raise ValueError((p.stdout + p.stderr)[-1350:])
    results = {}
    for line in p.stdout.splitlines():
        if line.startswith("TEST "):
            _, name, outcome, detail = line.split(" ", 3)
            results[name] = (outcome, detail)
    assert list(results) == [path.stem for path in paths]
    return results


def equality(g, ty, x, y):
    return g("Apply", g("Apply", g("Equal", ty), x), y)


def refused_step(library, events, reason):
    """Reuse the actual antecedents as hypotheses of a conditional one-step test."""
    g = library.g
    claims = {e.address: e.claim for e in events}
    [(case, *parameters)] = g.refusals
    if case == "RefusedEqMp":
        a, b = parameters
        h, eq = claims[a]
        k, _ = claims[b]
        conclusion = g[eq][2]
        group = [*g.sequence(h, "Add"), *g.sequence(k, "Add")]
        event = Event("EqMp", 0, g.hypotheses(group), conclusion, (a, b), ())
    elif case == "RefusedAbs":
        name, parent = parameters
        x = g.atoms[name]
        A = g.sorts[x]
        H, eq = claims[parent]
        _, partial, right = g[eq]
        _, op, left = g[partial]
        domain = g("Fun", A, g[op][1])
        sides = [g("Lambda", A, g.change(u, x, closing=True)) for u in (left, right)]
        event = Event("Abs", 0, H, equality(g, domain, *sides), (x, parent), ())
    else:
        assert case == "RefusedAxiom" and parameters[1:] == [0]
        event = Event("Axiom", 0, g.empty, g.atoms[parameters[0]], (), ())
    authorized = [g("Imported", *claims[i]) for i in event.parents()]
    if event.kind == "Axiom":
        # Even permission cannot license an ill-typed claim.
        authorized.append(g("Authorized", *event.claim))
    basis, paths = premises(g, authorized)
    proof = Derivation(library.schema, g, g("NoNames"), basis)
    proof.grant_paths, proof.schemes = paths, {}
    parents = {
        i: proof.prove("Import", claims[i], proof.supplied(g("Imported", *claims[i])))
        for i in event.parents()
    }
    result, _ = proof.theorem(event, parents, claims)
    proof.complete([proof.establish(g("Proven", *event.claim), result)])
    library.refuse(reason, proof.render())
    return event.kind


def binder_controls(library):
    """Only the binder's owner changes between the two beta conclusions."""
    g = library.g
    x = g("Var", g("free", "x"), g.bool)
    ty = g("Fun", g.bool, g.bool)
    redex = g("Apply", g("Lambda", g.bool, g("Lambda", g.bool, g("bound", 1))), x)
    for retain in (True, False):
        proof = Derivation(library.schema, g, g("NoNames"), g("Nothing"))
        target = g("Lambda", g.bool, x if retain else g("bound", 0))
        beta = Event("Beta", 1, g.empty, equality(g, ty, redex, target), (redex,), ())
        root, _ = proof.theorem(beta, {}, {})
        proof.complete([proof.establish(g("Proven", *beta.claim), root)])
        if retain:
            library.verify(proof, [beta])
        else:
            library.refuse("captured-beta", proof.render())


def verdicts(cases):
    expected = {}
    for line in (cases / "audit/stock_verdicts.txt").read_text().splitlines():
        if line and not line.startswith("#"):
            key, result, *_ = line.split()
            expected[key] = result
    expected.update(
        {
            "abs-free-in-hypothesis": "REFUSE",
            "capture-avoided": "ACCEPT",
            "capture-claimed": "REFUSE",
            "operator-named-fun": "ACCEPT",
            "operator-named-fun-applied": "REFUSE",
            "substitution-first-pair-claimed": "REFUSE",
            "substitution-map": "ACCEPT",
        }
    )
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--opentheory", type=Path)
    parser.add_argument("--poly", type=Path)
    parser.add_argument("--require-complete", action="store_true")
    options = parser.parse_args()
    binary, module, work = (
        options.cetta.resolve(strict=True),
        options.module.resolve(strict=True),
        options.work.resolve(),
    )
    work.mkdir(parents=True, exist_ok=True)
    program = compile_source(binary, module, work)
    budget = 4000000
    binder_controls(Library(binary, program, work, budget))
    cases = module.parents[3] / "MettaKernel/transform-kernel/tests/articles"
    root, poly = stock_tools(options, module.parents[4])
    if not cases.is_dir() or not (root / "scripts/mlpp").is_file() or not poly.is_file():
        print("SKIP OpenTheory article controls, need Poly/ML, stock OpenTheory and the article controls")
        if options.require_complete:
            raise SystemExit(1)
        return
    paths = sorted(cases.rglob("*.art"))
    expected = verdicts(cases)
    source = reader(root)
    original = standalone(poly, source, paths, work, False)
    traced = standalone(poly, source, paths, work, True)
    assert traced == original and {k: v[0] for k, v in original.items()} == expected
    returned = work / "articles"
    returned.mkdir(exist_ok=True)
    positives, primitive, early = [], [], []
    for path in paths:
        name = path.stem
        library = Library(binary, program, work, budget)
        trace = work / (name + ".trace")
        if original[name][0] == "REFUSE":
            events = list(library.g.article(trace))
            if library.g.refusals:
                kind = refused_step(library, events, name)
                primitive.append(name)
                print(name, "stock and conditional", kind, "refused")
            else:
                early.append(name)
                print(name, "stock article reader or export refusal only")
            continue
        if name == "operator-named-fun":
            # The undefined, binary type named "fun" is a supplied
            # operator. It does not have the formation of the arrow.
            syntax = library.g
            list(syntax.article(trace))
            [key] = [k for k in syntax.operator_names if isinstance(k, int)]
            assert syntax[syntax.operator_names[key]] == ("free", "fun")
            variables = syntax.variables([syntax("free", x) for x in ("A", "B")])
            library.schemes[key] = syntax("Operator", variables)
        if name == "o4-unused-ill-typed-maplet":
            try:
                library.replay(trace, 64)
            except ValueError as exc:
                if "(judgment-proof invalid)" not in str(exc):
                    raise
            else:
                raise ValueError("the typed rule allowed a malformed replacement")
            print(name, "stock accepted, typed substitution refused")
            continue
        events = library.replay(trace, 64)
        out = Article(returned / path.name, library.g)
        for event in events:
            out.emit(event)
        out.close()
        positives.append(path)
        print(name, "Transform checked")
    assert (len(positives), len(primitive), len(early)) == (10, 12, 8)
    compared = compare(poly, source, positives, returned, linked=False)
    assert compared == sum(int(original[p.stem][1]) for p in positives)
    print(
        f"31 standalone articles. {len(positives)} regenerated, {len(primitive)} conditional "
        f"primitive refusals, {len(early)} stock-only refusals, one typing difference."
    )


if __name__ == "__main__":
    main()
