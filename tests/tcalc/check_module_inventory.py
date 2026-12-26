#!/usr/bin/env python3
"""Join actual chart nodes to the strict corpus ledger and the relevant implementation.

A hit counts a module containing the syntax. It says nothing about whether
a particular rule fired. The corpus and the listed independent checks
supply that separate information.
"""

import argparse
from collections import defaultdict
import csv
import json
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GRAMMAR = ROOT / "langdef/parsers/module_v1.cf"

# Grammar categories, authored reader, native operation, independent check,
# and the related Lean development. These are entry points for inspection.
FAMILIES = [
    ("ModuleFile Import TheoryDecl Param Path Entry Expr Expr1 Expr2 Block",
     "presentation/module_tree", "syntax.c", "imported_families", "AuthoredCompilation"),
    ("FamilyBinding FamilyValue", "families/declarations", "proofs.c", "family_modules",
     "../../LanguageDef/ModuleSource/FamilySyntax"),
    ("AttachedStrategy LocalWordRow FallbackItem LocalVisit LocalWordItem StrategyName TheoryPath "
     "ValueHead Wild StrategyDirective Selector ContextMark",
     "execution/local_words", "cli.c", "modules/cek/check_local_word_machines", "../EvaluationLocalWords"),
    ("DigitForm ComputedRow ComputedArgument PatternVariable",
     "interpretation/computed_judgments", "computed.inc", "numbers_on_a_page", "../../LanguageDef/ModuleSource/JoinedTheories"),
    ("FormationRow SortRow TypeExpr TypeExpr1 TypeArg Binding",
     "formation/parameters", "formation.c", "sort_parameters", "ParametricSource"),
    ("ExportRow Replacement", "presentation/extensions", "formation.c", "collection_replacement", "AuthoredExtensions"),
    ("InductiveFamily InductiveBinder InductiveConstructor InductiveTerm InductiveTerm1 InductiveTerm2 "
     "OperationRow OperationParam", "presentation/module_tree", "formation.c", "indexed_formation", "AuthoredFormation"),
    ("TermDecl EvalPolicy Modifier RuleItem ConstantWord MinimumSize RegItem SyntaxItem PriorityGroup PriorityName",
     "syntax/grammar", "syntax.c", "literal_carriers", "AuthoredCarriers"),
    ("TermParam CallArg Argument", "compilation/scoped_rules", "binder.c", "application_scopes", "DependentMovementBinders"),
    ("EquationRow", "compilation/scoped_rules", "proofs.c", "guarded_equations", "AuthoredMotionReplay"),
    ("RewriteRow", "compilation/scoped_rules", "proofs.c", "guarded_images", "AuthoredMotionExecution"),
    ("JudgmentRow InferenceRow JudgmentSign JudgmentNotation JudgmentItem JudgmentCall JudgmentPremise",
     "compilation/judgments", "judgments.inc", "computed_judgments", "ContextualSources"),
    ("Premise", "compilation/scoped_rules", "relation_calls.inc", "quantified_premises", "ContextualMovement"),
    ("Pattern", "compilation/declarations", "binder.c", "scope_replay", "AuthoredMotionReading"),
    ("Element", "compilation/clause_families", "collection.c", "dependent_collections", "DependentCollections"),
]


def categories(lean):
    # The source snapshot may link to the proof library in another checkout.
    lean = lean.resolve()
    index = {}
    for family, reader, engine, suite, proof in FAMILIES:
        check = suite if "/" in suite else f"check_{suite}"
        paths = (f"lib/gslt/{reader}.metta", f"native/tcalc/tcalc_{engine}",
                 f"tests/tcalc/{check}.py")
        for path in paths:
            if not (ROOT / path).is_file():
                raise FileNotFoundError(path)
        location = (lean / "Mettapedia/GSLT/Compilation/Correctness" / f"{proof}.lean").resolve()
        if not location.is_file():
            raise FileNotFoundError(location)
        for group in family.split():
            if group in index:
                raise ValueError(f"duplicate entry for {group}")
            index[group] = *paths, location.relative_to(lean)
    return index


def parsed(binary, names, grammar):
    # A parser is shared for the lifetime of one group. Only the constructor
    # identities survive this pass. Token contents and spellings are immaterial.
    files = " ".join(json.dumps(str(path)) for path in names)
    script = ['!(import! &self "lib/tcalc_gslt_transform.metta")',
              f'!(let (gslt:parser $p) (gslt:module-parser) (let $file (superpose ({files})) '
              '(langdef:parse-authored-file $p $file)))']
    proc = subprocess.run([binary, "--lang", "petta", "-e", "\n".join(script)],
                          cwd=ROOT, check=True, text=True, capture_output=True)
    # The chart erases numeric precedence suffixes. A label still
    # determines the production, including the authored precedence.
    labels = {(group.rstrip("0123456789"), name): (group, name) for group, name in grammar}
    assert len(labels) == len(grammar)
    records = [line for line in proc.stdout.splitlines() if line.startswith("(LangDef:")]
    for path, row in zip(names, records, strict=True):
        if not row.startswith("(LangDef:AuthoredParseAccepted "):
            # The format alone does not read a module whose rewrites or inferences are in the notation of its language.
            print(f"{path.name} is left out: it is in its own notation, or it does not parse", file=sys.stderr)
            continue
        keys = set(re.findall(r'\(LbnfAstNodeV1 "([^"]+)" "([^"]+)"', row))
        if not keys or keys - labels.keys():
            raise ValueError(f"{path.name} unclassified parse {keys - labels.keys()}")
        yield path, {labels[key] for key in keys}


def productions(grammar):
    """The named productions of a grammar, each with its category."""
    return {(group, name) for name, group in re.findall(r"^(\w+)\s*\.\s*(\w+)\s*::=", grammar.read_text(), re.M) if name != "_"}


def compare(ours, theirs):
    """The two copies of the grammar are the same. If one is ahead of the other, say by which productions."""
    if ours.read_bytes() == theirs.read_bytes(): return
    here, there = productions(ours), productions(theirs)
    ahead = [f"the one in {place} is ahead by {len(more)} productions: {', '.join(sorted(name for _, name in more))}"
             for place, more in (("langdef/parsers", here - there), ("the library of modules", there - here)) if more]
    raise ValueError(f"the two copies of {ours.name} differ: {'; '.join(ahead) or 'they have the same productions in another text'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("gslt", type=Path)
    parser.add_argument("work", type=Path, help="directory containing the strict coverage.tsv")
    args = parser.parse_args()
    base = args.gslt.resolve()
    lean = base.parents[1] / "lean/mettapedia"
    compare(GRAMMAR, base / "module/module_v1.cf")
    index = categories(lean)
    grammar = productions(GRAMMAR)
    owners = {group for group, _ in grammar}
    if owners != index.keys():
        raise ValueError(f"grammar categories changed {owners ^ index.keys()}")
    sources = {}
    with (args.work / "coverage.tsv").open() as ledger:
        for record in csv.DictReader(ledger, delimiter="\t"):
            folder, name = record["source"].split("/", 1)
            path = (base / "module" if folder == "module" else HERE) / name
            sources[path] = record["source"]
    corpus = set(sources)
    # Authored proof suites also consume modules outside the direct corpus.
    for path in (base / "examples").rglob("*.module"):
        sources[path] = str(path.relative_to(base))
    for path in (ROOT / "examples").rglob("*.module"):
        sources[path] = "cetta/" + str(path.relative_to(ROOT))
    hits = defaultdict(list)
    paths = sorted(sources, key=lambda x: (x.stat().st_size, sources[x]))
    for i in range(0, len(paths), 8):
        for path, keys in parsed(args.cetta.resolve(), paths[i:i + 8], grammar):
            for key in keys:
                hits[key].append(path)
    with (args.work / "grammar.tsv").open("w") as out:
        report = csv.writer(out, delimiter="\t", lineterminator="\n")
        report.writerow(("category", "production", "corpus", "examples", "smallest_example", "reader",
                         "runtime", "suite", "lean_reference"))
        for key in sorted(grammar):
            examples = hits.get(key, [])
            count = sum(path in corpus for path in examples)
            report.writerow((*key, count, len(examples) - count, sources[examples[0]] if examples else "",
                             *index["FamilyValue" if key[1] == "MFamilyEntry" else key[0]]))
    print(f"{len(corpus)} corpus files and {len(paths) - len(corpus)} examples, "
          f"{len(hits)} of {len(grammar)} named productions.")
    if grammar - hits.keys():
        raise ValueError(f"No example for {sorted(tag for _, tag in grammar - hits.keys())}")


if __name__ == "__main__":
    main()
