#!/usr/bin/env python3
"""The notation of every page, there and back.

Usage: check_corpus.py CETTA_BINARY WORK [--pages DIR] [--library DIR] [--only REGEX] [--terms N] [--jobs N]

Every .module page of the tree and of the folders given with --pages is read.
corpus/round_trip.metta prints random terms and the rules of each theory that a
page offers and reads them again: all of them have to come back. What is
refused is a fault, unless corpus/refused.tsv or the paired short-form
cases require this refusal with this reason. A page of the tree that imports a page
from outside is read when a --library folder has it.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "tests/support"))
from cetta_atoms import atoms  # noqa: E402

FOLDERS = ("tests", "examples", "langdef", "lib")
# Folders of the tree in which its own pages look for others
LIBRARY = ("tests/tcalc/modules/gslt", "tests/tcalc/modules/oslf", "native/tcalc/reference")
# Files in other formats, which have their own readers: a page as data, the former format of pages, layouts of
# machine words, and a language with tokens and lines
OTHERS = re.compile(r".*\.portable\.module|langdef/(lang|layouts)/.*|langdef/python/(Lexical|Syntax)\.module|"
                    r"tests/proof_checkers/texts/Small\.module|"
                    r"tests/(module_portable|module_values|ordered_module)/.*")
IMPORTS = {"lib/proof/Lean.module": "LeanLogic.module",
           "tests/langdef/tensor/ScalarFixture.module": "TensorSupport",
           "tests/tcalc/indexed_append.module": "IndexedOperationInterfaces.module",
           "tests/tcalc/indexed_folds.module": "IndexedSearchTreeFold.module"}
SHOWN = 8


def quoted(text):
    return json.dumps(str(text), ensure_ascii=False)


def text(value):
    """A printed value in one line."""
    if isinstance(value, list):
        return "(" + " ".join(map(text, value)) + ")"
    if isinstance(value, bytes):
        return quoted(value.decode("utf-8", "replace"))
    return value.removeprefix("Word:") if isinstance(value, str) else str(value)


def plain(value):
    return value.decode("utf-8", "replace") if isinstance(value, bytes) else text(value)


def pages(folders):
    """The pages by their names: a page of the tree by its path, another one after the name of its folder."""
    found = {str(page.relative_to(ROOT)): page for folder in FOLDERS for page in (ROOT / folder).rglob("*.module")}
    found = {name: page for name, page in found.items() if not OTHERS.fullmatch(name)}
    for folder in (Path(folder).resolve() for folder in folders):
        found.update({str(page.relative_to(folder.parent)): page for page in folder.rglob("*.module")})
    return dict(sorted(found.items()))


def refusals():
    """What has to be refused: for a page, a theory and one of its rules, or no rule for the theory itself, the reason."""
    lines = (HERE / "corpus/refused.tsv").read_text(encoding="utf-8").splitlines()
    rows = [line.split("\t") for line in lines if line and not line.startswith("#")]
    expected = {(page, theory, rule): reason for page, theory, rule, reason in rows}
    # Keep one set of reasons for the negative theories on these mixed pages.
    cases = ROOT / "tests/tcalc/short_forms.metta"
    reasons = {name: plain(reason) for tag, name, reason, *detail in
               (r for r in atoms(cases.with_suffix(".expected").read_bytes()) if isinstance(r, list) and r and r[0] == "Word:invalid")}
    for form in atoms(cases.read_bytes()):
        if isinstance(form, list) and form and form[0] == "Word:short:invalid":
            _, page, names = form
            for name in names:
                expected[plain(page), plain(name), ""] = reasons.pop(name)
    if reasons:
        raise ValueError(f"short forms without a page: {list(reasons)}")
    return expected


def ask(options, name, page):
    """What a page gives: its answers, and what went wrong with the run itself."""
    library = "LNil"
    for folder in reversed([page.parent, *(ROOT / folder for folder in LIBRARY), *options.library]):
        library = f"(LCons {quoted(folder)} {library})"
    program = Path(options.work) / (re.sub(r"[^A-Za-z0-9_.-]", "_", name) + ".metta")
    program.write_text(f'!(import! &self {quoted(HERE / "corpus/round_trip.metta")})\n'
                       f"!(corpus:page {quoted(page)} {library} {options.terms})\n!(println! (page read))\n",
                       encoding="utf-8")
    command = [options.cetta, "--lang", options.language, "--profile", "extended", "--no-results", program]
    try:
        result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                timeout=options.timeout)
    except subprocess.TimeoutExpired:
        return [], f"no answer in {options.timeout} seconds"
    answers = [atom for atom in atoms(result.stdout) if isinstance(atom, list)]
    if result.returncode or not answers or answers[-1] != ["Word:page", "Word:read"]:
        return answers, f"exit {result.returncode}: " + result.stdout.decode("utf-8", "replace").strip()[-300:]
    return answers[:-1], None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cetta")
    parser.add_argument("work")
    parser.add_argument("--pages", action="append", default=[], help="a folder with further pages")
    parser.add_argument("--library", action="append", default=[], help="a folder in which imports are looked up")
    parser.add_argument("--only", default="", help="a regular expression for the names of the pages")
    parser.add_argument("--terms", type=int, default=8, help="the number of random terms of each sort")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--timeout", type=int, default=900, help="seconds for one page")
    parser.add_argument("--language", default="petta")
    options = parser.parse_args()
    for folder in options.pages + options.library:
        if not Path(folder).is_dir():
            parser.error(f"{folder} is no folder")
    options.cetta = os.path.abspath(options.cetta)
    options.work = os.path.abspath(options.work)
    os.makedirs(options.work, exist_ok=True)

    found = {name: page for name, page in pages(options.pages).items() if re.search(options.only, name)}
    for name, needed in IMPORTS.items():
        if name in found and not any((Path(folder) / needed).exists() for folder in options.library):
            print(f"{name} is not read: it imports {needed} from outside")
            del found[name]
    expected = {key: reason for key, reason in refusals().items() if key[0] in found}
    total = dict.fromkeys(("theories", "terms", "trees", "rules"), 0)
    left, refused, failures = [], set(), 0
    with ThreadPoolExecutor(options.jobs) as pool:
        for name, (answers, failure) in zip(found, pool.map(lambda entry: ask(options, *entry), found.items())):
            faults = [failure] if failure else []
            for kind, theory, *rest in answers:
                theory = plain(theory)
                if kind == "Word:theory":
                    numbers = {text(key): value for key, value in rest}
                    total["theories"] += 1
                    for key in ("terms", "trees", "rules"):
                        total[key] += numbers[key]
                    if numbers["open"] or numbers["alike"]:
                        left.append((name, theory, numbers["open"], numbers["alike"]))
                    continue
                rule = plain(rest[1]) if rest[0] == "Word:rule" else ""
                reason = plain(rest[2] if rule else rest[0])
                if (rule or kind == "Word:refused") and expected.get((name, theory, rule)) == reason:
                    refused.add((name, theory, rule))
                else:
                    faults.append(f"{theory}: {text([kind, *rest])}")
            if not failure:
                faults += [f"{theory} {rule}: this has to be refused: {reason}" for (page, theory, rule), reason
                           in expected.items() if page == name and (page, theory, rule) not in refused]
            for fault in faults[:SHOWN]:
                print(f"FAIL {name}: {fault[:600]}", flush=True)
            if len(faults) > SHOWN:
                print(f"FAIL {name}: {len(faults) - SHOWN} more", flush=True)
            failures += len(faults)

    for name, theory, undecided, alike in left:
        print(f"{name} {theory} leaves open: {undecided} pairs of operators without an order, {alike} written alike")
    print(f"{len(found)} pages, {total['theories']} theories; {total['terms']} terms, {total['trees']} of them "
          f"with a tree; {total['rules']} rules; {len(refused)} refused as they have to be")
    print(f"FAIL: {failures} faults" if failures else "PASS: every notation is read as it is written")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
