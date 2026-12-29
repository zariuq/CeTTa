#!/usr/bin/env python3
"""Check the behavior behind normalization and membership specializations."""
import argparse
from itertools import product
import json
from pathlib import Path
import tempfile

from direct_observations import Probe, native, one
from guest_transform import label_of
from judgment_probes import same
from test_gslt_diagnostics import invoke
from transform_program import ROOT, trees


# A retraction has no directed rule label. These are all the selections
# whose QuoteDrop law becomes a native constructor normalization.
RHO = "tests/tcalc/modules/gslt/"
PAGES = [
    ("examples/Purses.module", ["", "Rho", "PaidRho"], ("Quote", "Drop", "Nil")),
    ("tests/tcalc/purse_layers_in_words.module", ["Steps", "Coined"], ("Quote", "Drop", "Zero")),
    (RHO + "RhoWithNew.module", [""], ("NQuote", "PDrop", "PZero")),
    (RHO + "Rho.module", ["", "RhoCalc"], ("NQuote", "PDrop", "PZero")),
    (RHO + "ImportingRho.module", [""], ("NQuote", "PDrop", "PZero")),
]
POLL = "examples/IterPoll.module"


def emit(binary, folder, dialect, requests):
    script = ['!(import! &self "lib/tcalc_gslt_transform.metta")', '!(import! &self fs)']
    for i, request in enumerate(requests):
        path = json.dumps(str(folder / f"{dialect}-{i}.tcalc"))
        script.append(f'''!(println! (case {request}
  (((Compiled $rules $n $text) (let () (fs:write {path} $text) (+ $rules $n)))
   ($bad $bad))))''')
    rows = invoke(binary, "--lang", dialect, "--profile", "extended", "--no-results",
                  "-e", "\n".join(script)).splitlines()
    assert len(rows) == len(requests), (dialect, rows)
    images = []
    for i, count in enumerate(rows):
        assert count.isdecimal() and int(count) > 0, (requests[i], count)
        image = (folder / f"{dialect}-{i}.tcalc").read_text()
        assert sum(t[0] == "transform" for t in trees(image)) == int(count)
        images.append(image)
    return images


def paired(binary, folder, requests):
    images = []
    for i in range(0, len(requests), 3):
        batch = requests[i:i + 3]
        with tempfile.TemporaryDirectory(dir=folder) as directory:
            pages = emit(binary, Path(directory), "petta", batch)
            assert pages == emit(binary, Path(directory), "he", batch)
            images.extend(pages)
    return images


def complete(binary, page, request):
    rows, summary = native(binary, page, request, 30000, 25)
    assert summary["finished"] == "true" and summary["cycle"] == "false", summary
    return rows


def retraction(binary, image, names):
    [cancel] = [row for row in trees(image) if row[0] == "normal-cancel"]
    _, (quote, (drop, variable)), rhs = cancel
    q, d, z = names
    assert (label_of(quote), label_of(drop)) == (q, d) and variable == rhs and rhs.startswith("$"), cancel
    zero = json.dumps(z) if quote.startswith('"') else z
    base = f'({quote} ({zero}))'
    reverse = f'({drop} {base})'
    nested = f'({quote} ({drop} ({quote} {reverse})))'
    test = image + '\n(transform "observe" (take (sample $v)) (make (answer $v)))\n'
    # Verify an ordinary substitution, a binder and the opposite
    # composition. The source law is one-sided.
    for original, value in [(nested, base), (reverse, reverse), (f'(n. ({quote} ({drop} n)))', '(x. x)')]:
        [row] = complete(binary, test, f'(sample {original})')
        same(one(row), one(f'(outcome (answer {value}))'))
    without = "\n".join(line for line in test.splitlines() if not line.startswith("(normal-cancel "))
    assert test.count("(normal-cancel ") == 1
    assert complete(binary, without, f'(sample {nested})') == [f'(outcome (answer {nested}))']


def membership(binary, folder, direct, judgments):
    specialized = [label_of(t[1]) for t in trees(direct) if t[0] == "transform"]
    assert sorted(specialized) == ["Human", "PollContinue", "PollExplore", "PollSelect"]
    assert direct.count("(absent (Task))") == 3
    assert all(f'(transform "{name}" ' in judgments for name in ("Member", "not:contains"))
    for phase, fresh, present in product(("Auto", "Focus"), ("Yes", "No"), (False, True)):
        task = "(Task)" if present else ""
        entry = f'(Poll) (Notice) (Fresh ({fresh})) (Phase ({phase})) {task}'
        if present:
            expected = "(Direct) (Focus) (Reset)"
        elif fresh == "Yes":
            expected = "(Select) (Auto) (Advance)"
        elif phase == "Focus":
            expected = "(Continue) (Focus) (Advance)"
        else:
            expected = "(Explore) (Auto) (Advance)"
        unique = f'(outcome (Notice) (Prepare {expected}))'
        assert complete(binary, direct, entry) == [unique], entry
        if present:
            changed = direct.replace("(absent (Task))", "")
            results = complete(binary, changed, entry)
            assert len(results) == 2 and unique in results, results

        row = '("Task")' if present else ''
        bag = f'("RoomBag" ("Notice") ("Poll") ("Phase" ("{phase}")) ("Fresh" ("{fresh}")) {row})'
        probe = Probe(binary, folder / f"{phase}-{fresh}-{present}", 30000, 25, None, "Member")
        for predicate, allowed in [("contains", present), ("not:contains", not present)]:
            goal = f'(goal ({predicate} {bag} ("Task")) (@ (answer yes)))'
            if allowed:
                probe.witness(predicate, judgments, goal)
            else:
                probe.require(predicate, judgments, goal, False)


def scopes(binary, folder):
    """A supplied body can use each assumption at the correct opening."""
    examples = ["ScopedSource", "ScopedTarget", "WrongLocal"]
    path = folder / "Bodies.module"
    original = ROOT / "tests/tcalc/theory_maps.module"
    extension = '''import "theory_maps.module" as maps
Module Bodies {
'''
    for name in examples:
        extension += f'''  Theory {name}() {{
    maps.{name}()
    Inferences {{ Fill . x:Mark, y:Mark | outer(x), inner(y) |- body(x,y); }}
  }}
'''
    for page, selected in [("Second", "y"), ("First", "x")]:
        extension += f'''  Theory {page}() {{
    maps.ScopedProofTarget()
    Terms {{ Other . |- "extra" : Mark; }}
    Inferences {{ Fill . x:Mark, y:Mark | remembered({selected}) |- bodyAt("Other"(),x,y,"Seed"()); }}
  }}
'''
    extension += '''  Theory WrongInner() {
    maps.ScopedSource()
    Inferences { Fill . x:Mark, y:Mark | outer(x), inner(x) |- body(x,y); }
  }
'''
    path.write_text(extension + '  theory ScopedSource()\n}\n')
    lib = f'(LCons {json.dumps(str(original.parent))} LNil)'
    requests = [f'(gslt:compile-transform {json.dumps(str(source))} "{name}" {lib})'
                for source in (original, path) for name in examples]
    pages = paired(binary, folder, requests)
    for name, initial, filled in zip(examples, pages[:3], pages[3:], strict=True):
        question = "(goal (finished) (@ (answer yes)))"
        probe = Probe(binary, folder / name, 40000, 25, None, name)
        probe.require("no-body", initial, question, False)
        if name == "WrongLocal":
            probe.require("different-variable", filled, question, False)
        else:
            result = probe.witness("both", filled, question)
            assert result.used["Fill"] == 1
    before, after, wrong_inner = paired(binary, folder, [
        f'(gslt:compile-transform {json.dumps(str(path))} "{name}" {lib})'
        for name in ("Second", "First", "WrongInner")])
    probe = Probe(binary, folder / "mixed", 40000, 25, None, "Fill")
    probe.require("wrong-inner", wrong_inner, question, False)
    ask = '(goal (proved ("Other")) (@ (answer yes)))'
    assert probe.witness("remembered", before, ask).used["Fill"] == 1
    probe.require("wrong-local", after, ask, False)


def named(binary, folder):
    """A local assumption about value must not suppress absence testing of named."""
    path = folder / "Names.module"
    text = 'import "undeclared_names.module" as source\nModule Names {\n'
    for page in ("Declared", "Undeclared"):
        text += f'''  Theory {page}() {{
    source.{page}()
    Inferences {{ Known . |- named("Foo"()); }}
  }}
  Theory Both{page}() {{
    {page}()
    Inferences {{ Extra . |- named("Bar"()); }}
  }}
'''
    path.write_text(text + '  theory Undeclared()\n}\n')
    lib = f'(LCons {json.dumps(str(ROOT / "tests/tcalc"))} LNil)'
    for selector in ("Declared", "Undeclared"):
        first, both = paired(binary, folder, [
            f'(gslt:compile-transform {json.dumps(str(path))} "{name}" {lib})'
            for name in [selector, "Both" + selector]])
        probe = Probe(binary, folder / selector, 40000, 25, None, "Compared")
        query = '(goal (value ("Cons" ("Word" ("Foo")) ("Word" ("Bar")))) (@ (answer yes)))'
        accepted = probe.witness("one", first, query)
        assert accepted.used["Compared"] and accepted.used["Known"]
        probe.require("two", both, query, False)
        probe.require("same", first, query.replace('"Bar"', '"Foo"'), False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    args.work.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=args.work.resolve()) as work:
        folder = Path(work)
        scopes(binary, folder)
        named(binary, folder)
        for file, selectors, names in [*PAGES, (POLL, ["", "IterPoll"], None)]:
            library = f'(LCons {json.dumps(str((ROOT / file).parent))} LNil)'
            cases = [f'{json.dumps(file)} {json.dumps(s)} {library}' for s in selectors]
            requests = [f'(gslt:compile-transform {case})' for case in cases]
            if file == POLL:
                requests += [f'(gslt:compile-transform-observing {case} (("contains" (0 1))))'
                             for case in cases]
            images = paired(binary, folder, requests)
            if file == POLL:
                for direct, reader in zip(images[:2], images[2:], strict=True):
                    membership(binary, folder, direct, reader)
            else:
                for image in images:
                    retraction(binary, image, names)
    print("Both hosts agreed on scoped and negative premises, 9 retractions and 2 polls with 8 bags each.")


if __name__ == "__main__":
    main()
