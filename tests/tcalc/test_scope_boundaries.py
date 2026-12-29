#!/usr/bin/env python3
"""Pair scope diagnostics with local repairs. Check the original selector on each side."""
import argparse
import json
from pathlib import Path
import re
import tempfile

from test_gslt_diagnostics import invoke
from direct_observations import Probe, assumption
from transform_program import ROOT, trees

PAGES = ROOT / "tests/tcalc/modules/names"
CAPTURE = "a rewrite needs a declared capture at every occurrence"
EQUATION = "the sorts in this equation do not fit, or a name in it has none"
FRESH = "a binder argument disagrees with a local freshness condition"
REPEATED = "a rewrite pattern repeats a binder argument"
OUTSIDE = ("a condition names a binder that does not stand around it: a rewrite asks below binders "
           "only a step on a name and a test of all members")

# A replacement acts on the selected theory only. All other declarations,
# including its constructor interface, are kept byte for byte.
TESTS = {
    "NestedTests": {"NamelessNamed": (FRESH, '^y.p', '^.p')},
    "Places": {"Renamed": (FRESH, '^u.^v.z', '^x.^y.z'), "Lost": (FRESH, '^c.z', '^y.z')},
    "RightOnlyRest": {k: (CAPTURE, '...ys', '...xs') for k in ("Declared", "Undeclared")},
    "ScopeNames": {
        "StepInner": ("a variable of a premise stands below two binders of the same name",
                      '^w."Pair"', '^u."Pair"'),
    },
    "PlacesMore": {"BareArgument": ("an abstraction as an argument of an undeclared relation needs a sort",
                                    'Words() Rewrites', 'Words() Judgments { related(Name -> Term); } Rewrites')},
    "ScopedSources": {"MixedSlots": (CAPTURE, '^."Lam"(^a.p)', '^a."Lam"(^.p)')},
    "Slots": {
        "ShadowSame": (REPEATED, '^a.^a.p', '^a.^b.p'),
        "ShadowSameOther": (REPEATED, '^a.^a.p', '^a.^b.p'),
        "SwappedPartly": (CAPTURE, '^y.^c.p', '^y.^x.p'),
        "PartlyInner": (CAPTURE, '^c.^v.p', '^x.^v.p'),
        "PartlyInnerLaw": (EQUATION, '^c.^v.p', '^x.^v.p'),
        "MixOther": ("a rewrite binder argument has the wrong sort", '^c.p', '^y.p'),
        "MixOtherLaw": ("an equation binder argument has the wrong sort", '^c.p', '^y.p'),
    },
    "SlotsMore": {
        "ShadowOther": (CAPTURE, '^b.p', '^a.p'),
        "ShadowOtherLaw": (EQUATION, '^b.p', '^a.p'),
        "MixShadow": ("a rewrite binder argument has the wrong sort", '^a.^a.p', '^a.^b.p'),
        "MixShadowLaw": ("an equation binder argument has the wrong sort", '^a.^a.p', '^a.^b.p'),
    },
    "WrittenValues": {
        "InsideRenamed": (CAPTURE, '^b.p', '^y.p'),
        "SameTwice": ("the binders around a variable do not supply its arguments", '^x.^x.p', '^x.^y.p'),
    },
    "TestsOnValues": {"TakenBeside": ("a freshness test names the binder of a substitution", '^x.p a', '^z.p a')},
    "member_values": {"OpenBelowSame": ("a variable of a premise stands below two binders of the same name",
                                        'x ~> "Lam"(^z.p)', 'x ~> "Lam"(^w.p)')},
}


def repaired(text, cases):
    for selector, (_, before, after) in cases.items():
        declaration = re.compile(r'^  Theory ' + re.escape(selector) + r'\(\).*?(?=^  [Tt]heory |\Z)', re.M | re.S)
        [section] = declaration.findall(text)
        assert before in section, (selector, before)
        text = text.replace(section, section.replace(before, after), 1)
    return text


def external_row(binary, folder, name, page):
    """A free name at the row and a lexical name in the premise can share the spelling w."""
    folder.mkdir(exist_ok=True)
    probe = Probe(binary, folder / name, 10000, 8, None, name)
    free = '((Free "Name") "outside")'
    row = f'(row "related" (sorts "Term") (e. (tuple ("Var" {free}))))'
    premise = '(scope (sorts "Name") (x. (step "Term" ("Var" x) ("Pair" ("Var" x) ("Var" x)))))'
    source = '("Lam" (x. ("Var" x)))'
    body = '("Var" y)' if name == 'StepBoth' else '("Pair" ("Var" y) ("Var" y))'
    target = f'("Lam" (y. {body}))'
    query = f'(focus "Term" (e. {source}) (r. (@ (result (@apply r unit) {target}))))'
    endpoint = f'(transform "observe" (take (result $a $a) {row}) (make (answer yes)))'
    base = page + '\n' + endpoint + '\n'
    legal = base + row + '\n' + assumption(premise)
    witness = probe.witness('good', legal, query)
    assert '"Go"' in witness.steps and '"observation.hypothesis.1"' in witness.steps
    probe.require('missing-row', base.replace(row, "") + assumption(premise), query, False)
    probe.require('missing-premise', base + row, query, False)
    wrong = premise.replace('("Pair" ("Var" x)', f'("Pair" ("Var" {free})')
    probe.require('wrong-binder', base + row + '\n' + assumption(wrong), query, False)


def run(binary, work, language):
    commands = ['''!(import! &self "lib/tcalc_gslt_transform.metta")
!(import! &self fs)
(= (probe $path $name $target)
  (case (gslt:compile-transform $path $name LNil)
    (((Compiled $rules $frames $text)
      (let () (fs:write $target $text) (ok $name $rules $frames)))
     ($other $other))))''']
    jobs = []
    for page, cases in TESTS.items():
        original = (PAGES.parents[1] if page == "member_values" else PAGES) / f"{page}.module"
        fixed = work / original.name
        fixed.write_text(repaired(original.read_text(), cases))
        for name, (reason, _, _) in cases.items():
            dest = work / f"{page}.{name}.tcalc"
            jobs.append((page, name, reason, dest))
            for source in (original, fixed):
                filename = dest if source == fixed else dest.with_suffix(".bad")
                commands.append(f'!(println! (probe {json.dumps(str(source))} "{name}" {json.dumps(str(filename))}))')
    # A declared judgment still obeys its declared input scope. The
    # undeclared external row is independently typed in its own scope.
    original = PAGES / "ScopeNames.module"
    for name in ("StepBoth", "CallOutside"):
        # Check both the authored separation of the two names and the
        # row-local interpretation when both use the same spelling.
        shared = work / f"{name}.shared.module"
        same_name = repaired(original.read_text(), {name: (OUTSIDE, ", w:Name |", " |")})
        shared.write_text(repaired(same_name, {name: (OUTSIDE, "inner", "w")}))
        declared = work / f"{name}.module"
        declared.write_text(repaired(shared.read_text(),
                                     {name: (OUTSIDE, 'Rewrites {', 'Judgments { related(Term); } Rewrites {')}))
        for scope, positive in (("shared", shared), ("distinct", original)):
            dest = work / f"ScopeNames.{name}.{scope}.tcalc"
            jobs.append(("ScopeNames", name, OUTSIDE, dest))
            for source in (declared, positive):
                filename = dest if source == positive else dest.with_suffix(".bad")
                commands.append(f'!(println! (probe {json.dumps(str(source))} "{name}" {json.dumps(str(filename))}))')
    output = invoke(binary, "--lang", language, "--profile", "extended", "--no-results",
                    "-e", "\n".join(commands)).splitlines()
    assert len(output) == len(jobs) * 2, output[:10]
    failures = []
    for (page, name, reason, dest), bad, ok in zip(jobs, output[::2], output[1::2], strict=True):
        [negative] = trees(bad)
        [positive] = trees(ok)
        if (negative[:2] != ["gslt:invalid", json.dumps(reason)] or len(negative) != 3
                or dest.with_suffix(".bad").exists() or positive[:2] != ["ok", json.dumps(name)]
                or int(positive[2]) + int(positive[3]) == 0 or not dest.is_file()):
            failures.append((page, name, bad, ok))
            continue
        result = invoke(binary, "--lang", "tcalc", "--profile", "budget=100", dest)
        assert "(finished true)" in result, result[:180]
        if page == "ScopeNames" and name in ("StepBoth", "CallOutside"):
            external_row(binary, work / dest.stem, name, dest.read_text())
    if failures:
        raise AssertionError(failures)
    print(language, len(jobs), "scope diagnostics paired with loadable repaired declarations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    for dialect in ("petta", "he"):
        with tempfile.TemporaryDirectory(dir=args.work.resolve()) as folder:
            run(args.binary.resolve(strict=True), Path(folder), dialect)
