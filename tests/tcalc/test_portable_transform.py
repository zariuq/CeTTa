#!/usr/bin/env python3
"""Read the four portable language cores through the normal Transform compiler.

The package parser and client executables are separate exports. The ordinary
compiler checks the typed core and emits its equations and rewrites.
"""
import argparse
import json
from pathlib import Path
import tempfile

from guest_transform import NO_RUN, run, verify
from test_gslt_diagnostics import invoke
from transform_program import trees

CORES = {
    "CHR": ("langdef/lang/CHR.module", 21, 36, 0, 0),
    "Datalog": ("langdef/lang/Datalog.module", 73, 142, 0, 2),
    "RegexClass": ("langdef/regex/RegexClass.portable.module", 3, 9, 11, 0),
    "RegexExtended": ("langdef/regex/RegexExtendedCompiler.portable.module", 1, 71, 99, 0),
}


def compile_cores(binary, folder, dialect):
    script = ['''!(import! &self "lib/tcalc_gslt_transform.metta")
!(import! &self fs)
(= (probe $path $out)
   (let* (($module (module:read-file ModulePortableV1 $path $path))
          ((LanguageDefV2 $title $sorts $terms $laws $steps) (module:core $module "core")))
     (case (gslt:compile-transform $path "" LNil)
       (((Compiled $rules $frames $text)
         (let () (fs:write $out $text)
           (compiled $path (gslt:length $sorts) (gslt:length $terms)
                     (gslt:length $laws) (gslt:length $steps) $rules $frames)))
        ($other $other)))))''']
    files = {}
    for key, (path, *_) in CORES.items():
        dest = folder / f"{dialect}-{key}.tcalc"
        script.append(f'!(println! (probe {json.dumps(path)} {json.dumps(str(dest))}))')
        files[key] = dest
    lines = invoke(binary, "--lang", dialect, "--profile", "extended", "--no-results",
                   "-e", "\n".join(script)).splitlines()
    assert len(lines) == len(files), lines
    programs = {}
    for (name, file), reply in zip(files.items(), lines, strict=True):
        [row] = trees(reply)
        source, *numbers = CORES[name]
        assert row[:2] == ["compiled", json.dumps(source)], reply[:320]
        types, constructors, laws, rewrites, rules, frames = map(int, row[2:])
        assert [types, constructors, laws, rewrites] == numbers, reply
        text = file.read_text()
        forms = trees(text)
        assert all(f[0] in ("step", "native-binder", "transform") for f in forms)
        names = [f[1] for f in forms if f[0] == "transform"]
        assert len(names) == len(set(names)) == rules + frames
        if not laws and not rewrites:
            assert name == "CHR" and not names and forms, reply
        else:
            assert len(names) >= laws + rewrites > 0, reply
        # The reader must also accept the header-only core.
        loaded = invoke(binary, "--lang", "tcalc", "--profile", "budget=100", file)
        assert "(finished true)" in loaded and "(cycle false)" in loaded, loaded[:280]
        programs[name] = text
        print(f"{dialect} {name} has {laws} equations, {rewrites} rewrites, {len(names)} transforms")
    return programs


def membership(binary, program):
    a = '((Free "DlGroundAtomData") "premise")'
    b = '((Free "DlGroundAtomData") "conclusion")'
    known = f'("FactStore" ((HashSet "DlGroundAtomData") {a}))'
    empty = '("FactStore" ((HashSet "DlGroundAtomData")))'
    ident = '((Free "DlClauseOrdinal") "index") ((Free "DlGrounding") "assignment")'
    body = f'("GroundBody" ((Vec "DlGroundAtomData") {a} {a}))'
    rule = f'("GroundRule" {ident} {b} {body})'
    result = f'("GroundApplied" ("GroundKey" {ident} {body}) ("FactStore" ((HashSet "DlGroundAtomData") {a} {b})))'
    for label, inputs, want, visits in [
        ("Membership", [f'("HasFact" {known} {v})' for v in (a, b)], '("FactPresent")', 1),
        ("ApplyInstance", [f'("ApplyGround" {rule} {store})' for store in (known, empty)], result, 2),
    ]:
        test = program + f'\n(transform "accept" (take (validate {want})) (make (answer yes)))\n'
        positive, negative = [f'(focus "DlInference" (e. {v}) (r. (@ (validate (@apply r unit)))))'
                              for v in inputs]
        answer = run(binary, test, positive, 45000, record=True)
        assert answer.answer == "yes" and answer.used[label] and answer.used["Membership"] == visits, answer
        assert not verify(binary, test, positive, answer, 45000)
        missing = run(binary, test, negative, 45000, first=True)
        assert missing.fault == NO_RUN, missing


def equation(binary, program, sort, value, target, label, index):
    # The equational closure has arbitrarily long paths. Check the named
    # one-step successor directly and reject a different label at that index.
    call = f'(exchange (e. "{sort}") (e. {value}) (r. (@ (answer (@apply r unit)))))'
    steps = f'(steps ({index} "reading.equality.forward.0.{label}"))'
    found = run(binary, program, call, 10000, replay=steps)
    assert not found.fault and found.answer == target, found
    bad = run(binary, program, call, 10000, replay=steps.replace(label, "no-such-law"))
    assert bad.fault and not bad.answer and bad.status not in ("budget", "timeout"), bad


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    args.work.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=args.work.resolve()) as folder:
        programs = compile_cores(binary, Path(folder), "petta")
        assert compile_cores(binary, Path(folder), "he") == programs
        membership(binary, programs["Datalog"])
        x = '((Free "RegexClass") "operand")'
        equation(binary, programs["RegexClass"], "RegexClass",
                 f'("re:class-union" ("re:class-empty") {x})', x, "class-union-empty-left", 2)
        x = '((Free "ReValue") "operand")'
        result = f'("re:code" ("re:root") ("LCons" ("re:match" ("re:end")) ("re:emit" {x} ("re:end") ("re:root"))))'
        equation(binary, programs["RegexExtended"], "ReValue", f'("re:compile" {x})', result, "compile", 1)
    print("Both hosts agree, Datalog membership and rule application and both regex exchanges checked")


if __name__ == "__main__":
    main()
