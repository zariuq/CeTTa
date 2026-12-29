#!/usr/bin/env python3
"""Exercise the applications that supply a fragment's missing terms or notation.

The standalone census keeps its own verdict. Here each caller must
both load and give a replayable witness using the supplied declaration.
"""
from argparse import ArgumentParser
import csv
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

from check_transform_corpus import APPLY, COMPILER, FIXTURES, directories
from direct_cases import CASES
from direct_observations import Probe, edge_question, labels, one
from guest_transform import render
from transform_program import ROOT


DELAY = '((definition "Delay" ("t") "^x.t"))'
REWRITE = "the sorts in this rewrite do not fit, or a name in it has none"
UNDECLARED = "an inference calls an undeclared judgment"


@dataclass(frozen=True)
class Application:
    source: str
    selectors: tuple
    consumer: str
    theory: str
    notation: str
    dependencies: tuple
    probes: tuple


def applications():
    folds = "tests/tcalc/indexed_folds.module"
    append = "tests/tcalc/indexed_append.module"
    data = ("", "Data")
    addition = CASES["module/IndexedNatVecAppend"]
    for file in ("tests/tcalc/modules/gslt/IndexedNatVecAppend.module",
                 "mettapedia/module/IndexedNatVecAppend.module"):
        yield Application(file, data, append, "Converted", "", ((REWRITE, '"AddZero"'),) * 2,
                          ((addition.label, addition.question),) * 2)
    for name, theory, dependency, selectors in [
            ("IndexedSearchTreeFold", "Search", ("unknown constructor in a scheme", '((lbl term "branch") "List")'),
             ("", "Search")),
            ("IndexedVectorTreeFold", "VectorTree", ("unknown sort in a scheme", '((lbl term "solved") "Answer")'),
             ("VectorTree",))]:
        case = CASES["module/" + name]
        observation = case.label, case.question
        yield Application(f"mettapedia/module/{name}.module", data, folds, theory, APPLY,
                          (dependency,) * 2, (observation,) * 2)
        yield Application(folds, selectors, folds, theory, APPLY,
                          ((REWRITE, '"FoldSolved"'),) * len(selectors), (observation,) * len(selectors))
    yield Application(folds, ("Notation",), folds, "Notation", DELAY, ((REWRITE, '"KeepOuter"'),),
                      (("KeepOuter", '(prove "Answer" ("Start") ~> ("Hold" (x. (y. x))))'),))
    yield Application("mettapedia/examples/IndexedTabulate.module", data,
                      "mettapedia/examples/IndexedTabulateApplication.module", "NaturalTables", "",
                      (("unknown sort in a scheme", '((lbl term "Fin") "Nat")'),) * 2,
                      (("Constant", '(prove ("Vec" ("Nat") ("Succ" ("Zero"))) ("OneVector") ~> '
                                    '("Tabulate" ("Succ" ("Zero")) (i. ("Zero"))))'),) * 2)
    for file in ("langdef/lean/LeanComputation.module", "mettapedia/module/LeanComputation.module"):
        term = '("lean:sort" ("lean:zero"))'
        yield Application(file, ("Typing", "Computation"), file, "Kernel", "",
                          ((UNDECLARED, '"stays"'), (UNDECLARED, '"way"')),
                          (("StaysSort", f"(stays {term})"),
                           ("WayCompared", f'(way {term} {term} {term} ("Asked") ("Compared"))')))


def compile_application(options, job, base):
    def path(source):
        if source.startswith("mettapedia/"):
            return options.gslt_source / source.removeprefix("mettapedia/")
        return ROOT / source

    src, app = path(job.source), path(job.consumer)
    library = directories(list(dict.fromkeys([src.parent, app.parent, options.gslt_source / "module",
                                                options.gslt_source / "examples"])))
    target = base.with_suffix(".tcalc")
    command = "gslt:compile-transform-using-notation" if job.notation else "gslt:compile-transform"
    program = f'({command} "{app}" "{job.theory}" {library} {job.notation})'
    script = [f'!(import! &self "{COMPILER}")', '!(import! &self fs)']
    for selection in job.selectors:
        script.append(f'!(println! (gslt:compile-transform "{src}" "{selection}" {library}))')
    script.append(f'''!(println! (case {program}
  (((Compiled $rules $n $text) (let () (fs:write {json.dumps(str(target))} $text) (built $rules $n)))
   ($bad $bad))))''')
    entry = base.with_suffix(".metta")
    entry.write_text("\n".join(script))
    result = subprocess.run([options.binary, "--lang", options.language, "--profile", "extended",
                             "--no-results", entry], cwd=ROOT, timeout=options.timeout,
                            text=True, capture_output=True)
    assert result.returncode == 0 and not result.stderr, result.stderr[-350:]
    *raw, completed = result.stdout.splitlines()
    for line, (why, detail) in zip(raw, job.dependencies, strict=True):
        assert line == f'(gslt:invalid "{why}" {detail})', (job.source, line[:300])
    status, n, frames = one(completed)
    assert status == "built" and int(n) > 0, (job.consumer, completed[:300])
    page = target.read_text()
    issued = labels(page, int(n) + int(frames))
    if job.theory == "Kernel":
        assert {"SteppedStays", "StaysSort", "AtMet", "WayCompared"} <= set(issued)
    return page, issued


def exercise(options, job, folder, report):
    page, issued = compile_application(options, job, folder / "program")
    for i, (selector, (reason, data), (label, claim)) in enumerate(
            zip(job.selectors, job.dependencies, job.probes, strict=True)):
        assert label in issued
        probe = Probe(options.binary, folder / str(i), options.budget, options.timeout, None, label)
        if claim.startswith("(prove "):
            receiver = page + '\n(transform "endpoint" (take (observation.result $v $v)) (make (answer yes)))\n'
            query = edge_question(one(claim))
        else:
            receiver = page
            query = f"(goal {claim} (@ (answer yes)))"
        found = probe.witness("application", receiver, query)
        assert json.dumps(label) in found.steps, (claim, found.steps)
        forged = found.steps.replace(json.dumps(label), '"NoSuchSource!"', 1)
        probe.invalid("wrong-citation", receiver, query, forged)
        if claim.startswith("(prove "):
            changed = one(claim)
            changed[4] = ['"Unrelated"']
            probe.invalid("wrong-endpoint", receiver, edge_question(changed), found.steps)
        key = job.source + ("#named:" + selector if selector else "#default:")
        report.writerow((key, reason, data, job.consumer, job.theory, job.notation, len(issued), label, found.steps))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("gslt_source", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--language", choices=["petta", "he"], default="petta")
    parser.add_argument("--budget", type=int, default=40000)
    parser.add_argument("--timeout", type=int, default=300)
    options = parser.parse_args()
    options.binary = options.binary.resolve(strict=True)
    options.gslt_source = options.gslt_source.resolve(strict=True)
    options.work = options.work.resolve()
    options.work.mkdir(exist_ok=True, parents=True)
    seen = set()
    with (options.work / "applications.tsv").open("w") as stream:
        report = csv.writer(stream, delimiter="\t")
        report.writerow(("key", "standalone_reason", "detail", "consumer", "theory", "notation",
                         "transforms", "source_step", "checked_witness"))
        for index, job in enumerate(applications()):
            folder = options.work / str(index)
            folder.mkdir(exist_ok=True)
            exercise(options, job, folder, report)
            stream.flush()
            print(job.source, job.theory, len(job.selectors))
            for selector in job.selectors:
                assert (job.source, selector) not in seen
                seen.add((job.source, selector))
    assert len(seen) == 18
    print("18 supplied applications were checked. Standalone dependencies are recorded separately.")


if __name__ == "__main__":
    main()
