#!/usr/bin/env python3
"""Run authored scoped and collection rewrites through plain CeTTa."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess


def run(binary, *arguments):
    return subprocess.run([binary, *arguments], check=True, text=True, capture_output=True).stdout


def refuses_calls(binary, script, setup, request, record, part, call=None):
    """REQUEST asks about a submitted $record. HE evaluates an argument again, so a
    call left inside a record would run and could add equations for the checker.
    With a call in the place of PART the record is refused, and the call does not run.
    A request that reads its record, (parse $record), gets the text."""
    assert part in record, (part, record)
    record = record.replace(part, call or f"(if (== () (add-atom &self (called))) {part} {part})", 1)
    if "(parse $record)" in request:
        record = json.dumps(record, ensure_ascii=False)
    script.write_text(f"""{setup}
(: submit (-> Atom %Undefined%))
(= (submit $record) (case {request} (((gslt:refused $why $where) refused) ($answer $answer))))
!(submit {record})
!(collapse (match &self (called) yes))
""")
    for language in ("petta", "he"):
        answers = run(binary, "--lang", language, script).splitlines()[-2:]
        assert [answer.strip("[]") for answer in answers] == ["refused", "()"], (language, answers)


@dataclass(frozen=True)
class Case:
    module: str
    sort: str
    term: str
    rules: int
    frames: int
    outcomes: set[str]
    theory: str = ""
    cycle: bool = False
    free: str = "LNil"
    # A forbidden change of sort and its would-be normal form.
    excluded: tuple[str, str, str] | None = None


def check_endpoints(binary, declarations, case):
    """Replay the legal paths and rule out the crossed endpoint."""
    from guest_derivations import display, execute, forms

    source, target, additional = case.excluded
    before = declarations[-1]
    rules = "\n".join(declarations[:-1])
    for value in case.outcomes:
        goal = f"(prove {source} {before} ~>* {value})"
        witness, verdict = execute(binary, rules, goal, 100000)
        assert verdict.startswith("(proof proved "), (goal, verdict)
        [verified] = execute(binary, rules, goal[:-1] + " " + witness + ")", 100000)
        assert verified.startswith("(proof checked "), (goal, verified)
    [wrong] = execute(binary, rules, f"(prove {source} {before} ~>* {additional})", 100000)
    assert wrong.startswith("(proof refused "), wrong

    # Inverse QuoteDrop admits arbitrarily many representatives. The
    # finite paths above are independent of exhaustion of the edge set.
    if any(line.startswith("(equation ") for line in declarations):
        return
    [crossed] = execute(binary, rules, f"(prove (sorts {source} {target}) {before} ~>* {additional})", 100000)
    assert crossed.startswith("(proof refused "), crossed
    successors = execute(binary, rules, f"(successors {source} {before})", 100000)
    outgoing = execute(binary, rules, f"(outgoing {source} {before})", 100000)
    assert successors[-1].startswith("(successors complete "), successors
    assert outgoing[-1].startswith("(outgoing complete "), outgoing
    def canonical(value, scope=()):
        if isinstance(value, str):
            return f"^{scope.index(value)}" if value in scope else value
        if len(value) == 2 and isinstance(value[0], str) and value[0].endswith("."):
            return "lam", canonical(value[1], (value[0][:-1], *scope))
        return tuple(canonical(x, scope) for x in value)

    typed = {canonical(value) for _, value, _ in forms("\n".join(successors[:-1]))}
    edges = [claim for _, claim in forms("\n".join(outgoing[:-1]))]
    assert typed and typed == {canonical(claim[4]) for claim in edges if display(claim[1]) == source}
    assert {display(claim[1]) for claim in edges} == {source}
    for claim in edges:
        [checked] = execute(binary, rules, display(claim), 100000)
        assert checked.startswith("(proof checked "), checked


def compile_case(case, library, destination):
    path, entry, folder, subject, output = map(json.dumps, (case.module, case.theory, library, case.term, destination))
    return f'''!(let* (((gslt:language $lang) (gslt:read-module-in by-sort {path} {entry} (LCons {folder} LNil)))
      ((Compiled $rules $frames $text) (gslt:transform-language $lang))
      ($source (gslt:read-term (gslt:pattern-reader) $lang {subject}))
      ($input (gslt:transform-object-at $lang {case.sort} {case.free} $source))
      ($program (format-args "{{}}{{}}\\n" ($text $input)))
      ($written (fs:write {output} $program)))
    (compiled $rules $frames))'''


def literal_results(binary, modules, work, root):
    """Check the result sort even when no literal appears on the left."""
    from check_authored_judgments import compile_theory
    from guest_derivations import forms

    petri = json.dumps(str(modules / "Petri.module"))
    ambient = work / "ambient.tcalc"
    library = json.dumps(str(root / "lib/tcalc_gslt_modal_maps.metta"))
    script = work / "literal-results.metta"
    script.write_text(f'''!(import! &self {library})
(= (after-ab $value)
   (gslt:observe-transform-modal declared
     (at (stage {petri} "Petri") "Marking" ("MarkingBag" ("A") ("B")))
     (box (is (point "Marking" $value))) LNil 15000))
!(after-ab ("MarkingBag" ("C") ("D")))
!(after-ab ("MarkingBag" ("A") ("D")))
{compile_theory(modules / "AmbientComm.module", "", ambient)}
''')
    _, yes, no, compiled = forms(run(binary, script))
    assert yes[:2] == ("modal", "yes") and no[:2] == ("modal", "no"), (yes, no)
    assert compiled[0] == "compiled", compiled
    [out] = [row for row in forms(ambient.read_text()) if row[:2] == ("rewrite", '"Out"')]
    [reading] = out[2:]
    assert reading[1] == '"Proc"' and reading[4][0] == '"APar"', reading


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path, help="directory containing the OSLF language modules")
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    modules = options.modules.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    root = Path(__file__).resolve().parents[2]
    literal_results(binary, modules, work, root)
    source = str(modules / "FullLambda.module")
    growth = str(root / "tests/tcalc/context_growth.module")
    petri = str(modules / "Petri.module")
    pi = str(modules / "PiParallel.module")
    rho = str(modules / "Rho.module")
    carriers = str(root / "tests/tcalc/carrier_growth.module")
    term_sort = '(tbase "Term")'
    marking_sort = '(tbase "Marking")'
    proc_sort = '(tbase "Proc")'
    name_sort = '(tbase "Name")'
    guard_sort = '(tbase "Guard")'
    proc_bag = f'(tcoll bag {proc_sort})'
    guard_bag = f'(tcoll bag {guard_sort})'
    identity = '"App"("Lam"(^.#0), "Ok")'
    self_application = '"Lam"(^."App"(#0, #0))'
    zero = '"PZero"'
    channel = f'"NQuote"({zero})'
    receive = f'"PInput"({channel}, ^x."POutput"(x, {zero}))'
    send = f'"POutput"({channel}, {zero})'
    send_result = {'("POutput" ("NQuote" ("PZero")) ("PZero"))'}
    sent_bag = ('"Proc"', '(HashBag "Proc")',
                '((HashBag "Proc") ("POutput" ("NQuote" ("PZero")) ("PZero")))')
    exchange = ('"PiNu"(^c."PiNu"(^d. {{"PiInp"(c, ^y."PiNu"(^d."PiOut"(y,c)))}, '
                '"PiNil", {"PiOut"(c,d)}}))')
    exchanged = {'("PiNu" (c. ("PiNu" (d. ("PiNu" (d_. ("PiOut" d c)))))))'}
    # A flattening operation can view the entire process as its sole
    # member. It must still return a process after communication.
    raw_exchange = ('"Proc"', '(HashBag "Proc")', f'((HashBag "Proc") {next(iter(exchanged))})')
    select = '{"Ready", "Choice"({"Mark", "Quiet"}), "Ready", "Stop"}'
    record = {'("Record" ((HashBag "Proc") ("Ready")) ((HashBag "Guard") ("Quiet")))'}
    record_bag = ('"Proc"', '(HashBag "Proc")',
                  '((HashBag "Proc") ("Record" ((HashBag "Proc") ("Ready")) ((HashBag "Guard") ("Quiet"))))')
    cases = [
        Case(source, term_sort, identity, 1, 3, {'("Ok")'}),
        Case(source, term_sort, '"Lam"(^y."App"("Lam"(^x.y), "Ok"))', 1, 3, {'("Lam" (y. y))'}),
        Case(source, term_sort, '"Lam"(^x."App"("Lam"(^y."Lam"(^z.y)), x))', 1, 3,
             {'("Lam" (x. ("Lam" (z. x))))'}),
        Case(source, term_sort, f'"App"({self_application}, {self_application})', 1, 3, set(), cycle=True),
        Case(growth, term_sort, identity, 1, 3, {'("Ok")'}, theory="Initial"),
        Case(growth, term_sort, identity, 2, 3, {'("Ok")', '("Err")'}, theory="Extended"),
        Case(petri, marking_sort, '{"A", "B", "A"}', 2, 0, {'("MarkingBag" ("A") ("A") ("D"))'},
             excluded=('"Marking"', '(HashBag "Place")', '((HashBag "Place") ("A") ("A") ("D"))')),
        Case(petri, marking_sort, '{"A", "A"}', 2, 0, {'("MarkingBag" ("A") ("A"))'}),
        Case(pi, proc_sort, exchange, 1, 4, exchanged, excluded=raw_exchange),
        Case(pi, proc_sort, '"PiNu"(^c."PiNu"(^d. {{"PiOut"(d,c)}, "PiNil", {"PiInp"(c, ^y."PiNil")}}))',
             1, 4, {'("PiNu" (c. ("PiNu" (d. ("PiPar" ("PiInp" c (y. ("PiNil"))) ("PiOut" d c))))))'}),
        Case(rho, proc_sort, f'{{{receive}, "POutput"("NQuote"("PDrop"({channel})), {zero})}}',
             1, 3, send_result, excluded=sent_bag),
        Case(rho, proc_sort, f'{{{receive}, "POutput"("NQuote"({{}}), {zero})}}',
             1, 3, send_result, excluded=sent_bag),
        Case(rho, proc_sort, f'{{{receive}, "POutput"("NQuote"({send}), {zero})}}', 1, 3,
             {'("PPar" ("PInput" ("NQuote" ("PZero")) (x. ("POutput" x ("PZero")))) '
              '("POutput" ("NQuote" ("POutput" ("NQuote" ("PZero")) ("PZero"))) ("PZero")))'}),
        Case(rho, name_sort, f'"NQuote"({{{receive}, {send}}})', 1, 3,
             {'("NQuote" ("PPar" ("PInput" ("NQuote" ("PZero")) (x. ("POutput" x ("PZero")))) '
              '("POutput" ("NQuote" ("PZero")) ("PZero"))))'}),
        Case(carriers, proc_sort, select, 1, 0, record, theory="Initial", excluded=record_bag),
        Case(carriers, proc_sort, select, 1, 0, record, theory="Extended", excluded=record_bag),
        Case(carriers, proc_bag, select, 1, 0,
             {'((HashBag "Proc") ("Record" ((HashBag "Proc") ("Ready") ("Stop")) '
              '((HashBag "Guard") ("Quiet"))))'}, theory="Extended",
             excluded=('(HashBag "Proc")', '"Proc"',
                          '("Record" ((HashBag "Proc") ("Ready") ("Stop")) ((HashBag "Guard") ("Quiet")))')),
        Case(carriers, guard_sort, '{"Mark", "Quiet"}', 1, 0, {'("Mark")'}, theory="Extended"),
        Case(carriers, guard_bag, '{"Mark", "Quiet"}', 1, 0,
             {'((HashBag "Guard") ("Mark") ("Quiet"))'}, theory="Extended"),
        Case(carriers, proc_sort, '{"Ready", "Choice"({"Mark", g})}', 1, 0,
             {'("Record" ((HashBag "Proc")) ((HashBag "Guard") ((Free "Guard") "g")))'},
             theory="Extended", free='(LCons ("g" (tbase "Guard")) LNil)',
             excluded=('"Proc"', '(HashBag "Proc")',
                          '((HashBag "Proc") ("Record" ((HashBag "Proc")) ((HashBag "Guard") ((Free "Guard") "g"))))')),
        Case(carriers, proc_sort, exchange, 1, 5, exchanged, theory="PiExtended", excluded=raw_exchange),
    ]
    libraries = [root / "lib/tcalc_gslt.metta", root / "lib/tcalc_gslt_transform.metta"]
    script = [f'!(import! &self {json.dumps(str(library))})' for library in libraries]
    for i, case in enumerate(cases):
        script.append(compile_case(case, str(modules), str(work / f"case-{i}.tcalc")))
    wrong_fibre = json.dumps('"Choice"({"Stop"})')
    script.append(f'''!(let* (((gslt:language $lang) (gslt:read-module-in by-sort {json.dumps(carriers)} "Extended" (LCons {json.dumps(str(modules))} LNil)))
      ($source (gslt:read-term (gslt:pattern-reader) $lang {wrong_fibre})))
      (gslt:transform-object-at $lang {proc_sort} LNil $source))''')
    driver = work / "compile.metta"
    driver.write_text("\n".join(script) + "\n")
    observed = run(binary, driver).splitlines()
    compiled = [line for line in observed if line.startswith("(compiled ")]
    assert compiled == [f"(compiled {case.rules} {case.frames})" for case in cases], observed
    assert observed[-1] == '(gslt:refused "the object needs a formation at the requested sort" (tbase "Proc"))'
    for i, case in enumerate(cases):
        program = work / f"case-{i}.tcalc"
        declarations = program.read_text().splitlines()
        assert sum(line.startswith("(rewrite ") for line in declarations) == case.rules
        assert sum(line.startswith("(context ") for line in declarations) == case.frames
        assert sum(line.startswith("(equation ") for line in declarations) == (case.module == rho)
        result = run(binary, "--lang", "tcalc", program).splitlines()
        outcomes = {line[len("(outcome "):-1] for line in result if line.startswith("(outcome ")}
        expected = case.outcomes
        if case.excluded:
            check_endpoints(binary, declarations, case)
        assert outcomes == expected, (i, result)
        assert "(finished true)" in result[-1] and f"(cycle {str(case.cycle).lower()})" in result[-1], (i, result)
    initial = (work / "case-4.tcalc").read_text().splitlines()
    extended = (work / "case-5.tcalc").read_text().splitlines()
    assert initial[:-1] == extended[:-2] and initial[-1] == extended[-1]
    stage_witnesses = {}
    for stage, presentation, expected in (("initial", initial, {'("Ok")'}),
                                          ("extended", extended, {'("Ok")', '("Err")'})):
        path = work / f"{stage}-successors.tcalc"
        path.write_text("\n".join(presentation[:-1] + [f'(successors "Term" {presentation[-1]})', ""]))
        result = run(binary, "--lang", "tcalc", path).splitlines()
        assert result[-1].startswith("(successors complete "), result
        witnesses = {}
        for line in result[:-1]:
            value, sep, proof = line.removeprefix("(successor ").removesuffix(")").partition(" (witness ")
            assert sep, line
            witnesses[value] = "(witness " + proof
        assert witnesses.keys() == expected, (stage, result)
        stage_witnesses[stage] = witnesses
    for stage, presentation, goal, witness, expected in (
        ("lifted", extended, '("Ok")', stage_witnesses["initial"]['("Ok")'], "checked"),
        ("future", initial, '("Err")', stage_witnesses["extended"]['("Err")'], "invalid-witness"),
    ):
        replay = work / f"{stage}-successor.tcalc"
        replay.write_text("\n".join(presentation[:-1] + [f'(prove "Term" {presentation[-1]} ~> {goal} {witness})', ""]))
        assert run(binary, "--lang", "tcalc", replay).startswith(f"(proof {expected} "), stage
    initial = (work / "case-14.tcalc").read_text().splitlines()
    extended = (work / "case-15.tcalc").read_text().splitlines()
    extra = ('(collection "Join" ', '(result-sort "Join" ')
    assert initial == [line for line in extended if not line.startswith(extra)]
    pi_base = (work / "case-8.tcalc").read_text().splitlines()
    pi_extended = (work / f"case-{len(cases) - 1}.tcalc").read_text().splitlines()
    assert pi_base[-1] == pi_extended[-1]
    # ParCong applies to raw bags at the new sort. The unrelated Join
    # constructor was outside its lexical scope and stays inert.
    def frames(lines):
        assert not any(line.startswith('(rewrite "ParCong" ') for line in lines)
        return {line for line in lines if line.startswith("(context ")}

    assert frames(pi_base) < frames(pi_extended)
    assert frames(pi_extended) - frames(pi_base) == {'(context (HashBag "Guard") each)'}
    assert '(context "Join" each)' not in frames(pi_extended)
    assert all(line in pi_extended for line in pi_base)
    print("Authored scoped rewrites, declared conversion and typed carrier extensions passed.")


if __name__ == "__main__":
    main()
