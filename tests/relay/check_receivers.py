"""Data calls into installed dialect libraries and witnessed module steps."""
import argparse
import json
from pathlib import Path

from check_dialects import MODES, ROOT, expect, parse_sexprs, render, run

IMPORT = "!(import! &self (library receiver))\n"
FULL = (ROOT / "tests/tcalc/modules/gslt/FullLambda.module").read_text()
IDENTITY = '"App"("Lam"(^x.x),"Ok")'
TOOL = ROOT / "tools/module_steps.metta"


def libraries(binary):
    [pairs] = run(binary, "petta", """!(import! &self (library lib_combinatorics))
!(choose2l (4 2 2 1))""")
    expect("direct PeTTa", pairs, "((4 2) (4 2) (2 2) (4 1) (2 1) (2 1))")
    [div] = run(binary, "he", """!(import! &self (library math))
!(let* (($q (math.floor-div -23 5)) ($r (math.floor-mod -23 5))) (DivMod $q $r))""")
    expect("direct HE", div, "(DivMod -5 2)")
    for lang in MODES:
        example = ROOT / "examples/relay/observations/library_calls.metta"
        expect(lang, run(binary, lang, example), ["((1 1) (1 4) (1 4))", "(Pairs ())",
               div, "(Outside data)", "(DivMod 1 3)", "local"])
        rows = run(binary, lang, IMPORT + """
(= (choose2l $xs) mine)
(= (math.floor-div $x $y) mine)
(= (receive $topic $data) mine)
(= (DivMod $q $r) forged)
!(receiver:ask (petta combinatorics) pairs (4 2 2 1))
!(receiver:ask (he division) divmod (-23 5))
!(receiver:ask (petta combinatorics) pairs (1 $x))
!(receiver:ask (petta combinatorics) pairs ((+ 3 4) 8))
!(receiver:ask (petta combinatorics) pairs (+ 1 2))
!(receiver:ask (he division) divmod (7 0))
!(receiver:ask (he division) other (4 5))
!(receiver:ask (he combinatorics) pairs (1 2))
!(receiver:ask (petta division) divmod (1 2))
!(receiver:ask (petta combinatorics) pairs (1 2))
!(math.floor-div 5 2)
!(choose2l (1 1 4))
!(+ 40 2)""")
        expect(lang, rows, [pairs, div, "(Outside data)", "(Outside data)", "(Outside data)",
                            "(Outside divisor)", "(Outside operation)", "(Outside receiver)",
                            "(Outside receiver)", "((1 2))", "mine", "mine", "42"])


def caller_equations(binary):
    # Literal and equational reads coexist on the same live Space. The
    # library call sees its own definitions, then the host can revise its own.
    for lang in ("he", "petta"):
        yes, no = ("True", "False") if lang == "he" else ("true", "false")
        observed = run(binary, lang, """!(import! &self (library receiver))
(=e red crimson)
(item crimson)
!(match &self (item red) plain)
!(eq:match &self (item red) by-equality)
!(eq:same &self red crimson)
!(== (box red) (box crimson))
!(eq:same &self (box red) (box crimson))
!(receiver:ask (petta combinatorics) pairs (1 1 4))
!(match &self (item $x) (raw $x))
!(remove-atom &self (=e red crimson))
!(eq:same &self red crimson)
!(eq:match &self (item red) stale)""")
        expect(lang, observed, ["by-equality", yes, no, yes, "((1 1) (1 4) (1 4))",
                               "(raw crimson)"] + ([yes] if lang == "petta" else []) + [no])


def request(source, subject, budget=1000, name="FullLambda", sort="Term"):
    return (f'!(receiver:ask (petta module) {json.dumps(name)} '
            f'(Outgoing {json.dumps(source)} {json.dumps(sort)} {json.dumps(subject)} {budget}))')


def edges(row, status="Complete"):
    [result] = parse_sexprs(row)
    expect(row, render(result[0]), status)
    if status == "Pending":
        expect(row, render(result[2]), "unfinished")
    expect(row, render(result[-1][0]), "work")
    answers = []
    for edge, (prove, sort, source, arrow, target, proof) in result[1]:
        expect(row, [render(x) for x in (edge, prove, sort, arrow, proof[0])],
               ["edge", "prove", '"Term"', "~>", "witness"])
        answers.append((render(proof[1][1]), render(target)))
    return answers, result[-1][1]


def steps(binary):
    other = FULL.replace("[argument/#0]body", '"Err"')
    two = FULL.replace('~> [argument/#0]body;', '~> [argument/#0]body;\n'
                       '      "Other" . argument:Term |- "App"("Lam"(^.body), argument) ~> "Err";')
    imported = (ROOT / "tests/tcalc/modules/gslt/refused_import.module").read_text()
    calls = [request(FULL, IDENTITY), request(other, IDENTITY), request(two, IDENTITY),
             request(FULL, '"App"("Lam"(^a."Lam"(^b.a)),"Ok")'),
             request(FULL, '"App"("Lam"(^x."Lam"(^x.x)),"Ok")'),
             request(FULL, '"Ok"'), request(FULL, IDENTITY, 1),
             request(FULL, IDENTITY, 0), request(FULL, '"Missing"'),
             request(FULL, IDENTITY, name="Missing"), request(imported, IDENTITY, name="Importing"),
             request(FULL, "???"), request("Module ???", IDENTITY),
             '!(receiver:ask (petta module) "FullLambda" (str:concat "Module " "???"))',
             request(FULL, '"App"("Lam"(^x."Lam"(^y.z)),"Ok")'),
             request(FULL, '"Lam"(^x."App"("Lam"(^y.x),x))'),
             request(FULL, '"App"("Lam"(^.#0),"Ok")')]
    expected = [('"Beta"', '("Ok")')]
    for lang in MODES:
        rows = run(binary, lang, IMPORT + "\n".join(calls))
        expect(lang, len(rows), len(calls))
        expect(lang, edges(rows[0])[0], expected)
        expect(lang, edges(rows[1])[0], [('"Beta"', '("Err")')])
        both, work = edges(rows[2])
        expect(lang, both, expected + [('"Other"', '("Err")')])
        expect(lang, edges(rows[3])[0], [('"Beta"', '("Lam" (lam ("Ok")))')])
        expect(lang, edges(rows[4])[0], [('"Beta"', '("Lam" (lam ^0))')])
        expect(lang, edges(rows[5])[0], [])
        expect(lang, rows[6:-2], ["(Pending () unfinished (work 1))", "(Pending () budget (work 0))",
               "(Unadmitted formation)", '(Unadmitted "an unknown theory")', "(Unadmitted imports)",
               "(Malformed term)", "(Malformed syntax 7)", "(Outside data)", "(Unadmitted formation)"])
        expect(lang, edges(rows[-2])[0], [('"Beta"', '("Lam" (lam ^0))')])
        [under] = parse_sexprs(rows[-2])
        expect("under the binder", render(under[1][0][1][-1][1][2]), "(at 0 0)")
        expect(lang, rows[-1], rows[0])
        [cut] = run(binary, lang, TOOL, inputs=(two, "FullLambda", "Term", IDENTITY, str(work - 1)))
        seen, spent = edges(cut, "Pending")
        expect(lang, spent, work - 1)
        if not seen or seen != both[:len(seen)]:
            raise AssertionError((lang, "lost partial edges", cut))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, required=True)
    exe = parser.parse_args().binary.resolve()
    libraries(exe)
    caller_equations(exe)
    steps(exe)
    print("Three callers, PeTTa and HE library isolation, module edits, binders and partial steps passed")
