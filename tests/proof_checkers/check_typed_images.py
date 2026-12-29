#!/usr/bin/env python3
"""Exercise the actual Transform entry and proof-receiving image of each checker."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tcalc"))

from check_transform_allowances import run
from check_typed_sessions import run as ask_session
from transform_program import ROOT, trees


def answer(command, program, request, expected=True):
    rows, complete, work = run(command, program, request, 200000)
    actual = [atom[1:] for outcome in rows for atom in outcome if atom[0] == "answer"]
    assert complete and actual == ([["yes"]] if expected else []), (request, complete, actual, work)
    return work


def hol(command, program):
    kind, p, q = '("Bool")', '("P")', '("Q")'
    ident = f'("Abs" {kind} {kind} (x. x))'
    proof = f'("proof:ABS" {kind} (x. ("seen" key label (cons x nil))))'
    call = f'(goal (equal {proof} ("Fun" {kind} {kind}) {ident} {ident}) (@ (answer yes)))'
    grant = f'(grant key label (x. (equal {kind} x x)))'
    answer(command, program, grant + call)
    answer(command, program, call, False)
    answer(command, program, grant.replace("key", "other") + call, False)
    answer(command, program, f'(grant key label (equal {kind} {p} {p}))' + call, False)
    for result, valid in ((p, True), (q, False)):
        answer(command, program, f'(goal (equal ("proof:REFL" $A $x) {kind} {p} {result}) (@ (answer yes)))', valid)
        redex = f'("Comb" {kind} {kind} {ident} {p})'
        beta = '("proof:BETA" $A $B (x. (@apply $f x)) $a)'
        answer(command, program, f'(goal (equal {beta} {kind} {redex} {result}) (@ (answer yes)))', valid)
    # Both parents are available. Each child's additional assumption
    # still has to be the one discharged by the enclosing inference.
    available = f'(grant key left (theorem {p})) (grant key right (theorem {q}))'
    for left in (p, q):
        for right in (p, q):
            child = (f'("proof:DEDUCT_ANTISYM_RULE" {q} '
                     f'(h. ("requires" h (theorem {left}) ("seen" key left))) '
                     f'(g. ("requires" g (theorem {right}) ("seen" key right))))')
            answer(command, program, f'{available} (goal (equal {child} {kind} {p} {q}) (@ (answer yes)))',
                   (left, right) == (q, p))


def mm0(binary, command, source):
    # The same collection pass used by the reader supplies the actual
    # constructors, definitions and typed frames of the library.
    with tempfile.TemporaryDirectory(dir=source.parent) as folder:
        target = Path(folder) / "checked.tcalc"
        script = f'''!(import! &self "lib/mm0_session.metta")
!(let* ((true (mm0-session:begin))
         (done (mm0:each-decl (mm0-session:source-parser) (File "tests/mm0/computed_kernel/small.mmu") mm0-session:collect))
         (($adds $_places) (mm0-session:collect-adds 0 (get-state &mm0-session:add-len)))
         ((typed $program $_signature) (checker:configured (checker:definition {json.dumps(str(source))}) $adds "")))
   (fs:write {json.dumps(str(target))} $program))'''
        p = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "-e", script],
                           cwd=ROOT, timeout=30, text=True, capture_output=True)
        assert not p.returncode and not p.stderr and target.exists(), p
        program = target.read_text()

    def convert(left, right, steps, valid):
        sort = '("sort wff")'
        path = 'nil'
        for way, name, fields, after in reversed(steps):
            place = 'nil'
            for i in reversed(fields):
                place = f'(site {i} {place})'
            path = f'(edges ({way} "{name}" {place} {after}) {path})'
        proof = f'("proof:Conversion" ("seen" key parent) ("equality" {sort} {left} {right} {path}))'
        query = f'(grant key parent (theorem {sort} {left})) (goal (theorem {proof} {sort} {right}) (@ (answer yes)))'
        answer(command, program, query, valid)

    a, b = '("tru")', '("al" (x. ("eq" x x)))'
    convert(a, a, [], True)
    convert(a, b, [], False)
    convert(a, b, [("forward", "tru", [], b)], True)
    convert(b, a, [("forward", "tru", [], a)], False)
    l, r = f'("im" {b} {b})', f'("im" {a} {b})'
    convert(l, r, [("reverse", "tru", [0], r)], True)
    convert(l, r, [("reverse", "tru", [1], r)], False)
    changed = f'("im" {a} {a})'
    convert(l, changed, [("reverse", "tru", [0], changed)], False)
    start = '("al" (x. ("not" ("al" (y. ("not" ("eq" y x)))))))'
    middle = '("al" (x. ("ex" (y. ("eq" y x)))))'
    end = '("al" (x. ("some" x)))'
    first = ("reverse", "ex", [0, 0], middle)
    second = ("reverse", "some", [0, 0], end)
    convert(start, end, [first, second], True)
    convert(start, end, [first, ("reverse", "some", [0, 0], middle)], False)


def publication(binary, source):
    # The proof of first is valid. In the altered file the second proof
    # supplies a proposition where a proof of P -> P was required.
    valid = ROOT / "tests/lean/computed_kernel/files/theorems.ndjson"
    with tempfile.TemporaryDirectory(dir=source.parent) as folder:
        invalid = Path(folder) / "changed.ndjson"
        data = valid.read_text().splitlines()
        last = json.loads(data[-1])
        assert last["thm"]["value"] == 2 and last["thm"]["name"] == 3
        last["thm"]["value"] = 1
        data[-1] = json.dumps(last, sort_keys=True, separators=(",", ":"))
        invalid.write_text("\n".join(data) + "\n")
        script = f'''!(import! &self "lib/lean_session.metta")
!(change-state! &checker:budget 30000)
!(lean-session:use-reader "json")
(= (probe $path)
   (let* (($program (checker:definition {json.dumps(str(source))}))
          ((Checked $state $_ $_1 $_2 $_3) (lean-session:check-by Session $program (File $path)))
          ($s (get-state &checker:session))
          ((cons asked (cons $before $_4)) (tcalc:ask $s inspect (issued (of in 2))))
          ((cons asked (cons $after $_5)) (tcalc:ask $s inspect (issued (of in 3)))))
     (probe-result $state $before $after)))
!(probe {json.dumps(str(valid))})
!(probe {json.dumps(str(invalid))})'''
        proc = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "-e", script],
                              text=True, capture_output=True, timeout=50, cwd=ROOT)
        assert not proc.returncode and not proc.stderr, proc
        good, bad = [row for row in trees(proc.stdout) if isinstance(row, list) and row[0] == "probe-result"]
        assert good == ["probe-result", ["Stated", "3"], "answered", "answered"], good
        assert bad[1][1:3] == ["2", "14"] and bad[2:] == ["answered", "empty"], bad
        print("An unproved declaration published no entry and left the previous theorem available")


def reader_hosts(binary, folder):
    """The same chart and readback run in both library dialects."""
    with tempfile.TemporaryDirectory(dir=folder) as temp:
        images = []
        for dialect in ("petta", "he"):
            dest = Path(temp) / f"{dialect}.reader"
            source = f'''!(import! &self "lib/checker_session.metta")
!(import! &self "lib/tcalc_gslt_texts.metta")
!(let* (($syntax (checker:syntax {json.dumps(str(HERE / "texts/Small.module"))} "Programs" "Program"))
        ($program (gslt:compile-texts $syntax))
        ($_ (fs:write {json.dumps(str(dest))} $program)) ($s (tcalc:open $program ""))
        ($tree (tcalc:read-text $s "x = 5;" token)) ($miss (tcalc:read-text $s "x 1 = ;" token))
        ($word (tcalc:read-text $s "x = é?;" token)))
   (println! (answers $tree $miss $word)))'''
            proc = subprocess.run([binary, "--lang", dialect, "--no-results", "-e", source],
                                  cwd=ROOT, timeout=30, text=True, capture_output=True)
            assert not proc.returncode and not proc.stderr, proc
            expected = ('(answers (Tree (Program ((Assign (token "Name" "x") (Number (token "Digits" "5")))))) '
                        '(NoTree 2 ((Word "="))) (NoWord 6))')
            assert proc.stdout.strip() == expected, (dialect, proc.stdout)
            images.append(dest.read_bytes())
        assert images[0] == images[1]
        assert all(t[0] in {"step", "space", "transform", "scan", "root", "follows", "arc"}
                   for t in trees(images[0].decode()))
        print("Both hosts compiled the same chart and agreed on the tree and error positions")


def confirmation(binary, command, dest, program):
    # The first projected value is A. Only B proves the enclosing clause.
    # A tag on the wrong input, or a suspended later branch, cannot stand
    # for evidence that there is no solution.
    query = '(nested ("A"))'
    answer(command, program, f'(goal {query} (@ (answer yes)))', False)
    answer(command, program, f'(confirm {query} (@ (answer yes)))')
    answer(command, program, '(confirm (projected ("A") ("B")) (@ (answer yes)))')
    for test in ('(nested ("B"))', '(excluded ("A"))'):
        rows, complete, work = run(command, program, f'(confirm {test} (@ (answer yes)))', 20000)
        assert complete and rows == [[["empty"]]], (test, complete, rows, work)

    def call(test, verdict):
        return f'ask (s) t {test}', f'(asked {verdict} (terms t 1))'

    tests = [call(query, "answered"), call('(nested ("B"))', "empty"),
             call('(excluded ("A"))', "empty"), call('(excluded ("B"))', "answered"),
             call('(against ("A"))', "empty"),
             ('given (s) available (needs ("B"))', '(given available)'),
             call('(against ("A"))', "answered"), call('(against ("B"))', "empty")]
    ask_session(binary, dest, tests, again=20000)
    ask_session(binary, dest, [call(query, "undecided")], again=0)
    ask_session(binary, dest, [call('(undecided ("A"))', "undecided")], again=5000)


def extensions(binary, command, folder):
    """Late declarations may introduce a dependency on an enclosing assumption."""
    with tempfile.TemporaryDirectory(dir=folder) as temp:
        def compile_page(strategy):
            output = Path(temp) / f"{strategy}.tcalc"
            build = [binary, "--lang", "petta", "--profile", "extended", "--no-results",
                     ROOT / "tools/compile_module.metta", "--signature", str(output) + ".signature", output,
                     HERE / "open.module", "Commands", strategy]
            proc = subprocess.run(build, cwd=ROOT, timeout=30, text=True, capture_output=True)
            assert not proc.returncode and not proc.stderr and output.exists(), proc
            program = output.read_text()
            confirmation(binary, command, output, program)
            return output, program

        dest, program = compile_page("Answers")
        compile_page("Metered")
        script = f'''!(import! &self "lib/checker_session.metta")
!(let $def (checker:definition {json.dumps(str(dest))}) (checker:open $def ()))
(= (ask-now $q) (let $s (get-state &checker:session) (tcalc:ask $s replies $q)))
!(ask-now (asked ("A") ("A")))
!(let $s (get-state &checker:session)
   (tcalc:given $s rule (sequent (context (binding @1 "T") (given (known @1))) (needs @1))))
!(ask-now (asked ("A") ("A")))
!(ask-now (asked ("A") ("B")))
!(ask-now (needs ("A")))
!(ask-now (sequent (context (given (known ("A")))) (needs ("A"))))
!(ask-now (needs ("A")))'''
        proc = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "-e", script],
                              cwd=ROOT, text=True, capture_output=True, timeout=20)
        assert not proc.returncode and not proc.stderr, proc
        replies = [row for row in trees(proc.stdout) if isinstance(row, list)]
        assert replies[1] == ["given", "rule"] and len(replies) == 7, replies
        assert [row[1] for row in replies if row[0] == "asked"] == [
            "empty", "answered", "empty", "empty", "answered", "empty",
        ], replies
    # Compare proper universal instantiation with a captured constant.
    reflexive = '(registry "equal" (cons (bind (x. (line (fields x x) nil))) nil))'
    for argument, valid in (("x", True), ('("B")', False)):
        premise = f'(all (x. (need "equal" (fields x {argument}))))'
        line = f'(registry "universally" (cons (line (fields ("A")) (cons {premise} nil)) nil))'
        answer(command, program + reflexive + line, '(goal (universally ("A")) (@ (answer yes)))', valid)
    for argument, valid in (('("A")', True), ('("B")', False)):
        premise = f'(assuming "known" (fields ("A")) (need "known" (fields {argument})))'
        line = f'(registry "universally" (cons (line (fields ("A")) (cons {premise} nil)) nil))'
        answer(command, program + line, '(goal (universally ("A")) (@ (answer yes)))', valid)
    print("New lines see only the actual lexical and query-local assumptions")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("names", nargs="+")
    parser.add_argument("--runner", type=Path)
    options = parser.parse_args()
    binary = options.binary.resolve()
    command = [options.runner.resolve()] if options.runner else [binary, "--lang", "tcalc"]
    reader_hosts(binary, options.directory.resolve())
    extensions(binary, command, options.directory.resolve())
    for name in options.names:
        source = (options.directory / f"{name}.tcalc").resolve()
        program = source.read_text()
        signature = trees(source.with_suffix(".tcalc.signature").read_text())
        assert all(row[0] in {"native-binder", "ports", "clause", "object-signature", "telescope", "confirmation",
                             "family", "congruence", "result-sort"} for row in signature)
        assert any(row[0] == "ports" for row in signature)
        assert any(row[0] == "clause" for row in signature) == (name in {"mm0", "hol_light"})
        fixture = (HERE / f"{name}.tcalc").read_text()
        costs = [answer(command, program + "\n" + fixture, f"(test {which})", which == "right")
                 for which in ("right", "wrong")]
        print(f"{name} checked both questions with work {costs}")
        if name == "hol_light":
            hol(command, program)
        if name == "mm0":
            mm0(binary, command, source)
        if name == "lean":
            assert any(row[:2] == ["ports", "publish"] for row in signature)
            publication(binary, source)


if __name__ == "__main__":
    main()
