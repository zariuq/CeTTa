#!/usr/bin/env python3
"""Check proof heights, sibling independence, lexical assumptions and boundary markers."""
import argparse
import json
from pathlib import Path
import tempfile

from direct_observations import native, one, recorded
from guest_transform import run
from test_gslt_diagnostics import invoke
from transform_program import check_program


PAGE = """
Module ProofFamilies {
  Theory Branches() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
    }
    Judgments {
      permit(T); seen(T); pair(T, T); local(T); arbitrary();
      looping(); left(); right(); origin(); through();
    }
    Inferences {
      Fact . |- permit("A");
      Child . x:T | permit(x) |- seen(x);
      Both . x:T, y:T | seen(x), seen(y) |- pair(x,y);
      Here . x:T | with permit(x) in {seen(x)} |- local(x);
      Fresh . | fresh n:T in {with permit(n) in {seen(n)}} |- arbitrary();
      Loop . | looping() |- looping();
      Left . | right() |- left();
      Right . | left() |- right();
      Back . | through() |- origin();
      Start . |- origin();
      Next . | origin() |- through();
    }
  }
  theory Branches()
}
"""

DISTANCES = """
Module Distances {
  Theory Line() {
    Types { T; }
    Terms { A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; D . |- "d" : T; }
    Equations { AB . |- "A"() = "B"(); BC . |- "B"() = "C"(); }
    Judgments { same(T,T); }
    Inferences { Holds . x:T, y:T | [T] x == y |- same(x,y); }
  }
  theory Line()
}
"""


WALK = DISTANCES.replace("Equations", "Rewrites").replace("() = ", "() ~> ").replace("x == y", "x ~>* y")

OFFERS = """
Module Offers {
  Theory Program() {
    Types { T; }
    Terms { A . |- "a" : T; B . |- "b" : T; }
    Judgments { choose(T); wanted(); }
    Inferences {
      Base . |- choose("B");
      Again . | fresh x:T in {wanted()} |- choose("A");
      Goal . v:T | choose(v) |- wanted();
    }
  }
  theory Program()
}
"""


METHODS = """
Module Methods {
  Theory Main() {
    Types { S; T; Fun(X,Y); }
    Terms {
      A . |- "a" : S;
      B . |- "b" : S;
      Ap[X,Y] . f:Fun(X,Y), x:X |- f x : Y;
      Lam[X,Y] . ^x.t:[X -> Y] |- "fn" t : Fun(X,Y);
    }
    Equations {
      Beta[X,Y] . t:X -> Y, a:X |- (Ap (Lam ^x.?t[x]) a) = ?t[a];
    }
    Judgments { same(S,S); }
    Inferences { Match . a:S,b:S | [S] a == b |- same(a,b); }
  }
  theory Main()
}
"""


def compile_pages(binary, folder, dialect):
    source = folder / "branches.module"
    source.write_text(PAGE)
    modes = ["plain", 0, 1, 2, 3, 65535]
    paths = [folder / f"{dialect}-{mode}.tcalc" for mode in modes]
    script = ['!(import! &self "lib/tcalc_gslt_transform.metta")', '!(import! &self fs)']
    for rank, dest in zip(modes, paths, strict=True):
        args = f'{json.dumps(str(source))} "" LNil'
        call = (f"(gslt:compile-transform {args})" if rank == "plain" else
                f"(gslt:compile-proof-family {args} {rank})")
        script.append(f'''!(println! (case {call}
   (((Compiled $rules $n $text) (let () (fs:write {json.dumps(str(dest))} $text) (built $rules $n)))
    ($bad $bad))))''')
    for bad in ("-1", "1.25", "symbol"):
        script.append(f'!(println! (gslt:compile-proof-family {args} {bad}))')
    answers = invoke(binary, "--lang", dialect, "--profile", "extended", "--no-results",
                     "-e", "\n".join(script)).splitlines()
    assert len(answers) == len(paths) + 3, answers
    for item in answers[len(paths):]:
        assert item.startswith('(gslt:invalid "a proof rank is a natural number" '), item
    pages = {}
    for mode, dest, answer in zip(modes, paths, answers[:len(paths)], strict=True):
        assert answer.startswith("(built "), answer
        _, rules, frames = one(answer)
        image = dest.read_text()
        check_program(image, source, mode, int(rules) + int(frames))
        pages[mode] = image
    assert "height_" not in pages["plain"] and "(pending)" not in pages["plain"]
    assert len(pages[65535]) < 2 * len(pages[1])
    return pages


def outcomes(binary, page, call, output=""):
    request = f"(goal ({call} $p{output}) (@ (answer $p)))"
    rows, status = native(binary, page, request, 30000, 10)
    assert status["finished"] == "true" and status["cycle"] == "false", status
    answers, pending = [], False
    for row in map(one, rows):
        assert row[0] == "outcome" and len(row) == 2, row
        if row[1] == ["pending"]:
            pending = True
        elif row[1][0] == "answer":
            answers.append(row[1][1])
        else:
            assert row[1][0] in ("under", "return-values", "contract", "focus", "inspect", "lookup"), row
    if answers:
        proof = recorded(binary, page, request, 30000, 10)
        replay = run(binary, page, request, 30000, replay=proof.steps, limit=10)
        assert replay.answer == proof.answer and not replay.fault
        assert one(proof.answer) in answers
    return answers, pending


def images(binary, folder, dialect, source, selector, ranks):
    paths, script = [], ['!(import! &self "lib/tcalc_gslt_transform.metta")', '!(import! &self fs)']
    for rank in ranks:
        target = folder / f"{dialect}-{source.stem}-{rank}.tcalc"
        paths.append(target)
        command = f'(gslt:compile-proof-family {json.dumps(str(source))} "{selector}" LNil {rank})'
        script.append(f'''!(println! (case {command}
   (((Compiled $rules $n $text) (let () (fs:write {json.dumps(str(target))} $text) (+ $rules $n)))
    ($bad $bad))))''')
    counts = invoke(binary, "--lang", dialect, "--profile", "extended", "--no-results",
                    "-e", "\n".join(script)).splitlines()
    result = []
    for target, rank, count in zip(paths, ranks, counts, strict=True):
        assert count.isdecimal() and target.is_file(), (dialect, rank, count[:120])
        image = target.read_text()
        check_program(image, source, str(rank), int(count))
        result.append(image)
    return result


def conversions(binary, folder, dialect):
    pages = []
    for key, text in [("distance", DISTANCES), ("walk", WALK)]:
        source = folder / (key + ".module")
        source.write_text(text)
        one_step, two_steps = images(binary, folder, dialect, source, "", (1, 2))
        goal = 'same ("A") ("C")'
        assert outcomes(binary, one_step, goal) == ([], True)
        expected = ['"proof:Holds"', ['"A"'], ['"C"']]
        assert outcomes(binary, two_steps, goal) == ([expected], False)
        assert outcomes(binary, two_steps, 'same ("A") ("D")') == ([], False)
        pages.extend([one_step, two_steps])
    return pages


def method_arguments(binary, folder, dialect):
    source = folder / "methods.module"
    source.write_text(METHODS)
    [page] = images(binary, folder, dialect, source, "", (2,))
    # Inverting Beta needs X before either t : X -> Y or a : X.
    # Otherwise the identity candidate asks the solver to recover X
    # applied to a projection, outside the higher-order pattern fragment.
    rule = next(row for row in page.splitlines() if row.startswith('(transform "reading.equality.reverse.0.Beta"'))
    assert rule.index('(inhabitant (scope. "Sort")') < rule.index('(inhabitant (scope. (Arrow')
    arg = '("Ap" ("S") ("S") ("Lam" ("S") ("S") (v. v)) ("A"))'
    answers, pending = outcomes(binary, page, f'same {arg} ("A")')
    assert pending and len(answers) == 1 and answers[0][0] == '"proof:Match"'
    assert outcomes(binary, page, f'same {arg} ("B")') == ([], True)
    return page


def proposals(binary, folder, dialect):
    # The first position is identity. A and B occupy positions two
    # and three. Only B supplies a proof before a recursive call.
    source = folder / "offers.module"
    source.write_text(OFFERS)
    two, three = images(binary, folder, dialect, source, "", (2, 3))
    assert outcomes(binary, two, "wanted") == ([], True)
    expected = ['"proof:Goal"', ['"proof:Base"']]
    assert outcomes(binary, three, "wanted") == ([expected], True)
    return two, three


def carriers(binary, folder, dialect):
    """Every reading of a carrier shares the rank of the source occurrence."""
    source = Path(__file__).with_name("indexed_carriers.module").resolve()
    pages = images(binary, folder, dialect, source, "Syntax", (0, 1, 2))
    blue = '("Blue" ("First"))'
    assert outcomes(binary, pages[0], "givenItem " + blue) == ([], True)
    assert outcomes(binary, pages[1], "givenItem " + blue) == ([['"proof:Give"']], False)
    assert outcomes(binary, pages[1], "both") == ([], True)
    both = ['"proof:Combine"', ['"proof:Give"'], ['"proof:Give"']]
    assert outcomes(binary, pages[2], "both") == ([both], False)
    # This equation is promoted to an inference with two diagonal proofs.
    call = 'conv ' + blue + ' ("Red" ("First") ("First"))'
    assert outcomes(binary, pages[1], call, ' ("Here")') == ([], True)
    proof = ['"proof:Grow"', ['"proof:BlueFirst"'], ['"proof:RedTwo"']]
    assert outcomes(binary, pages[2], call, ' ("Here")') == ([proof], False)
    return pages


def check(binary, pages):
    def at(rank, call):
        return outcomes(binary, pages[rank], call)

    fact = ['"proof:Fact"']
    child = ['"proof:Child"', fact]
    assert at(0, 'permit ("A")') == ([], True)
    assert at(1, 'permit ("A")') == ([fact], False)
    assert at(1, 'permit ("B")') == ([], False)
    assert at(1, 'seen ("A")') == ([], True)
    assert at(2, 'seen ("A")') == ([child], False)
    assert at(2, 'pair ("A") ("A")') == ([], True)
    expected = ([['"proof:Both"', child, child]], False)
    assert at(3, 'pair ("A") ("A")') == expected
    assert at(65535, 'pair ("A") ("A")') == expected
    assert at(3, 'pair ("A") ("B")') == ([], False)
    for question, label in [('local ("B")', '"proof:Here"'), ("arbitrary", '"proof:Fresh"')]:
        assert at(2, question) == ([], True)
        answers, pending = at(3, question)
        assert not pending and len(answers) == 1 and answers[0][0] == label, (answers, pending)
    assert at(3, 'seen ("B")') == ([], False)
    for head in ("looping", "left", "right"):
        assert at(3, head) == ([], True)
    # A cycle with a base case is productive. Its other branches stay open.
    assert at(1, "origin") == ([['"proof:Start"']], True)
    assert at(1, "through") == ([], True)
    assert at(2, "through") == ([['"proof:Next"', ['"proof:Start"']]], True)
    choices, pending = at(3, "origin")
    assert pending and len(choices) == 2 and ['"proof:Start"'] in choices


def guard_families(binary, folder, dialect):
    source = Path(__file__).with_name("judgment_parameters.module").resolve()
    shallow, deep = images(binary, folder, dialect, source, "Empty", [1, 2])
    [blocked] = images(binary, folder, dialect, source, "Present", [2])
    question = 'test ("A")'
    assert outcomes(binary, shallow, question) == ([], True)
    assert outcomes(binary, deep, question) == ([['"proof:Both"', ['"proof:Base"']]], False)
    # The counterexample to absence is taller than the positive
    # proof bound. Exhaust the actual guard before declaring failure.
    rows, status = native(binary, blocked, f"(goal ({question} $p) (@ (answer $p)))", 30000, 10)
    assert status["finished"] == "true" and rows == ["(outcome (failed normal))"], (rows, status)
    return shallow, deep, blocked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.binary.resolve(strict=True)
    options.work.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=options.work.resolve()) as folder:
        first = None
        for dialect in ("petta", "he"):
            pages = compile_pages(binary, Path(folder), dialect)
            indexed = carriers(binary, Path(folder), dialect)
            lengths = conversions(binary, Path(folder), dialect)
            offered = proposals(binary, Path(folder), dialect)
            methods = method_arguments(binary, Path(folder), dialect)
            guards = guard_families(binary, Path(folder), dialect)
            results = (pages, indexed, lengths, offered, methods, guards)
            assert first is None or first == results
            first = results
            check(binary, pages)
    print("Both hosts agreed on ranked proof counts, cutoffs, sibling depths and assumption scopes.")


if __name__ == "__main__":
    main()
