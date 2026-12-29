#!/usr/bin/env python3
"""Check both spellings of constant sort parameters at exchanges and contractions."""
import argparse
import json
from pathlib import Path
import tempfile

from direct_observations import native, no_answer, one, recorded
from guest_transform import render, verify
from test_gslt_diagnostics import invoke
from transform_program import check_program


SOURCE = """
Module Tags {
  Theory Fixed() {
    Types { S; Other; Pair(X,Y); }
    Terms {
      A . |- "a" : S;
      B . |- "b" : S;
      C . |- "c" : Other;
      Wrap[X] . x:X |- "wrap" x : X;
      Id[X] . x:X |- "id" x : X;
      PairXY[X,Y] . x:X, y:Y |- "pair" x y : Pair(X,Y);
    }
    Equations { Static . |- (A) = (B); }
    Judgments { same(S,S); }
    Inferences { Match . a:S,b:S | [S] a == b |- same(a,b); }
  }
  Theory Parametric() {
    Fixed()
    Equations { Drop[X] . x:X |- (Id x) = (Wrap x); }
  }
  Theory General() {
    Fixed()
    Equations { Drop[X] . x:X |- (Id x) = x; }
  }
  Theory Ports() {
    Types { S; T; }
    Terms {
      A . |- "a" : S;
      B . |- "b" : S;
      C . |- "c" : T;
      Box . x:S |- "box" x : S;
    }
    Equations { Static . |- (A) = (B); }
    Judgments { same[X](X,X); under(); }
    Inferences {
      Match[X] . a:X,b:X | [X] a == b |- same(a,b);
      Open . | fresh n:T in { [S] (A) == (B) } |- under();
    }
  }
  Theory Plain() {
    Types { S; T; }
    Terms {
      A . |- "a" : S; B . |- "b" : S; C . |- "c" : T;
      D . |- "d" : S; E . |- "e" : S;
      Hold . x:S |- "hold" x : S;
      Id[X] . x:X |- "id" x : X;
    }
    Rewrites {
      Static . |- (A) ~> (B);
      Across . |- (D) ~> (C);
      Drop[X] . x:X |- (Id x) ~> x;
      Inside . x:S, y:S | x ~> y |- (Hold x) ~> (Hold y);
    }
  }
  Theory Laws() {
    Plain()
    Equations { Left . |- (B) = (E); }
  }
}
"""


def answers(binary, program, command, sort, value):
    query = f"({command} (e. {sort}) (e. {value}) (r. (@ (answer (@apply r unit)))))"
    rows, summary = native(binary, program, query, 12000, 12)
    assert summary["finished"] == "true" and summary["cycle"] == "false", (query, summary)
    replies = []
    for line in rows:
        kind, term = one(line)
        assert kind == "outcome" and term[0] in ("contract", "exchange", "answer"), line
        if term[0] == "answer":
            replies.append(render(term[1]))
    if replies:
        proof = recorded(binary, program, query, 12000, 12)
        assert proof.answer in replies and not verify(binary, program, query, proof, 12000, limit=12)
    return sorted(replies)


def reductions(binary, program, operation, *, laws=False):
    def observe(tag, value, label, expected):
        query = f'({operation} {tag} (e. {value}) (r. (@ (answer ({tag} (@apply r unit))))))'
        if not label:
            no_answer(binary, program, query, 12000, 12)
            return
        rows, status = native(binary, program, query, 12000, 12)
        assert status["finished"] == "true", (query, status)
        # A law can be traversed in both directions. The administrative
        # sort conversions themselves must terminate without cycling.
        assert status["cycle"] == ("true" if len(expected) > 1 else "false"), (query, status)
        results = [render(term[1]) for _, term in map(one, rows) if term[0] == "answer"]
        assert sorted(results) == sorted(expected), (query, results)
        answer = recorded(binary, program, query, 12000, 12)
        assert answer.answer in results and json.dumps(label) in answer.steps
        assert not verify(binary, program, query, answer, 12000, limit=12)

    converted = operation == "focus" and laws
    for left in ['"S"', '("S")']:
        targets = ['("B")', '("E")'] if converted else ['("B")']
        for tag in [left, f'(sorts {left} "S")', f'(sorts {left} ("S"))']:
            observe(tag, '("A")', "Static", [f'({tag} {x})' for x in targets])
        observe(left, '("Id" ("S") ("B"))', "Drop", [f'({left} {x})' for x in targets])
        inside = ['("B")', '("E")'] if laws else ['("B")']
        observe(left, '("Hold" ("A"))', "Inside", [f'({left} ("Hold" {x}))' for x in inside])
        for right in ['"T"', '("T")']:
            pair = f'(sorts {left} {right})'
            observe(pair, '("D")', "Across", [f'({pair} ("C"))'])
            observe(f'(sorts {right} {left})', '("D")', None, [])
        observe(f'(sorts {left} $target)', '("D")', "Across", [f'((sorts {left} ("T")) ("C"))'])
    observe('"T"', '("Id" ("S") ("B"))', None, [])
    observe('("T")', '("A")', None, [])


def exercise(binary, images):
    a, b = '("A")', '("B")'
    before, after = '("Id" ("S") ("A"))', '("Id" ("S") ("B"))'
    wrapped = '("Wrap" ("S") ("A"))'
    for mode, name, wanted in [("exchange", "Fixed", [after]), ("contract", "Fixed", [after]),
                               ("exchange", "Parametric", [after, wrapped])]:
        for tag in ['"S"', '("S")', "$sort"]:
            assert answers(binary, images[name], mode, tag, a) == [b]
            assert answers(binary, images[name], mode, tag, before) == wanted
        for wrong in ['"Other"', '("Other")']:
            assert not answers(binary, images[name], mode, wrong, a)
            assert not answers(binary, images[name], mode, wrong, before)
    # A reverse law that introduces its type parameter must return the
    # nullary constructor, including when a name was supplied at entry.
    for tag in ['"S"', '("S")']:
        assert answers(binary, images["General"], "exchange", tag, a) == [b, before]
        assert answers(binary, images["Parametric"], "exchange", tag, wrapped) == [
            before, '("Wrap" ("S") ("B"))']
        # A judgment telescope can be the sole use of a sort parameter.
        for operation in ("exchange", "contract"):
            assert answers(binary, images["Ports"], operation, tag, a) == [b]
    page = images["Ports"]
    for call in ['same ("S") ("A") ("B")', 'same ("S") ("Box" ("A")) ("Box" ("B"))', "under"]:
        query = f"(goal ({call}) (@ (answer yes)))"
        proof = recorded(binary, page, query, 12000, 12)
        assert proof.answer == "yes" and not verify(binary, page, query, proof, 12000, limit=12)
    no_answer(binary, page, '(goal (same ("T") ("A") ("B")) (@ (answer yes)))', 12000, 12)
    reductions(binary, images["Plain"], "focus")
    reductions(binary, images["Laws"], "redex", laws=True)
    reductions(binary, images["Laws"], "focus", laws=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.binary.resolve(strict=True)
    options.work.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=options.work.resolve()) as folder:
        source = Path(folder) / "Tags.module"
        source.write_text(SOURCE)
        prior = None
        for host in ("petta", "he"):
            programs = {}
            for name in ("Fixed", "Parametric", "General", "Ports", "Plain", "Laws"):
                output = Path(folder) / f"{host}-{name}.tcalc"
                script = f'''!(import! &self "lib/tcalc_gslt_transform.metta")
!(import! &self fs)
!(println! (case (gslt:compile-transform {json.dumps(str(source))} "{name}" LNil)
   (((Compiled $rules $n $text) (let () (fs:write {json.dumps(str(output))} $text) (+ $rules $n)))
    ($bad $bad))))'''
                count = invoke(binary, "--lang", host, "--profile", "extended", "--no-results",
                               "-e", script).strip()
                assert count.isdecimal() and output.is_file(), (name, host, count)
                programs[name] = output.read_text()
                check_program(programs[name], source, name, int(count))
            exercise(binary, programs)
            assert prior is None or prior == programs
            prior = programs
    print("Both hosts agreed on the sort aliases, open and incorrect tags, and reverse-law type arguments.")


if __name__ == "__main__":
    main()
