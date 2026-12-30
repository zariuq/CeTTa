#!/usr/bin/env python3
"""Check that each use of a map respects the structural distinctions it needs."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run


SOURCE = """Module ApartImages {
  Theory Source() {
    Types { Point; }
    Terms {
      A . |- "a" : Point; B . |- "b" : Point; C . |- "c" : Point;
      Bind . ^x.p:[Point -> Point] |- "bind" p : Point;
    }
    Judgments { distinct(Point,Point); under(Point); }
    Inferences {
      Distinct . x:Point, y:Point | [Point] x /= y |- distinct(x,y);
      Under . v:Point | fresh x:Point in { [Point] x /= v } |- under(v);
    }
  }
  Theory Target() {
    Types { Point; }
    Terms {
      P . |- "p" : Point; Q . |- "q" : Point;
      Bind . ^x.p:[Point -> Point] |- "bind" p : Point;
    }
    Judgments { distinct(Point,Point); under(Point); }
    Inferences {
      Pair . x:Point, y:Point |- distinct(x,y);
      AnyPoint . v:Point |- under(v);
    }
  }
  Theory WithEquation() {
    Source() Equations { Alias . |- "A" = "B"; }
  }
  theory Source()
}
"""


SCHEMATIC = '''Module SchemaApart {
  Theory Base() {
    Types { P; }
    Terms {
      A . |- "a" : P; B . |- "b" : P;
      Box . x:P |- "wrap" x : P;
      Other . x:P |- "other" x : P;
      Pair . x:P, y:P |- "pair" x y : P;
      Fun . ^z.f:[P -> P] |- "fun" f : P;
    }
    Judgments { rel(P,P); sub(P,P); }
  }
  Theory Always() {
    Base()
    Inferences { Always . x:P, y:P |- rel(x,y); }
  }
  Theory Distinct() {
    Base()
    Inferences { OnlyDiff . x:P, y:P | [P] x /= y |- rel(x,y); }
  }
  Theory Consequence() {
    Base()
    Inferences { Lift . x:P, y:P | [P] "Box"(y) /= "Box"(x) |- rel(x,y); }
  }
  Theory Indirect() {
    Base()
    Inferences {
      Inner . x:P, y:P | [P] x /= y |- sub(x,y);
      Wrapper . x:P, y:P | sub(x,y) |- rel(x,y);
    }
  }
  Theory DifferentPair() {
    Base()
    Inferences { FailsAtA . x:P, y:P | [P] x /= "A"() |- rel(x,y); }
  }
  Theory Alternate() {
    Base()
    Inferences {
      OnlyDiff . x:P, y:P | [P] x /= y |- rel(x,y);
      Sufficient . x:P, y:P |- rel(x,y);
    }
  }
  Theory Deeper() {
    Base()
    Judgments { halfway(P,P); }
    Inferences {
      OnlyDiff . x:P, y:P | [P] x /= y |- rel(x,y);
      Last . x:P, y:P | sub(x,y) |- rel(x,y);
      Middle . x:P, y:P | halfway(x,y) |- sub(x,y);
      First . x:P, y:P |- halfway(x,y);
    }
  }
  Theory Hard() {
    Base()
    Inferences {
      Any . x:P, y:P |
        [P] "Box"(x) /= "Other"(y),
        [P] "Pair"(x,x) /= "Pair"("A"(),"B"()),
        [P] x /= "Box"(x),
        fresh z:P in { [P] z /= "Pair"(x,y) }
        |- rel(x,y);
    }
  }
  Theory Parent() {
    Base()
    Inferences {
      Witness . x:P, z:P | [P] x /= z |- sub(x,z);
      Under . x:P, y:P | fresh z:P in { sub(x,z) } |- rel(x,y);
    }
  }
  Theory Functional() {
    Base()
    Inferences {
      Unconditional . f:P -> P |- rel("Fun"(^i.?f[i]),"A"());
    }
  }
  Theory Applied() {
    Base()
    Inferences {
      Depends . f:P -> P | [P] ?f["A"()] /= ?f["B"()] |- rel("Fun"(^i.?f[i]),"A"());
    }
  }
  theory Always()
}
'''


def check_apart_obligations(binary, service, work):
    work.mkdir(parents=True, exist_ok=True)
    file = work / "SchemaApart.module"
    file.write_text(SCHEMATIC)
    driver = work / "schema-apart.metta"
    cases = [
        ("Always", "Distinct", "Always"),
        ("Always", "Indirect", "Always"),
        ("Distinct", "DifferentPair", "OnlyDiff"),
        ("Functional", "Applied", "Unconditional"),
        ("Distinct", "Consequence", None),
        ("Consequence", "Distinct", None),
        ("Always", "Hard", None),
        ("Always", "Parent", None),
        ("Applied", "Applied", None),
        ("Always", "Alternate", None),
        ("Always", "Deeper", None),
    ]

    def questions(operation, cases):
        return f'''!(import! &self {json.dumps(str(service))})
(= (guard:file) {json.dumps(str(file))})
(= (guard:map $from $to)
   ({operation} ((guard:file) $from) ((guard:file) $to) LNil
      (interpret (sorts) (operators) (judgments)) "budget=32000"))
(= (guard:status $from $to)
    (case (guard:map $from $to)
       (((TheoryMapWitnesses $_ $_ $_ $_) (map-ok)) ($err $err))))
''' + "".join(f'!(guard:status "{a}" "{b}")\n' for a, b, _ in cases)

    def verify(cases, answers):
        for (src, dest, pending), observed in zip(cases, answers, strict=True):
            expected = f'(TransportPending apartness-image "{pending}")' if pending else "(map-ok)"
            assert observed == expected, (src, dest, observed)

    # Check the proof tree and the indexed receipt on the same obligations.
    tree = work / "schema-tree.metta"
    tree.write_text(questions("gslt:check-transform-map", cases))
    loaded, *answers = run(binary, tree).splitlines()
    assert loaded == "true", loaded
    verify(cases, answers)
    text = questions("gslt:check-inference-map", cases)
    # The source diagonal is a real derivation. The first target has
    # no such proof. A second target has a different, stable rule.
    # Deeper adds a proof only at rank four. Ranks two and three
    # both return just the unusable proof by inequality.
    text += '''(= (guard:diagonal $name)
            (let* (((TheoryMapWitnesses (MapSource $syntax $source $rules $boundary $images) $second $obs $proofs)
                      (guard:map "Always" $name))
                    ((Compiled $_ $_ $first) (gslt:compile-inferences (guard:file) "Distinct" LNil))
                    ($ask (derive rel ("A") ("A")))
                    ((some $original) (gslt:image-proof-reading
                      (gslt:tuple-list (gslt:run-stage-goal $source $ask "budget=32000"))))
                    ((some $direct) (gslt:image-proof-reading
                      (gslt:tuple-list (gslt:run-stage-goal $second $ask "budget=32000"))))
                    ($denied (gslt:image-proof-reading (gslt:tuple-list
                      (gslt:run-stage-goal $first $ask "budget=32000"))))
                    ($map (TheoryMapWitnesses (MapSource $syntax $source $rules $boundary $images)
                                               $second $obs $proofs))
                    ($moved (gslt:transport-theory-proof $map $original "budget=32000")))
              (diagonal $denied (== $moved (Transported $direct)))))
!(guard:diagonal "Alternate")
!(guard:diagonal "Deeper")
!(let (TheoryMapWitnesses $_ $_ $observer $_) (guard:map "Always" "Deeper")
   (map-atom (2 3 4) $height
     (gslt:run-stage-goal $observer (derive (Image0) (proofs $height)) "budget=32000")))
!(gslt:check-inference-map ((guard:file) "Always") ((guard:file) "Deeper") LNil
   (interpret (sorts) (operators) (judgments)) "budget=1")
'''
    driver.write_text(text)
    loaded, *answers, diagonal, deeper, ranks, short = run(binary, driver).splitlines()
    assert loaded == "true", loaded
    verify(cases, answers)
    assert diagonal == "(diagonal (status refused) true)", diagonal
    assert deeper == diagonal, deeper
    for height in (2, 3):
        assert f"(proofs Image0 pending (rank {height}) (count 1))" in ranks, ranks
    assert "(proofs Image0 complete (rank 4) (count 2))" in ranks, ranks
    assert short.startswith("(TransportPending "), short
    print("Both diagonal proofs matched direct execution, including the taller alternative. A short run stayed pending.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    opts = parser.parse_args()
    binary = opts.cetta.resolve(strict=True)
    work = opts.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    module = work / "ApartImages.module"
    module.write_text(SOURCE)
    malformed = work / "Malformed.module"
    malformed.write_text(SOURCE.replace("[Point] x /= y", "[Other] x /= y"))
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_theory_maps.metta"
    driver = work / "compile.metta"
    preamble = f"!(import! &self {json.dumps(str(library))})\n"
    driver.write_text(
        preamble
        + "\n".join(
            (
                compile_theory(module, "Source", work / "source.tcalc"),
                compile_theory(module, "WithEquation", work / "equation.tcalc"),
                compile_theory(malformed, "Source", work / "wrong.tcalc"),
            )
        )
        + "\n"
    )
    compiled = run(binary, driver).splitlines()
    assert compiled[1] == '(compiled "Source" 2 0)', compiled
    assert compiled[-1].startswith('(gslt:invalid "a claim has an undeclared sort"'), compiled
    program = (work / "source.tcalc").read_text()
    controls = [
        '(derive distinct ("A") ("B"))',
        '(derive distinct ("A") ("C"))',
        '(derive under ("C"))',
        '(query distinct ("Bind" (x. x)) ("Bind" (y. y)))',
    ]
    result, trace = query(binary, work, "source", program, *controls)
    assert result == ["(queried distinct answered)"] * 2 + [
        "(queried under answered)",
        "(queried distinct refused)",
    ], result
    good, identified, binder = [t for t in trace if t.startswith("(derivation ")]
    eq_program = (work / "equation.tcalc").read_text()
    assert query(binary, work, "equated", eq_program, controls[0])[0] == ["(queried distinct answered)"]

    source = json.dumps(str(module))

    def entry(a, b):
        term = json.dumps(f'"{b}"()')
        return f'("{a}" {term})'

    images = " ".join(entry(a, b) for a, b in [("A", "P"), ("B", "Q"), ("C", "P")])
    driver = work / "transport.metta"
    driver.write_text(
        preamble
        + f"""
(= (mapping)
   (gslt:check-inference-map ({source} "Source") ({source} "Target") LNil
     (interpret (sorts) (operators {images}) (judgments)) ""))
!(let $map (mapping)
    ((gslt:instantiate-transform-image $map "Distinct" (("P") ("Q")) (derivation) () "")
     (gslt:instantiate-transform-image $map "Distinct" (("P") ("P")) (derivation) () "")
     (gslt:transport-theory-proof $map {good} "")
     (gslt:transport-theory-proof $map {identified} "")
     (gslt:transport-theory-proof $map {binder} "")))
"""
    )
    observed = run(binary, driver).splitlines()
    assert len(observed) == 2, observed
    line = observed[-1]
    assert line.count("(Transported ") == 3, line
    assert line.count('(gslt:invalid "an image identifies terms required to be apart"') == 2, line
    print("A non-injective map transports the retained pair and declines only the identified pair.")
    check_apart_obligations(binary, library, work)


if __name__ == "__main__":
    main()
