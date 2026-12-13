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
    assert compiled[-1].startswith('(gslt:refused "a judgment argument has the wrong sort"'), compiled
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
   (gslt:check-transform-map ({source} "Source") ({source} "Target") LNil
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
    assert line.count('(gslt:refused "an image identifies terms required to be apart"') == 2, line
    print("A non-injective map transports the retained pair and declines only the identified pair.")


if __name__ == "__main__":
    main()
