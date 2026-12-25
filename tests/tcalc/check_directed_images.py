#!/usr/bin/env python3
"""Replay paths of original Transform firings through authored theory maps."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import refuses_calls, run


def prove(binary, work, name, program, goal):
    _, trace = query(binary, work, name, program, f"(prove {goal})")
    assert trace[-1].startswith("(proof proved "), (name, trace)
    return f"(prove {goal} {trace[0]})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    directory = Path(__file__).resolve().parent
    module = directory / "directed_images.module"
    library = directory.parents[1] / "lib/tcalc_gslt_theory_maps.metta"
    opening = f'!(import! &self {json.dumps(str(library))})'
    names = ("Source", "Target", "TypedSource", "TypedTarget", "Extended")
    paths = {name: work / f"{name}.tcalc" for name in names}
    driver = work / "path-programs.metta"
    driver.write_text("\n".join((opening, *(compile_theory(module, name, paths[name]) for name in names), "")))
    assert run(binary, driver).splitlines()[1:] == [
        f'(compiled "{name}" {count} {frames})'
        for name, count, frames in zip(names, (2, 2, 1, 2, 2), (2, 3, 0, 0, 3))
    ]
    source, target, typed_source, typed_target, extended = (paths[name].read_text() for name in names)
    left = '("Box" (lam ("Both" ("Go" ^0))))'
    right = '("Box" (lam ("Both" ("Done" ^0))))'
    root = prove(binary, work, "one-step", source, '"Term" ("Alias" ("Seed")) ~> ("Done" ("Seed"))')
    source_path = prove(binary, work, "source-path", source,
                        '"Term" ("Alias" ("Seed")) ~>* ("Done" ("Seed"))')
    under = prove(binary, work, "under", source, f'"Term" {left} ~> {right}')
    erased = prove(binary, work, "erased", source,
                   '"Term" ("HideBefore" ("Seed")) ~> ("HideAfter" ("Seed"))')
    typed = prove(binary, work, "heterogeneous", typed_source,
                  '(sorts "Entry" "Answer") ("Start") ~> ("Result")')

    module_path = json.dumps(str(module))
    templates = {
        "Go": '"Begin"(x)', "Alias": '"Mark"(x)', "Done": '"Finish"(x)', "Both": '"Pair"(x,x)',
        "HideBefore": '"Seed"()', "HideAfter": '"Seed"()', "Box": '"Keep"(^v.?f[v])',
    }
    heads = " ".join(f'("{name}" {json.dumps(body)})' for name, body in templates.items())
    refuses_calls(binary, work / "path-call.metta", f'''{opening}
(= (mapping) (gslt:check-transform-path-map ({module_path} "Source") ({module_path} "Target") LNil
   (interpret (sorts) (operators {heads}) (judgments)) "budget=6000"))''',
                  '(gslt:transport-theory-path (mapping) $record "budget=6000")', root, '("Seed")')
    driver = work / "transport-paths.metta"
    driver.write_text(f'''{opening}
(= (mapping $from $to $heads)
   (gslt:check-transform-path-map ({module_path} $from) ({module_path} $to) LNil
     (interpret (sorts) $heads (judgments)) "budget=6000"))
(= (interpretation) (operators {heads}))
(= (mapped $claim)
   (gslt:transport-theory-path (mapping "Source" "Target" (interpretation)) $claim "budget=6000"))
!(mapped (parse {json.dumps(root)}))
!(mapped (parse {json.dumps(source_path)}))
!(mapped (parse {json.dumps(under)}))
!(mapped (parse {json.dumps(erased)}))
!(gslt:transport-theory-path (mapping "TypedSource" "TypedTarget" (operators))
   (parse {json.dumps(typed)}) "budget=6000")
!(let (Transported $path) (mapped (parse {json.dumps(under)}))
   (gslt:transport-theory-path (mapping "Target" "Target" (operators)) $path "budget=6000"))
!(let (Transported $path) (mapped (parse {json.dumps(under)}))
   (let (Transported $again) (gslt:transport-theory-path (mapping "Target" "Target" (operators)) $path "budget=6000")
     (alpha-equal (gslt:alpha-eq $path $again))))
!(let (Transported $path) (mapped (parse {json.dumps(under)}))
   (gslt:transport-transform-proof
     (gslt:compile-transform-route {module_path} "Target" "ExtendTarget" LNil) $path "budget=6000"))
!(mapping "Source" "First" (interpretation))
!(gslt:check-transform-map ({module_path} "TypedSource") ({module_path} "TypedTarget") LNil
     (interpret (sorts) (operators) (judgments)) "budget=6000")
''')
    readings = run(binary, driver).splitlines()[1:]
    assert len(readings) == 10 and readings[6] == "(alpha-equal true)", readings
    readings = readings[:6] + readings[7:]
    assert len(readings) == 9 and all(line.startswith("(Transported ") for line in readings[:-2]), readings
    assert readings[-2:] == ['(gslt:refused "the target cannot derive a path for the rewrite" "Advance")',
                             '(gslt:refused "the target cannot derive one step for the rewrite" "Compute")'], readings[-2:]
    root_image, path_image, scoped, hidden, hetero, twice, later = [
        line.removeprefix("(Transported ")[:-1] for line in readings[:-2]
    ]
    assert root_image == path_image, (root_image, path_image)
    assert root_image.count("(rewrite ") == 2 and '(forward "Unmark"' in root_image, root_image
    assert re.findall(r"\(at ([\d ]+)\)", scoped) == ["0 0 0", "0 0 0", "0 0 1", "0 0 1"], scoped
    assert re.findall(r"\(at ([\d ]+)\)", twice) == ["0 0 0", "0 0 0", "0 0 1", "0 0 1"], twice
    assert later.count("(rewrite ") == 4 and '"FirstValue"' in later and '(prove "Value"' in later, later
    assert hidden == '(prove "Term" ("Seed") ~>* ("Seed") (witness))', hidden
    assert '(prove (sorts "Entry" "State")' in hetero and '(prove (sorts "State" "Answer")' in hetero, hetero
    for label, proof, program in (("root-image", root_image, target), ("scoped-image", scoped, target),
                                  ("twice-image", twice, target),
                                  ("reflexive-image", hidden, target), ("typed-image", hetero, typed_target),
                                  ("extended-image", later, extended)):
        _, trace = query(binary, work, label, program, f"(read-proof {proof})")
        assert trace[-1].startswith("(proof checked "), (label, trace)

    _, single = query(binary, work, "no-single-step", typed_target,
                      '(prove (sorts "Entry" "Answer") ("Start") ~> ("Result"))')
    assert single[-1].startswith("(proof refused "), single
    bad_path = scoped.replace("(at 0 0 0)", "(at 0 0 1)", 1)
    disconnected = hetero.replace('(prove (sorts "State" "Answer") ("Running")',
                                  '(prove (sorts "Entry" "Answer") ("Start")', 1)
    wrong_type = hetero.replace('(sorts "Entry" "State")', '(sorts "Entry" "Answer")', 1)
    for label, proof, program in (("wrong-place", bad_path, target), ("disconnected", disconnected, typed_target),
                                  ("wrong-intermediate-type", wrong_type, typed_target)):
        _, trace = query(binary, work, label, program, f"(read-proof {proof})")
        assert trace[-1].startswith("(proof invalid-witness "), (label, trace)
    cut = work / "cut-path.tcalc"
    cut.write_text(typed_target + '\n(prove (sorts "Entry" "Answer") ("Start") ~>* ("Result"))\n')
    assert run(binary, "--lang", "tcalc", "--profile", "budget=1", cut).splitlines()[-1].startswith("(proof unfinished ")

    premised = target + '''(mode through (in))
(infer Through (fresh $x (prove "Term" ("Begin" $x) ~>* ("Finish" $x))) --- (through))
'''
    _, through = query(binary, work, "path-premise", premised, "(derive through)")
    [receipt] = [line for line in through if line.startswith("(derivation ")]
    assert '(computed ' in receipt and '(scope (sorts "Term")' in receipt, receipt
    _, checked = query(binary, work, "replay-path-premise", premised,
                       f"(read-judgment {receipt} (instances scopes computations))")
    assert checked[0].startswith("(judgment-proof checked (through "), checked
    assert checked[-1].count("(rewrite ") == 2, checked
    print("Directed images retain concrete paths, ordered sites, and the sorts of intermediate states.")


if __name__ == "__main__":
    main()
