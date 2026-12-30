#!/usr/bin/env python3
"""Replay exclusions for all composites of a declared family of stage maps."""

import argparse
import json
from pathlib import Path

from check_contextual_gslt import refuses_calls, run


def check_garden(binary, work, here):
    """Run the declarations behind the example directly on the Transform step."""
    root = here.parents[1]
    source = json.dumps(str(root / "examples/Garden.module"))
    driver = work / "garden.metta"
    script = [f'!(import! &self {json.dumps(str(root / "lib/tcalc_gslt_transform.metta"))})']
    for label, stage in [('growing', '"Growing"'), ('spring', '("Spring" "Growing")')]:
        target = json.dumps(str(work / f"{label}.tcalc"))
        script.append(f'''!(let (Compiled $rules $frames $text) (gslt:compile-inferences {source} {stage} LNil)
           (let $written (fs:write {target} $text) ({label} $rules $frames)))''')
    driver.write_text("\n".join(script) + "\n")
    assert run(binary, driver).splitlines() == ["true", "(growing 1 0)", "(spring 2 0)"]
    query = work / "garden-query.tcalc"

    def observe(program, goal):
        query.write_text(program + "\n" + goal + "\n")
        return run(binary, "--lang", "tcalc", query).splitlines()

    bud = '("Bud" ("Seed"))'
    grown = '("Bud" ("Branch" (lam ("Pair" ^0 ("Seed")))))'
    earlier = (work / "growing.tcalc").read_text()
    later = (work / "spring.tcalc").read_text()
    assert '(sun. ("Pair" sun $x))' in earlier
    before, finish = observe(earlier, f'(outgoing "Plant" {bud})')
    first, second, end = observe(later, f'(outgoing "Plant" {bud})')
    assert before == first and f'~> {grown} ' in first and '~> ("Flower") ' in second, (first, second)
    assert all(x.startswith("(outgoing complete ") for x in (finish, end))
    for edge in (first, second):
        assert observe(later, f'(check-proof {edge[6:-1]})')[0].startswith("(proof checked ")
    assert observe(earlier, f'(check-proof {second[6:-1]})')[0].startswith("(proof invalid-witness ")
    changed = first[6:-1].replace('("Pair" ^0 ("Seed"))', '("Pair" ("Seed") ^0)')
    assert observe(later, f'(check-proof {changed})')[0].startswith("(proof invalid-witness ")
    print("The Garden declarations preserve the binder and add one checked Bloom step in Spring.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    check_garden(binary, work, here)
    library = here.parents[1] / "lib/tcalc_gslt_growth.metta"
    module = json.dumps(str(here / "stage_search.module"))
    base = f'''!(import! &self {json.dumps(str(library))})
(= (m $t) (stage {module} $t))
''' + r'''
(= (old) (m "Growing"))
(= (later-stage) (m ("NewEdge" "Growing")))
(= (bound $t $f) (at $t "Term" ($f ("Seed"))))
(= (begin) (bound (old) "Start"))
(= (ready) (bound (old) "Ready"))
(= (finish) (bound (old) "Goal"))
(= (later) (bound (later-stage) "Ready"))
(= (ext) (arrow (old) (grow "NewEdge")))
(= (links) (arrows (ext)))
(= (listing 0) (some (ext)))
(= (wrap) (to (old) (interpret (sorts) (operators ("Start" "\"Start\"(\"Box\"(^v.x))")) (judgments))))
(= (again) (arrows (arrow (old) (wrap))))
(= (before) (stage-at 0 (m "Right")))
(= (after) (stage-at 1 (m "Right")))
(= (initial) (bound (before) "Start"))
(= (final) (bound (before) "Ready"))
(= (change $ops) (arrows (arrow (before) (to (after) (interpret (sorts) $ops (judgments))))))
(= (relocate) (change (operators ("Start" "\"Begin\"(\"Box\"(^z.x))"))))
(= (identify) (change (operators ("Start" "\"Ready\"(x)"))))
(= (test-sep $family) (gslt:separate-transform-diagram $family (initial) (final) LNil 1000))
(= (crossed $head) (bound (m "Crosses") $head))
'''
    script = work / "separation.metta"

    def ask(body):
        script.write_text(base + body)
        first, *results = run(binary, script).splitlines()
        assert first == "true", first
        return results

    local, loop, no, extension, merged, renaming, opaque, eq, both, open_list, short, mismatch = ask('''
!(gslt:separate-transform-diagram (arrows) (begin) (ready) LNil 1000)
!(gslt:separate-transform-diagram (again) (begin) (finish) LNil 4000)
!(gslt:separate-transform-diagram (links) (begin) (ready) LNil 1000)
!(gslt:separate-transform-diagram (links) (begin) (finish) LNil 1000)
!(test-sep (identify))
!(test-sep (relocate))
!(test-sep (change (operators ("Start" "x"))))
!(gslt:separate-transform-diagram (arrows) (crossed "Start") (crossed "Goal") LNil 1000)
!(gslt:separate-transform-diagram (arrows) (crossed "Start") (crossed "Ready") LNil 1000)
!(gslt:separate-transform-diagram listing (begin) (ready) LNil 1000)
!(gslt:separate-transform-diagram (links) (begin) (finish) LNil 1)
!(gslt:separate-transform-diagram (arrows (arrow (old) (to (old) (extend "NewEdge")))) (begin) (ready) LNil 500)
''')
    for cert in (local, loop, extension, renaming, eq):
        assert cert.startswith("(separation (from ") and " (to " in cert, cert
    assert loop.count("(head ") == 2, loop
    assert '"Begin"' in renaming and renaming.count("(stage-at 1 ") == 2, renaming
    assert all(f'(head "{x}" ' in eq for x in ("Start", "Ready", "Seed")), eq
    assert no == merged == opaque == both == "none", (no, merged, opaque, both)
    assert open_list.startswith('(gslt:invalid "a separation needs a finite list'), open_list
    assert short.startswith("(TransportPending "), short
    assert mismatch.startswith('(gslt:invalid "the compiled map has different'), mismatch

    # Delete one required image on each side. The receipt alone does not say
    # what the stages or generators are. The receiver supplies them again.
    lost = f' (at (stage-at 1 (stage {module} "Right")) (head "Ready" 1))'
    assert lost in renaming
    dropped = renaming.replace(lost, "")
    changed = extension.replace('(head "Ready" 1)', '(head "Begin" 1)')
    assert changed != extension
    refuses_calls(binary, work / "regions-call.metta", base,
                  "(gslt:check-transform-diagram-separation (arrows) (begin) (ready) $record LNil 1000)",
                  local, '(head "Start" 1)')
    widened = local.replace(") (to ", f' (at (stage {module} "Growing") (head "Seed" 0))) (to ')
    checks = ask(f'''
!(gslt:check-transform-diagram-separation (arrows) (begin) (ready) {widened} LNil 1000)
!(gslt:check-transform-diagram-separation (again) (begin) (finish) {loop} LNil 4000)
!(gslt:check-transform-diagram-separation (links) (begin) (finish) {extension} LNil 1000)
!(gslt:check-transform-diagram-separation (relocate) (initial) (final) {renaming} LNil 1000)
!(gslt:check-transform-diagram-separation (arrows) (crossed "Start") (crossed "Goal") {eq} LNil 1000)
!(gslt:check-transform-diagram-separation (links) (begin) (ready) {local} LNil 1000)
!(gslt:check-transform-diagram-separation (links) (begin) (finish) {changed} LNil 1000)
!(gslt:check-transform-diagram-separation (relocate) (initial) (final) {dropped} LNil 1000)
!(gslt:check-transform-diagram-separation (identify) (initial) (final) {renaming} LNil 1000)
!(gslt:check-transform-diagram-separation (arrows) (ready) (begin) {local} LNil 1000)
!(gslt:check-transform-diagram-separation (arrows) (begin) (ready) (separation (from) (to)) LNil 1000)
''')
    assert len(checks) == 11 and checks[:5] == ["(paths absent)"] * 5, checks
    assert all(line.startswith('(gslt:invalid "the proposed regions') for line in checks[5:]), checks

    # The same arrows support ordinary positive search. A new rewrite can
    # reach the goal, or the two images can already agree at a later stage.
    chosen, identity, all_words, pending, open_prefix = ask('''
!(gslt:search-transform-diagram (links) (begin) (later) LNil (rounds 1 1 1000))
!(gslt:search-transform-diagram (identify) (initial) (final) LNil (rounds 4 4 1000))
!(gslt:search-transform-diagram (again) (begin) (finish) LNil (rounds 0 0 4000))
!(gslt:search-transform-diagram (links) (begin) (ready) LNil (rounds 0 0 1000))
!(gslt:search-transform-diagram listing (begin) (finish) LNil (rounds 0 0 1000))
''')
    assert all_words == loop and pending == open_prefix == "(not-yet 1)", (all_words, pending, open_prefix)
    assert chosen.startswith("(found ") and '(1 "Choose")' in chosen, chosen
    assert identity.startswith("(found ") and '(recorded (steps (0 "stage.enter") (0 "stage.accept")))' in identity, identity
    read = ask(f'''
!(gslt:check-transform-diagram (links) (begin) (later) {chosen} LNil 1000)
!(gslt:check-transform-diagram (identify) (initial) (final) {identity} LNil 1000)
!(gslt:check-transform-diagram (again) (begin) (finish) {all_words} LNil 4000)
''')
    assert all(x.startswith('(Ok (prove ') for x in read[:2]) and read[2:] == ["(paths absent)"], read
    print("Both regions close under generators. An added exit or an identification defeats the exclusion.")


if __name__ == "__main__":
    main()
