#!/usr/bin/env python3
"""Check the panel proof, its independent schedules and its results on actual papers."""

import argparse
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess

from check_authored_judgments import compile_theory
from guest_derivations import display, execute, forms

ROOT = Path(__file__).resolve().parents[2]
MODULE = ROOT / "examples/PeerReview.module"
DEMO = ROOT / "examples/tcalc_peer_review.metta"
BUDGET = 1_000_000


def constant(name):
    return (json.dumps(name),)


def report(track, first, second):
    return '"Results"', constant(track), first, second


def decide(paper, expert):
    author, subject = paper
    reader, field = expert
    if author == reader:
        return '"Recuse"', constant(reader)
    return ('"Invite"' if field == subject else '"OutsideField"'), constant(reader)


def replay(binary, program, proof, expected="checked"):
    [reply] = execute(binary, program, f"(check-proof {display(proof)})", BUDGET)
    assert reply.startswith(f"(proof {expected} "), (reply, proof)


def mutate(binary, program, proof, old, new):
    text = display(proof)
    assert old in text and old != new, old
    [bad] = forms(text.replace(old, new, 1))
    assert bad[:5] == proof[:5], bad
    replay(binary, program, bad, "invalid-witness")


def word(proof):
    return re.findall(r'\(rewrite "([^"]+)"', display(proof))


def schedules(binary, program, image):
    # The target can finish either reviewer first. The interpretation
    # visits both copies before moving to the next source premise.
    query = display(("derivations", *image[1:5], ("proofs", "7")))
    *paths, status = execute(binary, program, query, BUDGET)
    assert status.startswith("(derivations complete "), status
    observed = set()
    for path in paths:
        [(tag, proof)] = forms(path)
        assert tag == "reached"
        replay(binary, program, proof)
        roles = word(proof)[::2]
        phases = word(proof)[1::2]
        for role in ("Lead", "Alternate"):
            assert [p for r, p in zip(roles, phases, strict=True) if r == role] == ["Extract", "Prioritize"]
        observed.add(tuple(roles))
    assert len(paths) == 6 and observed == set(permutations(("Lead", "Lead", "Alternate", "Alternate")))
    assert word(image) == ["Lead", "Extract", "Alternate", "Extract",
                           "Lead", "Prioritize", "Alternate", "Prioritize"]
    assert display(image).count('(scope (sorts "Paper" "Reviewer")') == 4
    # Each role changes only its own body. The track is a fixed
    # operand of the same interpretation throughout the four steps.
    assert all(segment[2][1][1][1] == constant("Journal") == segment[4][1][1][1]
               for segment in image[-1][1:])
    mutate(binary, program, image, '(rewrite "Lead"', '(rewrite "Alternate"')
    mutate(binary, program, image, '("Journal") (lam ("Criteria"', '("Workshop") (lam ("Criteria"')
    mutate(binary, program, image, '(step "Decision" ("Assess" ^1 ^0)', '(step "Decision" ("Assess" ^0 ^1)')
    [short] = execute(binary, program, display((*image[:3], "~>", image[4])), BUDGET)
    assert short.startswith("(proof refused "), short


def decision(binary, program, start):
    query = display(("reachable", '"Report"', start))
    *rows, status = execute(binary, program, query, BUDGET)
    assert status.startswith("(reachable complete "), status
    outcomes = []
    for row in rows:
        [(tag, proof)] = forms(row)
        assert tag == "reached"
        end = proof[4]
        if end[0] == '"Results"' and all(x[0] in ('"Recuse"', '"Invite"', '"OutsideField"') for x in end[2:]):
            outcomes.append(proof)
    [result] = outcomes
    replay(binary, program, result)
    return result


def trials(binary, program, image, work):
    # Swap the same candidates, try two copies of one profile and put
    # an author outside their own field. Recusal still takes priority.
    mira, kai, sam = ("Mira", "Ecology"), ("Kai", "Ecology"), ("Sam", "Logic")
    cases = [
        (("Mira", "Ecology"), mira, kai),
        (("Mira", "Ecology"), kai, mira),
        (("Kai", "Logic"), mira, sam),
        (("Sam", "Ecology"), sam, kai),
        (("Sam", "Ecology"), kai, kai),
    ]
    for i, (paper, lead, alternate) in enumerate(cases):
        data = (('"Manuscript"', *map(constant, paper)), ('"Expert"', *map(constant, lead)),
                ('"Expert"', *map(constant, alternate)))
        # First elaborate under the two binders and then instantiate.
        # Independently instantiate first and elaborate each concrete slot.
        start = ('"Try"', image[4], *data)
        received = decision(binary, program, start)
        concrete = decision(binary, program, ('"Try"', image[2], *data))
        expected = report("Journal", decide(paper, lead), decide(paper, alternate))
        assert received[4] == concrete[4] == expected, (start, received, concrete)
        assert word(concrete).count("Extract") == word(concrete).count("Prioritize") == 2
        assert "Extract" not in word(received) and "Prioritize" not in word(received)
        (work / f"report-{i}.proof").write_text(display(received) + "\n")
        if i == 0:
            mutate(binary, program, received, "(judgment 1)", "(judgment 2)")
            wrong = report("Journal", ('"Invite"', constant("Mira")), decide(paper, alternate))
            [bad] = execute(binary, program, display(("prove", '"Report"', start, "~>*", wrong)), BUDGET)
            assert bad.startswith("(proof refused "), bad


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    # Move the private intermediate Criteria out of Decision. A step
    # on that representation cannot inhabit the ordinary panel slot.
    # A path premise can retain both typed moves without exposing it.
    heading = "Theory Panel {\n    Common"
    source = MODULE.read_text()
    constructor = "Criteria . Decision ::="
    assert source.count(heading) == source.count(constructor) == 1
    text = source.replace(heading, heading + "\n    Types { Evidence; }")
    text = text.replace(constructor, "Criteria . Evidence ::=")
    assert text.count("scopedStep") == 2
    step, path = work / "Step.module", work / "Path.module"
    step.write_text(text)
    path.write_text(text.replace("scopedStep", "scopedPath"))
    stages = {"Single": (MODULE, "Single"), "Panel": (MODULE, "Panel"), "Trials": (MODULE, "Trials"),
              "Step": (step, "Panel"), "Path": (path, "Panel")}
    programs = {label: work / f"{label}.tcalc" for label in stages}
    driver = work / "panel.metta"
    commands = [f'!(import! &self {json.dumps(str(ROOT / "examples/peer_review_policy.metta"))})']
    commands += [compile_theory(file, stage, programs[key]) for key, (file, stage) in stages.items()]
    commands += ['!(peer:policy ("Journal"))']
    commands += [f'!(peer:panel {json.dumps(str(file))} ("Journal"))' for file in (MODULE, step, path)]
    driver.write_text("\n".join(commands) + "\n")
    # Run the example as a user would. A separate caller imports only
    # the policy, so evidence from the first run cannot supply an answer.
    loaded, demo = forms(subprocess.check_output([binary, DEMO], cwd=ROOT, text=True))
    output = subprocess.check_output([binary, driver], cwd=ROOT, text=True)
    imported, *compiled, original, carried, pending, hidden = forms(output)
    assert loaded == imported == "true" and len(compiled) == len(programs)
    assert all(c[0] == "compiled" for c in compiled), compiled
    assert demo[0] == "peer-review" and demo[1][0] == "compilation"
    ecology = report("Workshop", ('"Recuse"', constant("Mira")), ('"Invite"', constant("Kai")))
    logic = report("Workshop", ('"OutsideField"', constant("Mira")), ('"Invite"', constant("Sam")))
    assert demo[2:] == (("ecology", (ecology,)), ("logic", (logic,)))
    assert carried[0] == hidden[0] == "Arrived", (carried, hidden)
    image = carried[-1]
    assert [json.loads(x) for pair in demo[1][1] for x in pair] == word(image)
    (work / "single.proof").write_text(display(original) + "\n")
    received = work / "panel.proof"
    received.write_text(display(image) + "\n")
    replay(binary, programs["Single"].read_text(), original)
    replay(binary, programs["Panel"].read_text(), forms(received.read_text())[0])
    schedules(binary, programs["Panel"].read_text(), image)
    trials(binary, programs["Trials"].read_text(), image, work)
    assert pending[:2] == ("TransportPending", "raw-premise-step"), pending
    [denied] = execute(binary, programs["Step"].read_text(), display(image[:5]), BUDGET)
    assert denied.startswith("(proof refused "), denied
    via_path = hidden[-1]
    (work / "evidence.proof").write_text(display(via_path) + "\n")
    assert via_path[:5] == image[:5]
    assert word(via_path) == ["Lead", "Extract", "Prioritize", "Alternate", "Extract", "Prioritize"]
    replay(binary, programs["Path"].read_text(), via_path)
    for sorts in ('(sorts "Decision" "Evidence")', '(sorts "Evidence" "Decision")'):
        assert display(via_path).count(sorts) == 2, via_path
    mutate(binary, programs["Path"].read_text(), via_path, '(sorts "Decision" "Evidence")', '"Decision"')
    print("Six panel schedules replayed. Five trials agreed in both evaluation orders. Typed evidence replayed twice.")


if __name__ == "__main__":
    main()
