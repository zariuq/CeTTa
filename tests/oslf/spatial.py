"""Spatial observations and duals, checked against finite multiset partitions."""
import argparse
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import subprocess


def batch(command, source, rows, *flags):
    data = "".join(f"{formula} | {subject} | 6\n" for formula, subject, _ in rows)
    proc = subprocess.run([*command, "--batch", source, *flags], input=data, capture_output=True,
                          text=True, timeout=90)
    assert proc.returncode == 0, (source, proc.stderr)
    results = [json.loads(line) for line in proc.stdout.splitlines()]
    assert len(rows) == len(results), (source, len(rows), len(results))
    for (formula, subject, want), result in zip(rows, results):
        expected = {True: "established", False: "refuted", None: "suspended"}[want]
        assert result["answer"] == expected, (source, formula, subject, expected, result)
    return results


def bag(*items):
    return "(bag" + "".join(" " + item for item in items) + ")"


def require(*messages):
    prop = "top"
    for message in reversed(messages):
        prop = f"(split bag (single bag (is {message})) {prop})"
    return prop


def vote(name, value="Yes"):
    return f"(Vote {name} {value})"


def quorum(value):
    choices = [require(vote(a, value), vote(b, value)) for a, b in combinations(["Ann", "Ben", "Cid"], 2)]
    return f"(or {choices[0]} (or {choices[1]} {choices[2]}))"


def ballots(command):
    """Same questions with separate vote and box sorts, then with one process sort."""
    a, b, c = map(vote, ["Ann", "Ben", "Cid"])
    nb, nc = vote("Ben", "No"), vote("Cid", "No")
    yes = quorum("Yes")
    both = f"(and {yes} {quorum('No')})"
    tests = [(yes, (a, c), True), (yes, (a, nb), False), (yes, (a, nb, c), True),
             (both, (a, nb, c), False), (both, (a, b, nb, nc), True),
             (f"(and {yes} (dia (not {yes})))", (a, c), True),
             (yes, (a, a), False), (require(a, a), (a, a), True), (require(a, a), (a,), False),
             (f"(dia (and (not {yes}) {require(nb)}))", (a, b), True)]
    for name in ("Ballots", "Votes"):
        rows = [(q, bag(*terms), expected) for q, terms, expected in tests]
        if name == "Votes":
            for query, terms, expected in tests:
                rows.append((query, bag("Nil", bag(*reversed(terms[1:])), terms[0], "Nil"), expected))
            rows += [("(single bag top)", "Nil", True),
                     ("(single bag top)", bag(a, b), True),
                     (f"(single bag (is {b}))", bag(a, b), False),
                     ("(everySingle bag bot)", "Nil", False),
                     ("(single bag top)", "Ann", False),
                     ("(everySingle bag bot)", "Ann", True)]
        else:
            rows += [("(single bag top)", bag(), False), ("(single bag top)", bag(a, b), False),
                     ("(single bag top)", bag(b), True), ("(everySingle bag bot)", bag(a, b), True)]
        batch(command, f"tests/oslf/{name}.module", rows)
    print("Both ballot representations agree on quorums, duplicate voters, equivocation and a lost quorum")


def rho(command):
    z = "PZero"
    channel = f"(NQuote {z})"
    send = f"(POutput {channel} {z})"
    receive = f"(PInput {channel} (lam {z}))"
    redex = bag(receive, send)
    two = "(split bag (nonEmpty bag) (nonEmpty bag))"
    dual = "(everySplit bag (empty bag) (empty bag))"
    pair = "(split bag (built PInput top top) (built POutput top top))"
    rows = []
    for state in [redex, bag(send, receive), bag(bag(send, z), bag(z, receive), z),
                  bag(send, f"(PInput (NQuote (PDrop {channel})) (lam PZero))")]:
        rows.extend([(two, state, True), (dual, state, False), (pair, state, True),
                     (require(send, send), state, False), (require(receive, send), state, True),
                     ("(dia (empty bag))", state, True), ("(box (nonEmpty bag))", state, False),
                     (f"(single bag (is {redex}))", state, True),
                     (f"(everySingle bag (isNot {redex}))", state, False)])
    for state in [z, bag(), bag(z, z), bag(bag(), z)]:
        rows.extend([("(empty bag)", state, True), ("(single bag top)", state, True),
                     (two, state, False), (dual, state, True),
                     ("(split bag (empty bag) (empty bag))", state, True)])
    rows += [(two, bag(send, send), True), (require(send, send), bag(send, send), True),
             ("(single set top)", bag(send, send), False),
             ("(split vec top top)", bag(send, send), False),
             (two, send, False), (dual, send, True), ("(nonEmpty bag)", send, True),
             ("(split bag top top)", channel, False), ("(everySplit bag bot bot)", channel, True),
             ("(single bag top)", channel, False), ("(everySingle bag bot)", channel, True),
             ("(single bag top)", "(lam PZero)", False),
             ("(everySingle bag bot)", "(lam PZero)", True),
             ("(split bag top top)", "(lam PZero)", False),
             ("(everySplit bag bot bot)", "(lam PZero)", True),
             ("(typed (arrow Name Proc))", "(lam x (PDrop (bvar 0)))", True),
             ("(typed Proc)", "(lam x PZero)", False),
             ("(built PInput top (typed (arrow Name Proc)))", receive, True),
             ("(body (built PDrop (bound 0)))", "(lam x (PDrop (bvar 0)))", True),
             ("(built PInput top (single bag top))", receive, False),
             ("(built NQuote (built PDrop top))", channel, True),
             ("(everyBuilt NQuote (built PZero))", channel, False),
             ("(built NQuote (built POutput top top))", channel, False)]
    for state in [f"(PInput {channel} (lam {redex}))", f"(POutput {channel} {redex})", f"(NQuote {redex})"]:
        rows.extend([(two, state, False), ("(dia top)", state, False)])
    for query, outcomes in [
        ("(mu X (single bag X))", (False, False, False, False)),
        ("(nu X (single bag X))", (True, True, True, False)),
        ("(mu X (everySingle bag X))", (False, False, False, True)),
        ("(nu X (everySingle bag X))", (True, True, True, True)),
        ("(mu X (or (empty bag) (single bag (dia X))))", (True, False, True, False)),
        ("(nu X (and (nonEmpty bag) (everySingle bag (box X))))", (False, True, False, True)),
    ]:
        rows.extend((query, state, expect) for state, expect in zip((redex, send, z, channel), outcomes))
    source = "tests/tcalc/modules/gslt/Rho.module"
    result = batch(command, source, rows)
    assert any("left" in r and "right" in r for r in result[0]["splits"]), result[0]
    # Quotation can have two process origins. Separating components
    # inside each origin does not select one of the origins.
    output = f"(POutput (NQuote {send}) PZero)"
    name = f"(NQuote {output})"
    dropped = f"(PDrop {name})"
    direct = f"(built NQuote (split bag (is {output}) (is PZero)))"
    resting = f"(built NQuote (split bag (is {dropped}) (is PZero)))"
    origins = batch(command, source, [
        (f"(and {direct} {resting})", name, True),
        (f"(and {direct} {resting})", f"(NQuote {dropped})", True),
        (f"(is {output})", dropped, False),
        (f"(is {name})", f"(NQuote {dropped})", True),
        (f"(built NQuote (split bag (is {output}) (is {dropped})))", name, False),
    ])
    for record in origins[:2]:
        witnessed = {(cut["left"], cut["right"]) for cut in record["splits"] if "left" in cut}
        assert len(witnessed) == 2 and {right for _, right in witnessed} == {'("PZero")'}, record
    batch(command, source, [(dual, redex, None), (two, redex, None)], "work=2")
    print(f"{len(rows) + len(origins)} rho spatial controls and two suspensions")


def independent(command):
    """Enumerate all occurrence assignments, independently of any canonical search."""
    messages = [vote(who) for who in ("Ann", "Ben", "Cid")]
    rows = []
    tests = [
        ("(empty bag)", lambda xs: not xs),
        ("(nonEmpty bag)", bool),
        (f"(is {messages[0]})", lambda xs: xs == [0]),
        ("(built Vote top top)", lambda xs: len(xs) == 1),
        (f"(single bag (is {bag(*messages[:2])}))", lambda xs: xs == [0, 1]),
    ]
    for n in range(6):
        for state in combinations_with_replacement(range(len(messages)), n):
            parts = [([x for k, x in enumerate(state) if bits[k]],
                      [x for k, x in enumerate(state) if not bits[k]]) for bits in product([0, 1], repeat=n)]
            term = bag(*(messages[x] for x in state))
            for (p, test1), (q, test2) in product(tests, repeat=2):
                exists = any(test1(a) and test2(b) for a, b in parts)
                rows.append((f"(split bag {p} {q})", term, exists))
                rows.append((f"(everySplit bag (not {p}) (not {q}))", term, not exists))
    src = "tests/oslf/Votes.module"
    batch(command, src, rows)
    # No bit-mask limit, even with repeated equal messages.
    many = [messages[0]] * 90
    batch(command, src, [(require(messages[1]), bag(*many), False),
                         (require(messages[1], messages[2]), bag(*many, *messages[1:]), True),
                         ("(split bag (built Vote top top) (built Vote top top))", bag(*many), False),
                         ("(everySplit bag (empty bag) (empty bag))", bag(*many), False)])
    print(f"{len(rows)} independent partition tests and four large multisets")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    command = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    ballots(command)
    rho(command)
    independent(command)


if __name__ == "__main__":
    main()
