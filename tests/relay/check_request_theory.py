"""Compile the open request rules and replay their derivations in Relay."""
import argparse
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from relay_theories import compile_views


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    code = compile_views(binary, [("R", Path("langdef/definitions/Relay.module"),
                                     "RequestTables")])["R"]
    prefix = f'!(import! &self theory)\n!(bind! &code {code})\n'

    def run(commands):
        with TemporaryDirectory() as work:
            source = Path(work) / "query.metta"
            source.write_text(prefix + commands)
            result = subprocess.run([binary, "--lang", "relay", "--quiet", source],
                                    cwd=ROOT, capture_output=True, text=True, timeout=30, check=True)
        if result.stderr:
            raise AssertionError(result.stderr[:250])
        return result.stdout.splitlines()

    z, empty, start = '("Zero")', '("EmptyTable")', '("Start")'
    s = f'("Succ" {z})'
    before = f'("Bind" {z} {z} {empty})'
    after = f'("Bind" {s} {s} {before})'
    revised = f'("Bind" {z} {s} ("Bind" {s} {s} {empty}))'
    conflict = f'("Bind" {z} {s} {after})'
    reads = f'("Read" {z} {z} {start})'
    body = '(x. ("AskFor" ("Succ" x) (y. ("Return" y))))'
    program = f'("AskFor" {z} {body})'
    wait = f'("Wait" {s} (a. ("Return" a)) {reads})'
    answer = f'("Answer" {s} ("Read" {s} {s} {reads}))'
    both = f'("Choose" {program} {program})'
    positive = [
        f'(revisit {before} {program} {wait} {after} {answer})',
        f'(lookup ("Bind" {z} {z} {before}) {z} {z})',
        f'(run {before} {start} {program} {wait})',
        f'(run {after} {start} {program} {answer})',
        f'(resume {after} {wait} {answer})',
        f'(run {before} {start} {both} ("Both" {wait} {wait}))',
        f'(run {before} {start} ("Fail") ("NoneLeft" {start}))',
        f'(run {before} {start} ("AskFor" {z} (x. ("Fail"))) ("NoneLeft" {reads}))',
        f'(resume {after} ("Both" ("NoneLeft" {reads}) {wait}) ("Both" ("NoneLeft" {reads}) {answer}))',
    ]
    negative = [
        f'(resume {revised} {wait} {answer})',
        f'(resume {empty} {wait} {answer})',
        f'(run {before} {start} {program} ("NoneLeft" {reads}))',
        f'(resume {revised} ("NoneLeft" {reads}) ("NoneLeft" {reads}))',
        f'(resume {revised} ("Both" ("NoneLeft" {reads}) ("Answer" {z} {start})) '
        f'("Both" ("NoneLeft" {reads}) ("Answer" {z} {start})))',
        f'(run {before} {start} {both} {wait})',
        positive[0].replace('("Return" y)', '("Return" x)'),
        positive[0].replace(f'("Answer" {s}', f'("Answer" {z}'),
        f'(revisit {before} ("Fail") {wait} {after} {answer})',
        f'(lookup {conflict} {z} {s})',
        f'(lookup {conflict} {z} {z})',
        f'(missing {conflict} {z})',
    ]
    commands = "".join(f'!(theory:inquire R &code (quote {q}) Check 5000000)\n'
                       for q in positive + negative)
    got = run(commands)
    expected = ["[(Checked R)]"] * len(positive) + ["[(NotDerived R)]"] * len(negative)
    if got != expected:
        raise AssertionError(got)
    goal = positive[0]
    article, = run(f'!(let (Evidence R $q $proof $fields) '
                   f'(theory:inquire R &code (quote {goal}) Explain 5000000) $proof)')
    if not article.startswith("[(ByProof R ") or not article.endswith("]"):
        raise AssertionError(article)
    # A fresh process only receives the proof, with an independent goal.
    replay = run(f'!(bind! &proof (quote {article[1:-1]}))\n' +
                 "".join(f'!(theory:review-in R &code (quote {q}) &proof 5000000 Check)\n'
                         for q in (goal, goal.replace(program, '("Fail")'))))
    if replay != ["[(Checked R)]", "[(Rejected article)]"]:
        raise AssertionError(replay)
    code = compile_views(binary, [("R", Path("langdef/definitions/Relay.module"),
                                     "ContextualPrograms")])["R"]
    prefix = f'!(import! &self theory)\n!(bind! &code {code})\n'
    choice = f'("Choose" ("Return" {z}) ("Return" {s}))'
    twice = '("Demand" (x. ("Demand" (y. ("Give" ("Pair" x y))))))'
    ignore = f'("Give" {s})'
    def use(mode, client, result):
        return f'(run {empty} {start} ("Use" ("{mode}") {choice} {client}) {result})'

    def pair(a, b):
        return f'("Answer" ("Pair" {a} {b}) {start})'

    shared = f'("Both" {pair(z,z)} {pair(s,s)})'
    fresh = f'("Both" ("Both" {pair(z,z)} {pair(z,s)}) ("Both" {pair(s,z)} {pair(s,s)}))'
    single = f'("Answer" {s} {start})'
    double = f'("Both" {single} {single})'
    ask = f'("AskFor" {z} (u. ("Return" u)))'
    wait_need = f'("Wait" {z} (v. ("Force" ("ByNeed") {ask} ("Return" v) {twice})) {start})'
    identity = '("Demand" (x. ("Give" x)))'
    inner = f'("Use" ("ByName") {choice} {identity})'
    nested = f'("Use" ("ByNeed") {inner} {twice})'
    inner_ask = f'("Use" ("ByNeed") {ask} {identity})'
    outer = f'("Use" ("ByNeed") {inner_ask} {twice})'
    # A reply enters the inner suspended producer first, then its actual
    # result enters the outer consumer. Discarding either context is wrong.
    inner_force = f'("Force" ("ByNeed") {ask} ("Return" v) {identity})'
    paused = f'("Wait" {z} (v. ("Force" ("ByNeed") {inner_ask} {inner_force} {twice})) {start})'
    failed = f'("Use" ("Eager") ("Use" ("ByName") ("Fail") {identity}) {ignore})'
    policies = [use("ByNeed", twice, shared), use("ByName", twice, fresh),
                f'(repeats ("Either" {identity} {twice}) {s})',
                f'(repeats ("Demand" (x. ("Either" {identity} ("Give" x)))) {z})',
                use("Eager", twice, shared), use("ByNeed", ignore, single),
                use("ByName", ignore, single), use("Eager", ignore, double),
                f'(run {empty} {start} ("Use" ("ByNeed") {ask} {twice}) {wait_need})',
                f'(run {empty} {start} {nested} {shared})',
                f'(run {empty} {start} {outer} {paused})',
                f'(revisit {empty} {outer} {paused} {before} ("Answer" ("Pair" {z} {z}) {reads}))',
                f'(run {empty} {start} {failed} ("NoneLeft" {start}))',
                f'(resume {before} {wait_need} ("Answer" ("Pair" {z} {z}) {reads}))',
                f'(missing {before} ("Pair" {z} {s}))',
                f'(apart ("Pair" {z} {s}) ("Pair" {z} {z}))']
    wrong = [use("ByNeed", twice, fresh), use("ByName", twice, shared),
             f'(repeats ("Either" {identity} {identity}) {z})',
             f'(repeats {identity} {s})',
             use("Eager", ignore, single), use("ByNeed", ignore, double),
             f'(run {empty} {start} {nested} {fresh})',
             f'(run {empty} {start} {outer} {wait_need})',
             f'(run {empty} {start} {failed} {single})',
             f'(resume {before} {wait_need} ("Answer" ("Pair" {z} {s}) {reads}))',
             f'(apart ("Pair" {z} {s}) ("Pair" {z} {s}))']
    # The first reply u produces Succ u, which selects the next question.
    # The guard is outside both asks and runs only on their combined result.
    first = f'("AskFor" {z} (u. ("Return" ("Succ" u))))'
    key = f'("Pair" {s} {s})'
    last = f'("BindFrame" (t. ("Guard" t {key} ("Return" t))) ("Here"))'
    frame = f'("BindFrame" (x. ("AskFor" x (y. ("Return" ("Pair" x y))))) {last})'
    whole = f'("Inside" {first} {frame})'
    initial = f'("Wait" {z} (u. ("Inside" ("Return" ("Succ" u)) {frame})) {start})'
    pending = f'("Wait" {s} (b. ("Inside" ("Return" ("Pair" {s} b)) {last})) {reads})'
    history = f'("Read" {s} {s} {reads})'
    final = f'("Answer" {key} {history})'
    disagree = f'("Bind" {s} {z} {before})'
    dropped = f'("NoneLeft" ("Read" {s} {z} {reads}))'
    branched = f'("Inside" ("Choose" {first} ("Fail")) {frame})'
    mixed = f'("Both" {pending} ("NoneLeft" {start}))'
    flows = [f'(run {empty} {start} {whole} {initial})',
             f'(revisit {empty} {whole} {initial} {before} {pending})',
             f'(revisit {before} {whole} {pending} {after} {final})',
             f'(revisit {before} {whole} {pending} {disagree} {dropped})',
             f'(run {after} {start} {whole} {final})',
             f'(run {before} {start} {branched} {mixed})']
    broken = [flows[0].replace('("Succ" u)', 'u', 1),
              flows[1].replace(pending, wait),
              flows[2].replace(history, reads), flows[2].replace(after, revised),
              flows[3].replace(dropped, final),
              flows[4].replace(final, f'("NoneLeft" {history})'),
              flows[5].replace(mixed, pending)]
    # The old goals retain their meaning under this extension.
    redone = positive + policies + flows
    queries = redone + negative + wrong + broken
    outputs = run("".join(f'!(theory:inquire R &code (quote {q}) Check 5000000)\n'
                          for q in queries))
    for i, (q, actual) in enumerate(zip(queries, outputs, strict=True)):
        want = "[(Checked R)]" if i < len(redone) else "[(NotDerived R)]"
        if actual != want:
            raise AssertionError((q, want, actual))
    print(f"PASS: {len(queries)} demand-policy and inherited judgments")
    print(f"PASS: {len(positive)} request derivations and {len(negative)} controls")

    images = compile_views(binary, [(name, Path("langdef/definitions/Relay.module"), name)
                                      for name in ("Sampling", "Sharing")])
    prefix = "".join(f'!(bind! &{name.lower()} {image})\n'
                     for name, image in images.items())
    guest = (ROOT / "examples/relay/guest_revision.metta").read_text()
    checks = run(guest)
    if checks != [
        "[(Review (Checked Sampling) (Checked Sharing) (Checked Sharing))]",
        "[(Review (Checked Sampling) (Checked Sharing) (Checked Sharing))]",
        "[(Review (Checked Sampling) (Rejected article) (Checked Sharing))]",
        "[(Review (Checked Sampling) (Rejected article) (NotDerived Sharing))]",
        "[(Review (Checked Sampling) (Checked Sharing) (Checked Sharing))]",
        "[(Wake (Checked Sampling) (NotDerived Sharing))]",
        "[(Wake (NotDerived Sampling) (Checked Sharing))]",
    ]:
        raise AssertionError(checks)
    print("PASS: guest edit separates article reuse, re-derivation and future behaviour")

    # Equal results on purpose: a set-valued observer would miss every difference.
    prefix = """!(import! &self relay (evaluate))
    (= (both $k) (let $one ($k ()) (let $two ($k ()) ok)))
    (= (split $k) (amb (let $l ($k ()) ok) (let $r ($k ()) ok)))
    (= (depends $k) (case ($k ()) ((red (let $s ($k ()) ok)) (blue ok))))\n"""
    controls = []
    for client in ("both", "split", "depends"):
        for value in ("red", "blue"):
            for mode in ("name", "need"):
                n = (4 if client == "split" or
                     (mode == "name" and (client == "both" or value == "red")) else 2)
                controls.append((f"!(evaluate {mode} (quote (amb {value} {value})) {client})",
                                 "[" + ", ".join(["ok"] * n) + "]"))
    got = run("\n".join(q for q, _ in controls))
    for (q, want), actual in zip(controls, got, strict=True):
        if actual != want:
            raise AssertionError((q, want, actual))
    print(f"PASS: {len(controls)} native duplicate-reply probes")


if __name__ == "__main__":
    main()
