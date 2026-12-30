"""Separate a producer's reads from the reads of each reached consumer."""
import argparse
from itertools import product
from pathlib import Path

from check_together import run


ROOT = Path(__file__).resolve().parents[2]
IMPORT = "!(import! &self theory)\n"
VALUES = ("zero", "(succ zero)")
OLD = "(Bind zero zero (Bind (succ zero) (succ zero) EmptyTable))"
BUDGET = 120000


def producer(used, support):
    # Discard each read reply; the returned occurrences are independent.
    p = "Fail"
    for i, value in enumerate(VALUES):
        if i in support:
            p = f"(Choose (Return {value}) {p})"
    for i, key in enumerate(VALUES):
        if i in used:
            p = f"(AskFor {key} (fn u{i} {p}))"
    return p


def future(key, select):
    k = VALUES[key]
    other = VALUES[1 - key]
    world = f"(Bind {other} {other} EmptyTable)"
    if select is None:
        return world, "Here"
    frame = f"(BindFrame (fn x (Guard x {VALUES[select]} (AskFor {k} (fn b Fail)))) Here)"
    return world, frame


def actual(binary, questions):
    code = IMPORT + """(= (verdict $q)
        (case (theory:infer RequestReplay $q BUDGET)
              (((Inferred RequestReplay (review $before $p $c $after $result)) $result)
               ($other $other))))\n""".replace("BUDGET", str(BUDGET))
    for i in range(0, len(questions), 12):
        batch = questions[i:i+12]
        answers = run(binary, code + "\n".join(f"!(verdict (quote {q}))" for q, _ in batch))
        for (q, want), got in zip(batch, answers, strict=True):
            if got != f"[{want}]":
                raise AssertionError((q, want, got))
            yield got == "[Reusable]"


def profile_counts(binary):
    subsets = ((), (0,), (1,), (0, 1))
    queries = []
    for used, support in product(subsets, repeat=2):
        p = producer(used, support)
        for key, select in product(range(2), (None, 0, 1)):
            world, c = future(key, select)
            expected = ("RedoSource" if key in used else
                        "RedoConsumer" if select in support else "Reusable")
            queries.append((f"(review {OLD} {p} {c} {world})", expected))
    bits = tuple(actual(binary, queries))
    rows = {bits[i:i+6] for i in range(0, len(bits), 6)}
    if len(rows) != 13 or len({r[:3] for r in rows}) != 5:
        raise AssertionError(rows)
    print(f"PASS: {len(queries)} reviews; 5 profiles for one withdrawal, 13 before the choice")


def controls(binary):
    rows = run(binary, (ROOT / "examples/relay/where_to_resume.metta").read_text())
    if rows != ["[RedoConsumer]", "[RedoSource]", "[Reusable]", "[Reusable]", "[Reusable]",
                "[(NotDerived RequestReplay)]",
                "[(Siblings (Rechecked (Answer (succ zero) Start)) Invalidated)]",
                "[(Siblings (Rechecked (Answer (succ zero) Start)) "
                "(Rechecked (Answer zero (Read (succ zero) zero (Read zero zero Start)))))]",
                "[(Replacement True (Answer zero (Read zero (succ zero) Start)) "
                "(NoneLeft (Read zero (succ zero) Start)))]",
                "[(Withdrawal True (Wait zero (Lam (Choose Fail Fail)) Start) "
                "(Both (Wait zero (Lam Fail) Start) (Wait zero (Lam Fail) Start)))]"]:
        raise AssertionError(rows)
    # Changing a reply and deleting it have the same verdict, not the
    # same derivation. Replay uses a separately supplied conclusion.
    proof_checks = """!(import! &self theory)
!(bind! &old (quote (Bind zero zero EmptyTable)))
!(bind! &use (quote (BindFrame (fn x (AskFor zero (fn b (Guard b (succ zero) (Return (succ x)))))) Here)))
!(bind! &new (quote (Bind zero (succ zero) EmptyTable)))
!(bind! &p (quote (Return zero)))
!(bind! &claim (review &old &p &use &new RedoConsumer))
!(bind! &proof (theory:article (theory:derive RequestReplay &claim 120000)))
!(theory:replay RequestReplay &claim &proof 120000)
!(theory:replay RequestReplay (review &old &p &use &new RedoSource) &proof 120000)
!(theory:replay RequestReplay (review &old &p &use EmptyTable RedoConsumer) &proof 120000)
!(theory:check RequestReplay (review &old &p &use EmptyTable RedoConsumer) 120000)
!(theory:check RequestReplay (review &old &p &use &new Reusable) 120000)
!(theory:check RequestReplay (review &old &p &use &new RedoSource) 120000)
!(theory:check RequestReplay (review &old &p &use (Bind zero zero &new) Reusable) 120000)
!(theory:check RequestReplay (review &old &p &use (Bind zero zero &old) Reusable) 120000)
!(theory:check RequestReplay (review &old &p &use &new RedoConsumer) 0)
!(theory:check RequestReplay (review &old &p &use &new RedoConsumer) 1)
!(theory:check RequestReplay (quote (review EmptyTable (Return Start) Here EmptyTable Reusable)) 60000)
!(theory:check RequestReplay (quote (review EmptyTable (AskFor zero (fn x Bad)) Here EmptyTable Reusable)) 60000)
"""
    got = run(binary, proof_checks)
    yes, no = "[(Checked RequestReplay)]", "[(NotDerived RequestReplay)]"
    if got != [yes, "[(Rejected article)]", "[(Rejected article)]", yes, no, no, no, yes,
               "[(Pending budget)]", "[(Pending search)]", no, no]:
        raise AssertionError(got)


def revisions(binary):
    # Equal results have different dependencies. A hidden failure can
    # have a dependency too, even though its visible multiplicity is zero.
    code = IMPORT + """
!(bind! &old (quote (Bind zero zero EmptyTable)))
!(bind! &new (quote (Bind zero (succ zero) EmptyTable)))
!(bind! &p (quote (Choose (Return zero) (AskFor zero (fn x (Choose (Return x) Fail))))))
!(bind! &leaf (quote (Answer zero Start)))
!(bind! &read (quote (Read zero zero Start)))
!(bind! &saved (Both &leaf (Both (Answer zero &read) (NoneLeft &read))))
!(bind! &expect (Siblings (Rechecked &leaf) (Siblings Invalidated Invalidated)))
!(bind! &claim (revise &old &p &saved &new &expect))
!(bind! &proof (theory:article (theory:derive RequestReplay &claim 120000)))
!(theory:replay RequestReplay &claim &proof 120000)
!(theory:replay RequestReplay (revise &old &p &saved EmptyTable &expect) &proof 120000)
!(theory:check RequestReplay (revise &old &p &saved EmptyTable &expect) 120000)
!(theory:check RequestReplay (revise &old &p &saved &old &expect) 120000)
!(theory:check RequestReplay (revise &old &p &leaf &new (Rechecked &leaf)) 120000)
!(theory:check RequestReplay (revise &old &p &saved &new Invalidated) 120000)
!(theory:check RequestReplay (revise &old &p &saved (Bind zero zero &new) &expect) 120000)
!(theory:check RequestReplay (reviseCut &new (Answer zero (Read (succ zero) zero &read)) Invalidated) 120000)
!(theory:check RequestReplay (reviseCut (Bind (succ zero) zero &new)
                              (Answer zero (Read (succ zero) zero &read)) Invalidated) 120000)
!(theory:check RequestReplay &claim 0)
"""
    yes, no = "[(Checked RequestReplay)]", "[(NotDerived RequestReplay)]"
    got = run(binary, code)
    if got != [yes, "[(Rejected article)]", yes, no, no, no, no, yes, yes, "[(Pending budget)]"]:
        raise AssertionError(got)
    print("PASS: branch revisions, including changed, withdrawn and conflicting replies")


def repair_article(binary):
    # The receiver knows the source and both worlds. It receives only
    # the derivation. It never uses the sender's saved continuations.
    old = "(Bind zero zero EmptyTable)"
    new = "(Bind zero (succ zero) EmptyTable)"
    body = "(fn x (Guard x (succ zero) (Return zero)))"
    program = f"(AskFor zero {body})"
    first = "(NoneLeft (Read zero zero Start))"
    cut = f"(Wait zero {body} Start)"
    after = "(Answer zero (Read zero (succ zero) Start))"
    claim = f"(repair {old} {program} {first} {new} {cut} {after})"
    answer, proof = run(binary, IMPORT + f"""
!(theory:infer RequestReplay (quote (repair {old} {program} {first} {new})) {BUDGET})
!(theory:article (theory:derive RequestReplay (quote {claim}) {BUDGET}))
""")
    normal = claim.replace("(fn x (Guard x ", "(Lam (Guard (idx 0) ")
    if answer != f"[(Inferred RequestReplay {normal})]" or not proof.startswith("[(derivation "):
        raise AssertionError((answer, proof[:200]))
    wrong = [
        claim.replace(first, "(NoneLeft Start)"),
        claim.replace(cut, first),
        claim.replace(after, "(Answer zero Start)"),
        claim.replace(new, f"(Bind zero zero {new})"),
        claim.replace(program, "(AskFor zero (fn x Fail))"),
    ]
    send = IMPORT + f"!(bind! &article (quote {proof[1:-1]}))\n"
    replay = run(binary, send + "".join(
        f"!(theory:replay RequestReplay (quote {goal}) &article {BUDGET})\n"
        for goal in [claim, *wrong]))
    if replay != ["[(Checked RequestReplay)]"] + ["[(Rejected article)]"] * len(wrong):
        raise AssertionError(replay)
    twice = f"(Bind zero zero {old})"
    checks = [
        f"(sharedReplies {twice} {old} {twice})",
        f"(sharedReplies {twice} {new} EmptyTable)",
        f"(repair {old} {program} {first} EmptyTable {cut} {cut})",
        f"(repair EmptyTable {program} {cut} {new} {cut} {after})",
    ]
    invalid = [*wrong, f"(sharedReplies {twice} {old} {old})"]
    rows = run(binary, IMPORT + "".join(
        f"!(theory:check RequestReplay (quote {goal}) {BUDGET})\n"
        for goal in [*checks, *invalid]))
    if rows != ["[(Checked RequestReplay)]"] * len(checks) + ["[(NotDerived RequestReplay)]"] * len(invalid):
        raise AssertionError(rows)
    print("PASS: independent repair proof replay, five mutations, repeated replies and withdrawal")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    controls(binary)
    revisions(binary)
    repair_article(binary)
    profile_counts(binary)


if __name__ == "__main__":
    main()
