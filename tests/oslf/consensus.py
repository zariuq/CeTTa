"""An ordinary family of OSLF laws and a separately checked agreement theorem."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import tempfile

from laws import ask
from structural import run


SOURCE = Path("examples/oslf/Consensus.module")
MEMBERS = SOURCE.with_name("Quorums.module")
CLIENT = SOURCE.with_name("consensus.metta")
RELATION = "(everyOf Group (box (typed Voter)))"
PAIRS = "(everyOf PairSort (box (typed Voter)))"


def powerset(n):
    return [frozenset(i for i in range(n) if mask & (1 << i)) for mask in range(1 << n)]


def present(n, groups):
    voters = ''.join(f'V{i} . |- : Voter;' for i in range(n))
    ids = ''.join(f'G{i} . |- : Group;' for i in range(len(groups)))
    rows = [(i, v) for i, g in enumerate(groups) for v in sorted(g)]
    # Preserve the second derivation of the same membership.
    if rows:
        rows.append(rows[0])
    steps = ''.join(f'R{k} : "G{i}" ~> "V{v}";' for k, (i, v) in enumerate(rows))
    return f'''Module Example {{
      Theory Membership() {{ Types {{ Group; Voter; }} }}
      Theory Family(x:Membership) {{
        x Terms {{ {voters} {ids} }}
        Rewrites {{ {steps} }}
      }}
      theory Family(Membership())
    }}'''


def verify_family(cmd, folder, n, groups, relay, f):
    member = folder / MEMBERS.name
    member.write_text(present(n, groups))
    module = folder / SOURCE.name
    minimum = min(len(x & y) for x in groups for y in groups)
    cells = ask(cmd, module, PAIRS, "established", rounds=1)
    actual = {row["term"]: set(row["targets"]) for row in cells["observations"]}
    expected = {f'("Pair" ("G{i}") ("G{j}"))': {f'("V{v}")' for v in x & y}
                for i, x in enumerate(groups) for j, y in enumerate(groups)}
    assert actual == expected and len(cells["observations"]) == len(groups)**2
    for k in range(1, n+2):
        law = f"(law Conditions overlap {k})"
        ask(cmd, module, law, "established" if minimum >= k else "refuted", rounds=1)
    served = all(any(off.isdisjoint(group) for group in groups) for off in powerset(n) if len(off) <= f)
    ask(cmd, module, f"(law Conditions available {f+1})", "established" if served else "refuted", rounds=1)
    if relay:
        checked = evaluate(relay, "Three", f, family=member)
        assert checked == result(minimum, f), (groups, f, checked)


def result(minimum, f):
    return f"[(Result {minimum} {'Checked' if minimum > f else 'Rejected'})]"


def evaluate(relay, stage, f, output=False, **files):
    grants = {"spec": SOURCE, "family": MEMBERS, **files}
    flags = [arg for key, path in grants.items() for arg in ("--relay-fs", key, path)]
    return run([relay], "--quiet", "--lang", "relay", *flags, CLIENT, stage, str(f),
               *(["print"] if output else [])).strip()


def controls(cmd, relay, folder):
    for name in ("Three", "AllFour"):
        for f in (0, 1, 2):
            assert evaluate(relay, name, f) == result(2, f)
    for f in (-1, 5):
        assert evaluate(relay, "Three", f) == "[InvalidFamily]"
    printed = evaluate(relay, "Three", 1, output=True)
    assert printed.startswith("[(Proposal ") and printed.endswith(")]")
    proposal = printed[len("[(Proposal "):-2]
    path = folder / "witness"
    path.write_text(proposal)
    assert evaluate(relay, "Three", 1, witness=path) == result(2, 1)
    # This diagonal has three witnesses, and either increasing pair works.
    old = ("(addCover q0 q0 0 v0 1 (byGap 0 0) member_q0_v0 member_q0_v0 "
           "(addCover q0 q0 1 v1 0 (byGap 1 0) member_q0_v1 member_q0_v1 (endCover q0 q0 2)))")
    alternate = ("(addCover q0 q0 0 v1 1 (byGap 0 1) member_q0_v1 member_q0_v1 "
                 "(addCover q0 q0 2 v2 0 (byGap 2 0) member_q0_v2 member_q0_v2 (endCover q0 q0 3)))")
    assert old in proposal
    path.write_text(proposal.replace(old, alternate))
    assert evaluate(relay, "Three", 1, witness=path) == result(2, 1)
    for actual, bad in [
        ("member_q0_v1 member_q1_v1", "member_q0_v1 member_q0_v1"),
        ("member_q0_v1 member_q1_v1", "member_q0_v2 member_q1_v2"),
        ("(byGap 0 1)", "(byGap 0 2)"),
        (old, "(endCover q0 q0 0)"),
        (old, old.replace("v1", "v0")),
        ("(Case q2 ", "(Case q1 "),
        ("(Case q1 (Lam", "(Case q0 (Lam")]:
        changed = proposal.replace(actual, bad, 1)
        assert changed != proposal, actual
        path.write_text(changed)
        assert evaluate(relay, "Three", 1, witness=path) == "[(Result 2 Rejected)]"
    for query, grant in ((RELATION, "members"), (PAIRS, "common")):
        evidence = run(cmd, "--ask", SOURCE, query, "1")
        path.write_text(evidence)
        assert evaluate(relay, "Three", 1, **{grant: path}) == result(2, 1)
        assert evaluate(relay, "AllFour", 1, **{grant: path}) == "[InvalidFamily]"
        for altered in (evidence.replace('"complete":true', '"complete":false', 1),
                        evidence.replace('Cid', 'Ada', 1), evidence + '[]'):
            assert altered != evidence
            path.write_text(altered)
            assert evaluate(relay, "Three", 1, **{grant: path}) == "[InvalidFamily]"
    print("Relay checks the original and alternative proof and rejects altered pairs, facts, counts and order")


def values(cmd):
    for stage, family, query, expected in [
            ("Poll", "Votes", "waiting", "Pending"), ("Accepted", "Votes", "accepted", "Yes"),
            ("Refused", "Votes", "refused", "No"), ("Channel", "Delivery", "lost", "Never"),
            ("Channel", "Delivery", "sent", "Possible"), ("Channel", "Delivery", "arrived", "Certain"),
            ("Poll", "Ballots", "silent", "Silent"), ("Accepted", "Ballots", "positive", "For"),
            ("Refused", "Ballots", "negative", "Against"), ("Conflicting", "Ballots", "conflict", "Both")]:
        data = ask(cmd, f"{SOURCE}#{stage}", f"(law {family} {query})", "established")
        assert data["value"] == expected
    low = ask(cmd, f"{SOURCE}#Poll", "(law Votes waiting)", "suspended", rounds=0)
    assert "value" not in low
    print("Three decisions, four ballot reports and three coupled delivery values passed, separately from suspension")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    parser.add_argument("--relay", type=Path)
    args = parser.parse_args()
    cmd = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    relay = args.relay.resolve() if args.relay else None
    values(cmd)
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        folder = Path(directory)
        (folder / SOURCE.name).write_text(SOURCE.read_text())
        for i, groups in enumerate(combinations(powerset(3), 2)):
            verify_family(cmd, folder, 3, groups, relay, i % 2)
        print("112 thresholds and every ordered pair in 28 families including disjoint and duplicate cases passed")
        for stage, overlap, available, service in [
            ("Three", "overlap", "available", False),
            ("AllFour", "thresholdOverlap", "thresholdAvailable", True)]:
            model = f"{SOURCE}#{stage}"
            ask(cmd, model, f"(law Conditions {overlap} 2)", "established")
            ask(cmd, model, f"(law Conditions {available} 2)", "established" if service else "refuted")
            ask(cmd, model, f"(law Conditions {available} 3)", "refuted")
        for bad in ("(law Conditions overlap -1)", "(law Conditions overlap)",
                    "(law Conditions overlap 1 2)", "(law Conditions missing 2)",
                    "(law Conditions thresholdOverlap 2)"):
            run(cmd, "--ask", SOURCE, bad, ok=False)
        # Exact threshold families. Availability quantifies over all sets
        # of at most f+u unavailable voters, independently of fault identity.
        for n in range(1, 5):
            for q in range(1, n+1):
                groups = [subset for subset in powerset(n) if len(subset) == q]
                (folder / MEMBERS.name).write_text(present(n, groups))
                for f, u in [(0, 0), (0, 1), (1, 0), (1, 1)]:
                    model = folder / SOURCE.name
                    ask(cmd, model, f"(law Conditions overlap {f+1})",
                        "established" if 2*q > n+f else "refuted")
                    ask(cmd, model, f"(law Conditions available {f+u+1})",
                        "established" if q+f+u <= n else "refuted")
        print("Threshold families agree on safety and availability at the fault and service boundaries")
        if relay:
            controls(cmd, relay, folder)


if __name__ == "__main__":
    main()
