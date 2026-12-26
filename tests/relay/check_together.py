"""Cross-check one-cut participant admission against physical-slot enumeration."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import subprocess


def team(facts, roles, name="move"):
    roster = f"(Team {name} {' '.join(roles)})"
    source = [f"!(bind! &hall (world:new (quote ({facts}))))"]
    for role, (ports, match, outputs) in roles.items():
        spec = f"(Participant {roster} {role} (Ports {ports}) (Rule {match} {outputs}))"
        source.append(f"!(bind! &{role} (world:grant &hall (quote {spec})))")
    members = " ".join(f"&{role}" for role in roles)
    source.append(f"!(bind! &round (Together {members}))")
    return "\n".join(source) + "\n"


HISTORY = Path(__file__).resolve().parents[2] / "examples/relay/together.metta"
ATTEMPT = """!(bind! &proposal (propose &round))
!(preview &proposal) !(commit &round &proposal) !(world:facts &hall)"""
REFUSE = "!(propose &round) !(world:facts &hall)"


def run(binary, source):
    result = subprocess.run([binary, "--quiet", "--lang", "relay", "-e", source],
                            capture_output=True, text=True, timeout=15)
    if result.returncode or result.stderr:
        raise AssertionError((source, result))
    return result.stdout.splitlines()


def check(binary, source, *expected):
    got = run(binary, source)
    if got != [f"[{value}]" for value in expected]:
        raise AssertionError((source, expected, got))


def controls(binary):
    base = "(A 1) (A 2) (B 2)"
    left = "(c $x)", "(take (A $x))", "(L $x)"
    right = "(c $y)", "(take (B $y))", "(R $y)"
    roles = {"left": left, "right": right}
    standard = team(base, roles)
    firing = "(Firing move (left (L 2)) (right (R 2)))"
    check(binary, standard + """!(propose &left)
          !(propose (Together &left &left))
          !(propose (Together &right &left))
          !(propose (Joint 4 &left &right))
          !(bind! &p (propose &round))
          !(commit (Together &right &left) &p)
          !(commit &round (preview &p))
          !(world:facts &hall)
          !(commit &round &p)
          !(commit &round &p)
          !(world:facts &hall)""",
          "requires-team", "duplicate-grant", "wrong-team", "unauthorized",
          "unauthorized", "unauthorized", f"({base})", f"(Committed {firing})",
          "spent", "((A 1) (L 2) (R 2))")
    check(binary, standard.replace("(c $y)", "(d $y)") + REFUSE,
          "unlinked-port", f"({base})")
    check(binary, standard.replace("(Team move", "(Team other", 1) + REFUSE,
          "wrong-team", f"({base})")
    check(binary, standard + """
          !(bind! &old (propose &round))
          !(bind! &edit (world:grant &hall (quote (Rule (take (A 2)) (A 2)))))
          !(commit &edit (propose &edit))
          !(commit &round &old)
          !(world:facts &hall)""", "(Committed ((A 2)))", "stale", "((A 1) (B 2) (A 2))")
    check(binary, standard + """
          !(bind! &fork (world:fork &hall))
          !(bind! &other (world:grant &fork (quote (Participant (Team move left right)
            right (Ports (c $y)) (Rule (take (B $y)) (R $y))))))
          !(propose (Together &left &other))
          !(world:facts &fork)""", "unauthorized", f"({base})")
    checked = standard.replace("(quote (Participant (Team move left right) right",
                               "(quote (Requires (Has (Refl zero) (Id Nat zero zero)) "
                               "(Participant (Team move left right) right").replace("(R $y)", "(R $y))")
    check(binary, checked + """
          !(bind! &old (propose &round)) !(preview &old)
          !(add-atom &self (quote (: x Nat)))
          !(propose &round) !(commit &round &old) !(world:facts &hall)""",
          firing, "changed-theory", "changed-theory", f"({base})")
    # A late reply can wake a selected publication, not authorize it.
    wake = standard + """!(bind! &p (propose &round))
          !(let* (($h (work:live (let 1 (+ $reply 0) (commit &round &p))))
                  ($start (take $h 1)) ($v (preview &p))
                  ($_ (world:revoke &hall &right))
                  ($n (work:input $h $reply 1)))
            (Decision $start $v $n (take $h 1) (world:facts &hall)))"""
    check(binary, wake,
          f"(Decision (Page () waiting) {firing} 1 (Page (revoked) complete) ({base}))")
    check(binary, wake.replace("(world:revoke &hall &right)", "(preview &p)"),
          f"(Decision (Page () waiting) {firing} 1 (Page ((Committed {firing})) complete) "
          "((A 1) (L 2) (R 2)))")
    # Spending a ticket and changing the store are different events.
    readers = {r: ("", "(read (Key))", "(,)") for r in ("x", "y")}
    read_only = team("(Key)", readers)
    committed = "(Committed (Firing move (x) (y)))"
    check(binary, read_only + """!(bind! &a (propose &round)) !(bind! &b (propose &round))
          !(commit &round &a) !(commit &round &b) !(commit &round &a) !(world:facts &hall)""",
          committed, committed, "spent", "((Key))")
    # Spelling does not share variables. Multiple makes, including no
    # makes for a participant, retain their grouping in the receipt.
    private = {"one": ("", "(take (A $x))", "(, (Got $x) (Got $x))"),
               "two": ("", "(take (B $x))", "(,)")}
    view = "(Firing move (one (Got 1) (Got 1)) (two))"
    check(binary, team("(A 1) (B 2)", private) + ATTEMPT, view, f"(Committed {view})",
          "((Got 1) (Got 1))")
    # Sharing a read is legal; sharing an occurrence with any take is not.
    for copies, kinds in product(range(1, 4), product(("read", "take"), repeat=3)):
        members = {role: ("", f"({kind} (Key))", "(,)")
                   for role, kind in zip("abc", kinds)}
        takes = kinds.count("take")
        facts = " ".join(["(Key)"] * copies)
        setup = team(facts, members)
        if copies < takes + int("read" in kinds):
            check(binary, setup + REFUSE, "no-match", f"({facts})")
        else:
            receipt = "(Firing move (a) (b) (c))"
            observed = ATTEMPT.replace("!(world:facts &hall)", "!(Facts (world:facts &hall))")
            check(binary, setup + observed, receipt, f"(Committed {receipt})",
                  "(Facts (" + " ".join(["(Key)"] * (copies-takes)) + "))")
    loan = {"p": ("", "(take (Key))", "(Key)"), "q": ("", "(take (Key))", "(Key)")}
    check(binary, team("(Key)", loan) + REFUSE, "no-match", "((Key))")
    check(binary, team("(Key)", {"p": ("", "(take (Key))", "(Exit)"),
                               "q": ("", "(read (Exit))", "(Out)")}) + REFUSE,
          "no-match", "((Key))")
    # Each role has two choices; every pair has a solution. All three
    # share the same port, on which the triple has no common answer.
    domains = {"a": (1, 2), "b": (2, 3), "c": (1, 3)}
    facts = " ".join(f"(Can {r} {x})" for r in domains for x in domains[r])
    for names in ["ab", "bc", "ac", "abc"]:
        trio = {r: (f"(key ${r})", f"(read (Can {r} ${r}))", f"(Chose {r} ${r})")
                for r in names}
        setup = team(facts, trio)
        common = set.intersection(*(set(domains[r]) for r in names))
        if not common:
            check(binary, setup + REFUSE, "no-match", f"({facts})")
        else:
            winner, = common
            receipts = " ".join(f"({r} (Chose {r} {winner}))" for r in names)
            check(binary, setup + "!(preview (propose &round))", f"(Firing move {receipts})")
    # Guards observe the pre-state. An edit between selection and commit invalidates it.
    forbid = {"one": ("(c $x)", "(, (take (A $x)) (absent (Ban $x)))", "(Seen $x)"),
              "two": ("(c $y)", "(take (B $y))", "(Ban $y)")}
    view = "(Firing move (one (Seen 2)) (two (Ban 2)))"
    check(binary, team(base, forbid) + ATTEMPT, view, f"(Committed {view})",
          "((A 1) (Seen 2) (Ban 2))")
    check(binary, team(base, forbid) + """
          !(bind! &old (propose &round))
          !(bind! &stop (world:grant &hall (quote (Rule (read (B 2)) (Ban 2)))))
          !(commit &stop (propose &stop)) !(commit &round &old)
          !(propose &round) !(world:facts &hall)""",
          "(Committed ((Ban 2)))", "stale", "no-match", f"({base} (Ban 2))")
    example = HISTORY.read_text()
    events = run(binary, example)
    preview = "(Firing dispatch (send (Delivered east 42)) (witness (Witnessed east)))"
    before = ("((Send west 42) (Send east 42) (Receive west (Lam (Delivered west (idx 0)))) "
              "(Receive east (Lam (Delivered east (idx 0)))) (Inspect east (Lam (Delivered east (idx 0)))) "
              "(Clear east))")
    after = ("((Send west 42) (Receive west (Lam (Delivered west (idx 0)))) "
             "(Clear east) (Delivered east 42) (Witnessed east))")
    wanted = ["requires-team", preview, before, "revoked", "revoked", "unauthorized",
              f"(Committed {preview})", "spent", after]
    if (events[:-1] != [f"[{s}]" for s in wanted] or
            "(Event 7 (1 5 6) (Refused revoked))" not in events[-1] or
            f"(Event 10 (1 2 8) (Proposed {preview}))" not in events[-1] or
            f"(Event 11 (1 10) (Committed {preview}))" not in events[-1] or
            "NativeHandle" in events[-1]):
        raise AssertionError(events)
    mismatch = example.split("!(bind! &first")[0].replace(
        "(fn z (Delivered east z))", "(fn z (Different east z))")
    check(binary, mismatch + "!(propose &both)", "requires-team", "no-match")
    for bad in ["(Ports (c $z))", "(Ports (c $x) (c $x))", "(Ports (c blue))",
                "(Ports (c $x) (d $x))"]:
        actual = run(binary, standard.split("!(bind! &right")[0].replace("(Ports (c $x))", bad))
        if len(actual) != 1 or not actual[0].endswith(" ExpectedRule)]"):
            raise AssertionError((bad, actual))


def compare(binary, seed):
    """Enumerate physical slot assignments, not permutations of store updates."""
    rng = random.Random(seed)
    roles = range(rng.randrange(2, 5))
    stock = [rng.randrange(3) for _ in range(rng.randrange(1, 7))]
    allowed = [{x for x in range(3) if rng.random() < 0.8} for _ in roles]
    stop = [{x for x in range(3) if rng.random() < 0.15} for _ in roles]
    shared = rng.choice([False, True])
    access = [rng.choice(["read", "take"]) for _ in roles]
    stable = [f"(Can r{i} {x})" for i in roles for x in sorted(allowed[i])]
    stable += [f"(Stop r{i} {x})" for i in roles for x in sorted(stop[i])]
    facts = " ".join([f"(Slot {x})" for x in stock] + stable)
    specs = {f"r{i}": ("(site $v)" if shared else "",
                       f"(, (read (Can r{i} $v)) ({access[i]} (Slot $v)) (absent (Stop r{i} $v)))",
                       f"(Used r{i} $v)") for i in roles}
    legal = set()
    for assignment in product(range(len(stock)), repeat=len(roles)):
        vals = [stock[j] for j in assignment]
        if shared and len(set(vals)) > 1:
            continue
        if any(vals[i] not in allowed[i] - stop[i] for i in roles):
            continue
        taken = [assignment[i] for i in roles if access[i] == "take"]
        if any(assignment.count(j) != 1 for j in taken):
            continue
        view = "(Firing move " + " ".join(f"(r{i} (Used r{i} {vals[i]}))" for i in roles) + ")"
        remaining = [f"(Slot {x})" for j, x in enumerate(stock) if j not in taken]
        outputs = [f"(Used r{i} {vals[i]})" for i in roles]
        # Compare as a bag: the order among unchanged physical copies
        # is deliberately invisible to this observer.
        legal.add((view, tuple(sorted(Counter(remaining + stable + outputs).items()))))
    setup = team(facts, specs)
    if not legal:
        check(binary, setup + REFUSE, "no-match", f"({facts})")
        return False
    actual = run(binary, setup + ATTEMPT)
    if len(actual) == 3:
        view, committed, state = actual
        bag = Counter(f"({a})" for a in state[3:-3].split(") ("))
        if (committed == f"[(Committed {view[1:-1]})]" and
                (view[1:-1], tuple(sorted(bag.items()))) in legal):
            return True
    raise AssertionError((seed, setup, actual, legal))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    binary = parser.parse_args().binary.resolve(strict=True)
    controls(binary)
    runs = 128
    successes = sum(compare(binary, i) for i in range(runs))
    if not 0 < successes < runs:
        raise AssertionError("both enabling and disabling worlds are required")
    print(f"PASS: simultaneous controls and {runs} slot comparisons "
          f"({successes} enabled, {runs-successes} disabled)")


if __name__ == "__main__":
    main()
