"""An occurrence-line oracle for selective replay of simultaneous firings."""
import argparse
from pathlib import Path
import random

from check_together import HISTORY, check, run, team


def edit(name, selection, output):
    return f"""
!(bind! &{name} (world:grant &hall (quote (Rule {selection} {output}))))
!(commit &{name} (propose &{name}))
"""


save = "!(bind! &p (propose &round))\n"
refresh = "!(world:revalidate &round &p)\n"
commit = "!(commit &round &p)\n"
facts = "!(world:facts &hall)\n"
roles = {"a": ("(k $i)", "(take (A $i))", "(L $i)"),
         "b": ("(k $j)", "(read (B $j))", "(R $j)")}
receipt = "(Firing move (a (L 2)) (b (R 2)))"
success = f"(Committed {receipt})"


def controls(binary):
    # Same ordered contents and mutation count; only the selected A's life differs.
    start = team("(Note) (B 2) (A 2) (A 2)", roles) + save
    same = "((B 2) (A 2) (A 2))"
    drop = edit("drop", "(take (Note))", "(,)")
    renew = edit("renew", "(take (, (Note) (A 2)))", "(A 2)")
    check(binary, start + drop + facts + commit + refresh * 2 + commit + refresh + facts,
          "(Committed ())", same, "stale", "revalidated", "current", success, "spent",
          "((B 2) (A 2) (L 2) (R 2))")
    check(binary, start + renew + facts + commit + refresh + commit + facts,
          "(Committed ((A 2)))", same, "stale", "lost-occurrence", "stale", same)
    # A new, now earlier, legal selection is NOT the old proposal.
    setup = team("(A 1) (A 2) (B 2)", roles) + save
    check(binary, setup + edit("enable", "(read (B 2))", "(B 1)") +
          "!(preview (propose &round))" + refresh + commit + facts, "(Committed ((B 1)))",
          "(Firing move (a (L 1)) (b (R 1)))", "revalidated", success,
          "((A 1) (B 2) (B 1) (L 2) (R 2))")
    # New rows, newly selected rows, and a replacement of the READ (not the take).
    check(binary, start + edit("refreshB", "(take (B 2))", "(B 2)") + refresh,
          "(Committed ((B 2)))", "lost-occurrence")
    grouped = {**roles, "a": ("(k $i)", "(take (, (Note) (A $i)))", "(L $i)")}
    check(binary, team("(X) (Note) (B 2) (A 2)", grouped) + save +
          edit("shift", "(take (X))", "(News)") + refresh + commit + facts,
          "(Committed ((News)))", "revalidated", success, "((B 2) (News) (L 2) (R 2))")
    # A failed check cannot advance the frontier of trusted negatives.
    guarded = {**roles, "a": ("(k $i)", "(, (take (A $i)) (absent (Stop $i)))", "(L $i)")}
    setup = team("(Note) (B 2) (A 2)", guarded) + save
    check(binary, setup + edit("stop", "(read (B 2))", "(Stop 2)") + refresh * 2 + commit +
          drop + refresh + edit("clear", "(take (Stop 2))", "(,)") + refresh + commit,
          "(Committed ((Stop 2)))", "blocked", "blocked", "stale", "(Committed ())",
          "blocked", "(Committed ())", "revalidated", success)
    joint = setup.replace("(Stop $i)", "(, (Link $i $v) (Ban $v))").replace("(Note)", "(Link 2 7)")
    for n in (7, 8):
        check(binary, joint + edit("ban", "(read (B 2))", f"(Ban {n})") + refresh + commit,
              f"(Committed ((Ban {n})))", "blocked" if n == 7 else "revalidated",
              "stale" if n == 7 else success)
    # No extra authority. A fresh grant, a receipt or a reorder is not sufficient.
    check(binary, start + drop + """!(world:revalidate (Together &b &a) &p)
          !(world:revalidate &round (preview &p))
          !(world:revalidate &a &p)
          !(world:revalidate &round &p)
          !(world:revoke &hall &b)""" + refresh + commit,
          "(Committed ())", "unauthorized", "unauthorized", "requires-team", "revalidated",
          "revoked", "revoked", "revoked")
    check(binary, start + drop + "!(add-atom &self (quote (: witness Nat)))" + refresh + commit,
          "(Committed ())", "changed-theory", "stale")
    # Higher-order port, renamed binders, new causal edge and no authority in history.
    ho = HISTORY.read_text().split("!(bind! &first")[0]
    out = run(binary, ho + "!(bind! &p (propose &both))" +
              edit("shift", "(take (Send west 42))", "(Other)") +
              "!(world:revalidate &both &p) !(commit &both &p) !(world:history &hall)")
    if (out[:3] != ["[requires-team]", "[(Committed ((Other)))]", "[revalidated]"] or
            out[3] != "[(Committed (Firing dispatch (send (Delivered east 42)) (witness (Witnessed east))))]" or
            "(Event 9 (8 5) Revalidated)" not in out[4] or "(Event 10 (8 9) (Committed " not in out[4] or
            "NativeHandle" in out[4]):
        raise AssertionError(out)


def history(binary, seed):
    """Stable deletion, fresh insertion; no use of ranks, ranges or watermarks."""
    rng = random.Random(seed)
    values = ["(A 2)", "(B 2)", "(Base)"] + [f"(Tag {i})" for i in range(10)]
    rng.shuffle(values)
    bag = list(enumerate(values))
    births = len(bag)
    selected = {i for i, label in bag if label in ("(A 2)", "(B 2)")}
    roles_here = {**roles, "a": ("(k $i)", "(, (take (A $i)) (absent (Stop $i)))", "(L $i)")}
    parts = [team(" ".join(values), roles_here), save]
    expected = []
    observed = set()
    for j in range(8):
        movable = [label for _, label in bag if label.startswith(("(Tag ", "(Stop "))]
        remove = rng.sample(movable, rng.randint(0, min(len(movable), 4)))
        add = [f"(Tag {rng.randrange(16)})" for _ in range(rng.randrange(4))]
        if j == 5 and seed % 3 == 0:
            label = rng.choice(["(A 2)", "(B 2)"])
            remove.append(label)
            add.append(label)
        if rng.random() < 0.33:
            add.append(f"(Stop {rng.choice([1, 2])})")
        if not (remove or add):
            add.append("(Tag 0)")
        take = " ".join(f"(take {x})" for x in remove)
        makes = " ".join(add)
        parts.append(edit(f"edit{j}", f"(, (read (Base)) {take})", f"(, {makes})"))
        expected.append(f"(Committed ({makes}))")
        for value in remove:
            bag.pop(next(k for k, row in enumerate(bag) if row[1] == value))
        bag.extend(enumerate(add, births))
        births += len(add)
        if j % 2:
            verdict = ("lost-occurrence" if not selected.issubset(i for i, _ in bag) else
                       "blocked" if any(label == "(Stop 2)" for _, label in bag) else
                       "revalidated")
            parts.append(refresh)
            expected.append(verdict)
            observed.add(verdict)
    parts.extend([commit, facts])
    end = [label for _, label in bag]
    if verdict == "revalidated":
        end.remove("(A 2)")
        end.extend(["(L 2)", "(R 2)"])
        expected.append(success)
    else:
        expected.append("stale")
    expected.append("(" + " ".join(end) + ")")
    check(binary, "\n".join(parts), *expected)
    return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    binary = parser.parse_args().binary.resolve(strict=True)
    controls(binary)
    outcomes = set.union(*(history(binary, seed) for seed in range(96)))
    if outcomes != {"lost-occurrence", "blocked", "revalidated"}:
        raise AssertionError(outcomes)
    print("PASS: selective team replay, 96 histories of 8 edits and 4 rechecks")


if __name__ == "__main__":
    main()
