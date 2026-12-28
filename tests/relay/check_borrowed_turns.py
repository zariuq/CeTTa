"""Scheduling and authority across retained Relay-to-Relay page requests."""
import argparse
from pathlib import Path
from random import Random

from check_guarded_work import GUARD
from check_principles import exact
from transport_support import ROOT, S, check, parse_row, run


def example(binary):
    exact(binary, ROOT / "examples/relay/borrowed_turns.metta",
          "(Page (ready) paused)", "(Frontier 1 1 0 fifo 80)",
          "cancelled", "cancelled", "cancelled", "watching",
          "(Page () (interrupted revoked))", "0",
          "(Page ((Page (reading reading measured) complete)) complete)",
          "5", "(Page () (interrupted revoked))")


def chain(depth, body, limits=()):
    rows = [f"!(bind! &a{depth} (work:live {body}))"]
    for i in reversed(range(1, depth)):
        cap = limits[i - 1] if i <= len(limits) else ""
        rows.append(f"!(bind! &a{i} (work:live (take &a{i+1} 4 {cap})))")
    return "\n".join(rows) + "\n"

def interruptions(binary):
    # No parent can spend an answer already in a descendant's bank.
    changes = [("", "(world:revoke &hall &g)", "revoked"),
               ("", "(commit &g &p)", "spent"),
               ("""!(bind! &change (world:grant &hall (quote (Rule (read (Active)) (New)))))
!(bind! &q (propose &change))
!(bind! &preview (preview &q))
""", "(commit &change &q)", "stale")]
    for setup, act, denial in changes:
        worker = f"(amb v v (let* (($z (+ 1 4)) ($_ {act}) ($_ (add-atom &self bad))) last))"
        for depth in (2, 4, 9):
            for budget in ("", "(Dispatches 100)", "(Dispatches tree 500)"):
                source = GUARD + setup + chain(depth, worker) + f"""
!(work:watch &a1 &g &p)
!(take &a1 4 {budget})
!(count (reify (match &self bad yes)))
!(take &a{depth} 2)
!(take &a1 4)
!(count (reify (match &self bad yes)))
"""
                stopped = f"(Page () (interrupted {denial}))"
                exact(binary, source, "watching", stopped, "0", "(Page (v v) more)", stopped, "0")

    # Independent child stops locally. Parent may process that status.
    both = GUARD + chain(2, "(amb kept (let $_ (world:revoke &hall &g) (add-atom &self bad)))")
    exact(binary, both + """
!(work:watch &a2 &g &p)
!(take &a1 4 (Dispatches tree 90))
!(count (reify (match &self bad yes)))
""", "watching", "(Page ((Page (kept) (interrupted revoked))) complete)", "0")
    # When both watches fail, the independent child owner can still drain
    # the earlier occurrence, but not once per interrupted ancestor.
    exact(binary, both + """
!(work:watch &a1 &g &p)
!(work:watch &a2 &g &p)
!(take &a1 4 (Dispatches tree 90))
!(take &a2 4)
!(take &a2 4)
!(count (reify (match &self bad yes)))
""", "watching", "watching", "(Page () (interrupted revoked))",
          "(Page (kept) (interrupted revoked))", "(Page () (interrupted revoked))", "0")


def interleavings(binary):
    # One grant, two proposals. Spending the second does not spend the
    # first. The parent reads a refusal, never the subsequent effect.
    exact(binary, GUARD + """
!(bind! &q (propose &g))
!(bind! &seen (preview &q))
!(bind! &b (work:live (let* (($_ (commit &g &q)) ($_ (add-atom &self bad))) late)))
!(bind! &a (work:live (take &b 1)))
!(work:watch &a &g &p)
!(work:watch &b &g &q)
!(take &a 1 (Dispatches tree 100))
!(work:view &b)
!(count (reify (match &self bad yes)))
""", "watching", "watching", "(Page ((Page () (interrupted spent))) complete)",
          "(interrupted spent)", "0")
    prefix = chain(2, "(amb alpha beta)") + "!(take &a1 1 (Dispatches tree 6))\n"
    pause = "(Page () paused)"
    for op, row, status in [
            ("!(take &a2 1)", "(Page (alpha) more)", "invalidated"),
            ("!(work:cancel &a2)", "cancelled", "cancelled"),
            ("!(work:schedule &a2 dfs)", "dfs", "invalidated")]:
        exact(binary, prefix + op + "\n!(take &a1 1 (Dispatches tree 100))",
              pause, row, f"(Page ({status}) complete)")
    exact(binary, prefix + """!(bind! &again (work:transfer &a2))
!(take &a1 1)
!(take &again 2)
""", pause, "(Page (moved) complete)", "(Page (alpha beta) complete)")
    exact(binary, GUARD + prefix + """!(work:watch &a1 &g &p)
!(world:revoke &hall &g)
!(take &a1 1)
!(take &a2 2)
""", pause, "watching", "revoked", "(Page () (interrupted revoked))",
          "(Page (alpha beta) complete)")

def scheduler(binary):
    # A nested silent job cannot occupy the visit of a runnable neighbour.
    exact(binary, """
!(import! &self rotation)
(= (silent) (silent))
!(bind! &radio (work:live (silent)))
!(bind! &desk (work:live (take &radio 1)))
!(bind! &next (search 42))
!(rotation:run Fair 1 (Dispatches tree 20) 3 () ((Job listen &desk None) (Job next &next None)))
!(work:view &desk)
!(work:view &radio)
""", "(Run Fair (Stop BudgetReached) (Active (listen)) (Waiting ()) "
          "(Retired ((Done next complete))) (Emits ((Emit next 42))) "
          "(Log ((Turn 0 listen paused ()) (Turn 1 next complete (42)) (Turn 2 listen paused ()))))",
          "(Frontier 0 1 0 fifo 40)", "(Frontier 0 1 0 fifo 34)")
    # A still-active local outer limit may cross several tree cuts.
    # This one pays for the whole child call once. In particular a tiny
    # caller visit cannot invent an empty page inside the program.
    prefix = chain(3, "(amb apple apple pear)", ("(Dispatches 7)",))
    ordinary = run(binary, prefix + "!(take &a1 1)\n!(work:view &a1)")
    check(ordinary[0] == "[(Page ((Page ((Page (apple apple pear) complete)) complete)) complete)]", ordinary)
    for k in (1, 2, 5, 29):
        calls = f"!(take &a1 1 (Dispatches tree {k}))\n" * 36
        rows = run(binary, GUARD + prefix + "!(work:watch &a1 &g &p)\n" + calls + "!(work:view &a1)")
        check(rows[0] == "[watching]" and [r for r in rows[1:] if r not in
              ("[(Page () paused)]", "[(Page () complete)]")] == ordinary, (k, ordinary, rows))


def split(binary):
    # Compare independently materialized inputs, not nested authority tokens.
    rng = Random(6904)
    for i in range(32):
        depth = rng.randint(2, 8)
        limits = [rng.choice(("", "", "(Dispatches 7)", "(Dispatches 40)",
                              "(Dispatches tree 5)", "(Dispatches tree 200)", "3", "50"))
                  for _ in range(depth-1)]
        values = [rng.randrange(4) for _ in range(rng.randint(1, 5))]
        leaf = "(amb " + " ".join(f"(+ 1 {n})" for n in values) + ")"
        setup = chain(depth, leaf, limits)
        views = "\n".join(f"!(work:view &a{j})" for j in range(1, depth+1))
        def observe(quanta):
            calls = "".join(f"!(take &a1 1 (Dispatches tree {q}))\n" for q in quanta)
            rows = run(binary, setup + calls + views)
            check(len(rows) == len(quanta)+depth, rows)
            pages = [parse_row(row) for row in rows[:-depth]]
            check(all(p[0] == S("Page") and p[2] in (S("paused"), S("complete"))
                      for p in pages), pages)
            return [x for p in pages for x in p[1]], rows[-depth:]
        k = rng.randint(0, 100)
        chunks = [1] * k if i % 2 == 0 else [rng.randrange(10) for _ in range(24)]
        short = observe(chunks or [0])
        long = observe([sum(chunks)])
        check(short == long, (setup, chunks, short, long))


def priced(depth, n, watched):
    source = GUARD + "(= (silent) (silent))\n" + chain(depth, "(silent)")
    if watched == "distinct":
        for i in range(1, depth+1):
            source += f"""!(bind! &g{i} (world:grant &hall (quote (Rule (read (Active)) (,)))))
!(bind! &p{i} (propose &g{i}))
!(bind! &seen{i} (preview &p{i}))
!(work:watch &a{i} &g{i} &p{i})
"""
    elif watched == "shared":
        source += "".join(f"!(work:watch &a{i} &g &p)\n" for i in range(1, depth+1))
    source += f"!(take &a1 1 (Dispatches tree {n}))\n!(work:view &a1)"
    rows = (["[watching]"] * depth if watched != "none" else []) + [
        "[(Page () paused)]", f"[(Frontier 0 1 0 fifo {n})]"]
    return source, rows


def benchmark(binary):
    from transport_support import measure_cmd
    print("depth ticks watchers instructions peak_KiB seconds")
    for d, n in [(1, 1), (1, 10000), (12, 10000), (96, 10000)]:
        for watch in ('none', 'shared', 'distinct'):
            source, expected = priced(d, n, watch)
            cost = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", source], 3, expected)
            print(d, n, watch, *cost, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    example(binary)
    interruptions(binary)
    interleavings(binary)
    scheduler(binary)
    split(binary)
    print("PASS: nested page authorities, private banks, alias changes and 32 split-visit comparisons")
    if args.bench:
        benchmark(binary)


if __name__ == "__main__":
    main()
