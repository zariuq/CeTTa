#!/usr/bin/env python3
"""Adversarial and differential tests for the higher-order funded-race observer.

Avoids Python assert statements so every check executes identically under both
python3 and python3 -O.
"""
import argparse
from collections import deque
from pathlib import Path
import random
import subprocess

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE_FUNDED = ROOT / "examples/relay/funded_race.metta"


class Failure(RuntimeError):
    pass


def require(label, condition, detail=""):
    if not condition:
        raise Failure(f"FAIL [{label}]: {detail}")


class FundedRunner:
    """Use the installed opt-in module, including its registry entry."""

    def __init__(self, binary):
        self.binary = Path(binary).resolve(strict=True)
        self.count = 0

    def run_program(self, source, quiet=True):
        self.count += 1
        args = [str(self.binary), "--lang", "relay"]
        if quiet:
            args.append("--quiet")
        done = subprocess.run([*args, "--expr", source], cwd=ROOT, text=True,
                              capture_output=True, timeout=60)
        return done.stdout, done.stderr, done.returncode

    def check_lines(self, label, source, expected, quiet=True):
        out, err, rc = self.run_program(source, quiet=quiet)
        require(label, rc == 0 and err == "", f"rc={rc} err={err!r} out={out!r}")
        got = out.splitlines()
        require(label, got == expected, f"\n  got:      {got}\n  expected: {expected}")


# ── 1. Flagship example replay ──────────────────────────────────────────────

def test_example_funded_race(runner):
    source = EXAMPLE_FUNDED.read_text()
    expected = [
        "[May]",
        "[Closed]",
        "[MustNot]",
        "[(MustNotWithin 4)]",
        "[(MustNotWithin 1)]",
        "[May]",
        "[May]",
        "[MustNot]",
        "[May]",
        "[(Stale (Escapes (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0)) lend (Race (Purse 5) (Unlocked False) (Burned False) (Loans 1))))]",
        "[(Rejected (NoStep (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0)) lend (Race (Purse 5) (Unlocked False) (Burned False) (Loans 1))))]",
        "[MustNot]",
        "[Paused]",
        "[Undecided]",
        "[May]",
    ]
    runner.check_lines("example_funded_race", source, expected)


# ── 2. Environments, bounded depths, unlimited loans, post-unlock safety ────

def test_environments_and_bounds(runner):
    prog = """
!(import! &self funded)
(= (s0) (funded:race-start 2))
(= (solo) (funded:race-solo 1 5))
(= (lending) (funded:race-with-lender 1 5 3 1))
(= (post-unlock) (Race (Purse 1) (Unlocked True) (Burned False) (Loans 0)))
(= (unlimited-10) (funded:race-with-lender 1 10 3 Unlimited))

; Depth-0 check on start state
!(funded:check-within (lending) (s0) (funded:is-burned) 0
   (funded:observe-within (lending) (s0) (funded:is-burned) 0 0))

; Depth-1 cert on lending satisfies bound 1, fails bound 2 (ShortBound)
!(bind! &d1 (funded:observe-within (lending) (s0) (funded:is-burned) 1 10))
!(funded:kind &d1)
!(funded:check-within (lending) (s0) (funded:is-burned) 1 &d1)
!(funded:check-within (lending) (s0) (funded:is-burned) 2 &d1)

; Length-2 burn trace fails bound 1 (BeyondBound), passes bound 2 and 5
!(bind! &tr2 (funded:observe-within (lending) (s0) (funded:is-burned) 2 10))
!(funded:kind &tr2)
!(funded:check-within (lending) (s0) (funded:is-burned) 1 &tr2)
!(funded:check-within (lending) (s0) (funded:is-burned) 2 &tr2)
!(funded:check-within (lending) (s0) (funded:is-burned) 5 &tr2)

; Once unlock has already spent 1 coin (purse 1), even unguarded lend 3 -> 4 < 5 is MustNot!
!(bind! &post (funded:observe (lending) (post-unlock) (funded:is-burned) 20))
!(funded:kind &post)
!(funded:check (lending) (post-unlock) (funded:is-burned) &post)

; Infinite-state unlimited lender with burn=10 from purse=2 (2->5->8->11->burn in 4 steps):
; depth 3 produces Within 3; depth 4 produces Trace; budget 2 pauses as Undecided!
!(bind! &inf3 (funded:observe-within (unlimited-10) (s0) (funded:is-burned) 3 50))
!(funded:kind &inf3)
!(funded:check-within (unlimited-10) (s0) (funded:is-burned) 3 &inf3)
!(bind! &inf4 (funded:observe-within (unlimited-10) (s0) (funded:is-burned) 4 50))
!(funded:kind &inf4)
!(funded:check-within (unlimited-10) (s0) (funded:is-burned) 4 &inf4)
!(bind! &infp (funded:observe-within (unlimited-10) (s0) (funded:is-burned) 4 2))
!(funded:kind &infp)
!(funded:check-within (unlimited-10) (s0) (funded:is-burned) 4 &infp)

; Start already satisfies target -> 0-step Trace even with budget 0!
(= (already-burned) (Race (Purse 0) (Unlocked False) (Burned True) (Loans 1)))
!(bind! &tr0 (funded:observe (solo) (already-burned) (funded:is-burned) 0))
!(funded:check-within (solo) (already-burned) (funded:is-burned) 0 &tr0)
"""
    runner.check_lines("environments_and_bounds", prog, [
        "[(MustNotWithin 0)]",
        "[Within]",
        "[(MustNotWithin 1)]",
        "[(Rejected (ShortBound 1 2))]",
        "[Trace]",
        "[(Rejected (BeyondBound 2 1))]",
        "[May]",
        "[May]",
        "[Closed]",
        "[MustNot]",
        "[Within]",
        "[(MustNotWithin 3)]",
        "[Trace]",
        "[May]",
        "[Paused]",
        "[Undecided]",
        "[May]",
    ])


# ── 3. Growth, withdrawal, resume-across-edits, and budget pauses ───────────

def test_growth_withdrawal_and_resume(runner):
    # A closed region is a set, not a path. Its first element need
    # not be the intended start. Only A grows an edge to the target.
    runner.check_lines("reordered_region", """
!(import! &self funded)
(= (grow) (funded:from-rules ((Edge A go C))))
(= (goal) (fn s (== s C)))
!(funded:check (grow) A (goal) (funded:resume (grow) A (goal) (Closed B A) 5))
!(funded:check (grow) B (goal) (funded:resume (grow) B (goal) (Closed B A) 5))
""", ["[May]", "[MustNot]"])
    prog = """
!(import! &self funded)
(= (s0) (funded:race-start 2))
(= (solo) (funded:race-solo 1 5))
(= (lending) (funded:race-with-lender 1 5 3 1))
(= (small-lender) (funded:race-with-lender 1 5 2 1))

; Growth: pause on solo at budget 1, then grow to lending and resume -> must re-open s0 and find burn!
!(bind! &p-solo (funded:observe (solo) (s0) (funded:is-burned) 1))
!(funded:kind &p-solo)
!(funded:check (solo) (s0) (funded:is-burned) &p-solo)
!(bind! &res-grown (funded:resume (lending) (s0) (funded:is-burned) &p-solo 10))
!(funded:kind &res-grown)
!(funded:check (lending) (s0) (funded:is-burned) &res-grown)

; Growth: resume stale Closed solo certificate on lending -> finds burn!
!(bind! &c-solo (funded:observe (solo) (s0) (funded:is-burned) 10))
!(bind! &res-stale (funded:resume (lending) (s0) (funded:is-burned) &c-solo 10))
!(funded:kind &res-stale)
!(funded:check (lending) (s0) (funded:is-burned) &res-stale)

; Withdrawal: pause on lending at budget 1 (frontier has s1 and s5), withdraw lend, resume -> Closed!
!(bind! &p-lend (funded:observe (lending) (s0) (funded:is-burned) 1))
!(bind! &res-withdrawn (funded:resume (solo) (s0) (funded:is-burned) &p-lend 10))
!(funded:kind &res-withdrawn)
!(funded:check (solo) (s0) (funded:is-burned) &res-withdrawn)

; Withdrawal: small-lender (lend 2 -> max purse 4 < 5) Closed cert survives withdrawal to solo!
!(bind! &c-small (funded:observe (small-lender) (s0) (funded:is-burned) 20))
!(funded:check (small-lender) (s0) (funded:is-burned) &c-small)
!(funded:check (solo) (s0) (funded:is-burned) &c-small)
; Growth from small-lender to lending (lend 3) invalidates c-small!
!(funded:kind (funded:check (lending) (s0) (funded:is-burned) &c-small))

; Withdrawal: lending Within-1 cert survives withdrawal to solo!
!(bind! &w1-lend (funded:observe-within (lending) (s0) (funded:is-burned) 1 10))
!(funded:check-within (solo) (s0) (funded:is-burned) 1 &w1-lend)

; Incremental budget resume (0 -> +1 -> +1 -> +5)
!(bind! &z0 (funded:observe (lending) (s0) (funded:is-burned) 0))
!(funded:check (lending) (s0) (funded:is-burned) &z0)
!(bind! &z1 (funded:resume (lending) (s0) (funded:is-burned) &z0 1))
!(funded:check (lending) (s0) (funded:is-burned) &z1)
!(bind! &z2 (funded:resume (lending) (s0) (funded:is-burned) &z1 5))
!(funded:check (lending) (s0) (funded:is-burned) &z2)
"""
    runner.check_lines("growth_withdrawal_and_resume", prog, [
        "[Paused]",
        "[Undecided]",
        "[Trace]",
        "[May]",
        "[Trace]",
        "[May]",
        "[Closed]",
        "[MustNot]",
        "[MustNot]",
        "[MustNot]",
        "[Stale]",
        "[(MustNotWithin 1)]",
        "[Undecided]",
        "[Undecided]",
        "[May]",
    ])


# ── 4. Independent replay spy & adversarial certificate forgery suite ───────

def test_adversarial_forgeries_and_spy(runner):
    # A) Verify via funded:logged spy that BOTH observe and check actually call $step!
    spy_prog = """
!(import! &self funded)
!(bind! &log1 (new-space))
!(bind! &log2 (new-space))
(= (s0) (funded:race-start 2))
(= (solo) (funded:race-solo 1 5))
(= (lending) (funded:race-with-lender 1 5 3 1))
(= (spy1) (funded:logged (solo) (fn s (add-atom &log1 (Looked s)))))
(= (spy2) (funded:logged (lending) (fn s (add-atom &log2 (Looked s)))))

!(bind! &c (funded:observe (solo) (s0) (funded:is-burned) 10))
!(funded:check (spy1) (s0) (funded:is-burned) &c)
; Checking Closed of 2 states MUST have queried both states in &log1!
!(count (reify (match &log1 (Looked $s) $s)))

!(bind! &tr (funded:observe (lending) (s0) (funded:is-burned) 10))
!(funded:check (spy2) (s0) (funded:is-burned) &tr)
; Replaying 2-step trace MUST have queried both step origins in &log2!
!(count (reify (match &log2 (Looked $s) $s)))
"""
    runner.check_lines("independent_replay_spy", spy_prog, [
        "[MustNot]",
        "[2]",
        "[May]",
        "[2]",
    ])

    # B) Forged Trace, Closed, Within, Paused, and malformed inputs/callbacks
    forge_prog = """
!(import! &self funded)
(= (s0) (funded:race-start 2))
(= (s1) (Race (Purse 1) (Unlocked True) (Burned False) (Loans 0)))
(= (s5) (Race (Purse 5) (Unlocked False) (Burned False) (Loans 1)))
(= (sburn) (Race (Purse 0) (Unlocked False) (Burned True) (Loans 1)))
(= (solo) (funded:race-solo 1 5))
(= (lending) (funded:race-with-lender 1 5 3 1))

; Forged traces
!(funded:check (solo) (s0) (funded:is-burned) (Trace))
!(funded:check (solo) (s0) (funded:is-burned) (Trace (s1)))
!(funded:check (solo) (s0) (funded:is-burned) (Trace (s0) (Step burn (sburn))))
!(funded:check (lending) (s0) (funded:is-burned) (Trace (s0) (Step gift (s5)) (Step burn (sburn))))
!(funded:check (solo) (s0) (funded:is-burned) (Trace (s0) (Step unlock (s1))))
!(funded:check (solo) (s0) (funded:is-burned) (Trace (s0) (Bogus unlock (s1))))
!(let (Rejected $why) (funded:check (solo) (s0) (funded:is-burned) (quote (Trace (s0) (Step $a (s1))))) (funded:kind $why))

; Forged Closed regions
!(funded:check (solo) (s0) (funded:is-burned) (Closed))
!(funded:check (solo) (s0) (funded:is-burned) (Closed (s0) (s0)))
!(funded:check (solo) (s0) (funded:is-burned) (Closed (s1)))
!(funded:check (solo) (s0) (funded:is-burned) (Closed (s0) (s1) (sburn)))
!(funded:check (solo) (s0) (funded:is-burned) (Closed (s0)))

; Forged Within certificates
!(funded:check (lending) (s0) (funded:is-burned) (Within 2 (Layer (s0)) (Layer (s1))))
!(funded:check (lending) (s0) (funded:is-burned) (Within -1 (Layer (s0))))
!(funded:check (lending) (s0) (funded:is-burned) (Within 1 (Layer (s1)) (Layer (s5))))
!(funded:check (lending) (s0) (funded:is-burned) (Within 1 (Layer (s0)) (Layer (s1) (sburn))))
!(funded:check (lending) (s0) (funded:is-burned) (Within 1 (Layer (s0)) (Layer (s1))))

; Forged Paused certificates (empty frontier, wrong start, garbage)
!(funded:check (lending) (s0) (funded:is-burned) (Paused (Visited (Node (s0) (Trace (s0)))) (Frontier)))
!(funded:check (lending) (s0) (funded:is-burned) (Paused (Visited (Node (s1) (Trace (s1)))) (Frontier (Node (s1) (Trace (s1))))))
!(funded:check (lending) (s0) (funded:is-burned) NotACert)

; Malformed budgets, depths, open start, and buggy transition/target functions
!(funded:kind (funded:observe (solo) (s0) (funded:is-burned) -1))
!(funded:kind (funded:observe (solo) (s0) (funded:is-burned) 1.5))
!(funded:kind (funded:observe (solo) (s0) (funded:is-burned) nope))
!(funded:kind (funded:observe-within (solo) (s0) (funded:is-burned) -2 10))
!(funded:kind (funded:observe (solo) (quote (Race $x)) (funded:is-burned) 5))
!(funded:kind (funded:observe (fn s NotATuple) (s0) (funded:is-burned) 5))
!(funded:kind (funded:observe (solo) (s0) (fn s Maybe) 5))
!(funded:kind (funded:check (fn s NotATuple) (s0) (funded:is-burned) (Closed (s0))))
!(funded:kind (funded:check (solo) (s0) (fn s Maybe) (Closed (s0))))
"""
    runner.check_lines("adversarial_forgeries", forge_prog, [
        "[(Rejected EmptyTrace)]",
        "[(Rejected (MissesStart (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0))))]",
        "[(Rejected (NoStep (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0)) burn (Race (Purse 0) (Unlocked False) (Burned True) (Loans 1))))]",
        "[(Rejected (NoStep (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0)) gift (Race (Purse 5) (Unlocked False) (Burned False) (Loans 1))))]",
        "[(Rejected (TargetNotMet (Race (Purse 1) (Unlocked True) (Burned False) (Loans 0))))]",
        "[(Rejected (Malformed (Bogus unlock (Race (Purse 1) (Unlocked True) (Burned False) (Loans 0)))))]",
        "[UnboundReport]",
        "[(Rejected EmptyRegion)]",
        "[(Rejected (Duplicate (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0))))]",
        "[(Rejected (MissesStart (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0))))]",
        "[(Rejected (ContainsTarget (Race (Purse 0) (Unlocked False) (Burned True) (Loans 1))))]",
        "[(Stale (Escapes (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0)) unlock (Race (Purse 1) (Unlocked True) (Burned False) (Loans 0))))]",
        "[(Rejected (Malformed (LayerCount 2 3)))]",
        "[(Rejected (Malformed (Bound -1)))]",
        "[(Rejected (MissesStart (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0))))]",
        "[(Rejected (ContainsTarget (Race (Purse 0) (Unlocked False) (Burned True) (Loans 1))))]",
        "[(Stale (Escapes (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0)) lend (Race (Purse 5) (Unlocked False) (Burned False) (Loans 1))))]",
        "[(Rejected (Malformed (Paused (Visited (Node (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0)) (Trace (Race (Purse 2) (Unlocked False) (Burned False) (Loans 0))))) (Frontier))))]",
        "[(Rejected (Malformed (Paused (Visited (Node (Race (Purse 1) (Unlocked True) (Burned False) (Loans 0)) (Trace (Race (Purse 1) (Unlocked True) (Burned False) (Loans 0))))) (Frontier (Node (Race (Purse 1) (Unlocked True) (Burned False) (Loans 0)) (Trace (Race (Purse 1) (Unlocked True) (Burned False) (Loans 0))))))))]",
        "[(Rejected NoReport)]",
        "[Malformed]",
        "[Malformed]",
        "[Malformed]",
        "[Malformed]",
        "[Malformed]",
        "[Malformed]",
        "[Malformed]",
        "[Rejected]",
        "[Rejected]",
    ])


# ── 5. Independent Python differential oracle: arbitrary finite LTS ─────────

def py_bfs(edges, start, targets):
    """Return (dist_to_target_or_None, reachable_set, shortest_trace_or_None)."""
    adj = {}
    for u, a, v in edges:
        adj.setdefault(u, [])
        if (a, v) not in adj[u]:
            adj[u].append((a, v))
    if start in targets:
        return 0, {start}, []
    visited = {start}
    q = deque([(start, [])])
    while q:
        u, tr = q.popleft()
        for a, v in adj.get(u, ()):
            if v in visited:
                continue
            tr2 = tr + [(a, v)]
            if v in targets:
                return len(tr2), visited | {v}, tr2
            visited.add(v)
            q.append((v, tr2))
    return None, visited, None


def py_trace_valid(edges, start, targets, trace):
    edge_set = set(edges)
    cur = start
    for a, nxt in trace:
        if (cur, a, nxt) not in edge_set:
            return False
        cur = nxt
    return cur in targets


def test_differential_random_lts(runner, seeds):
    for seed in range(seeds):
        rng = random.Random(7700 + seed)
        n_states = rng.randint(4, 9)
        states = [f"s{i}" for i in range(n_states)]
        acts = ["a", "b", "c"]
        n_edges = rng.randint(3, 14)
        edges_base = []
        for _ in range(n_edges):
            e = (rng.choice(states), rng.choice(acts), rng.choice(states))
            if e not in edges_base:
                edges_base.append(e)
        # Grown graph adds 1..4 edges; withdrawn graph drops 1..3 edges (or an action)
        edges_grown = list(edges_base)
        for _ in range(rng.randint(1, 4)):
            e = (rng.choice(states), rng.choice(acts), rng.choice(states))
            if e not in edges_grown:
                edges_grown.append(e)
        drop_act = rng.choice(acts)
        edges_withdrawn = [e for e in edges_base if e[1] != drop_act]

        start = "s0"
        target_state = states[-1]
        targets = {target_state}
        depth = rng.randint(1, 3)

        dist_b, reach_b, tr_b = py_bfs(edges_base, start, targets)
        dist_g, _, _ = py_bfs(edges_grown, start, targets)
        dist_w, _, _ = py_bfs(edges_withdrawn, start, targets)

        def fmt_rules(es):
            return "(" + " ".join(f"(Edge {u} {a} {v})" for u, a, v in es) + ")"

        prog = f"""
!(import! &self funded)
(= (base) (funded:from-rules {fmt_rules(edges_base)}))
(= (grown) (funded:from-rules {fmt_rules(edges_grown)}))
(= (withdrawn) (funded:without-act (base) {drop_act}))
(= (goal) (fn s (== s {target_state})))

!(bind! &r-base (funded:observe (base) {start} (goal) 50))
!(funded:check (base) {start} (goal) &r-base)
!(funded:check (grown) {start} (goal) &r-base)
!(funded:check (withdrawn) {start} (goal) &r-base)

!(bind! &w-base (funded:observe-within (base) {start} (goal) {depth} 50))
!(funded:check-within (base) {start} (goal) {depth} &w-base)
!(funded:check-within (withdrawn) {start} (goal) {depth} &w-base)

!(bind! &p-base (funded:observe (base) {start} (goal) 1))
!(bind! &res-g (funded:resume (grown) {start} (goal) &p-base 50))
!(funded:check (grown) {start} (goal) &res-g)
!(bind! &res-w (funded:resume (withdrawn) {start} (goal) &p-base 50))
!(funded:check (withdrawn) {start} (goal) &res-w)
"""
        out, err, rc = runner.run_program(prog)
        require(f"lts_seed_{seed}_rc", rc == 0 and err == "", f"rc={rc} err={err!r}")
        lines = out.splitlines()
        require(f"lts_seed_{seed}_len", len(lines) == 7, f"got {lines}")
        v_base, v_grown, v_with, v_wb, v_ww, v_resg, v_resw = lines

        # 1) Base check matches Python BFS
        exp_base = "[May]" if dist_b is not None else "[MustNot]"
        require(f"lts_{seed}_base", v_base == exp_base, f"got={v_base} exp={exp_base}")

        # 2) Growth law: positive witness ALWAYS reusable; Closed stays MustNot iff no grown edge escapes reach_b
        if dist_b is not None:
            require(f"lts_{seed}_grow_pos", v_grown == "[May]", f"got={v_grown}")
        else:
            escapes = any(u in reach_b and v not in reach_b for u, _, v in edges_grown)
            if escapes:
                require(f"lts_{seed}_grow_stale", v_grown.startswith("[(Stale (Escapes "), f"got={v_grown}")
            else:
                require(f"lts_{seed}_grow_still_closed", v_grown == "[MustNot]", f"got={v_grown}")

        # 3) Withdrawal law: Closed ALWAYS survives; positive witness survives iff no step used drop_act
        if dist_b is None:
            require(f"lts_{seed}_with_closed", v_with == "[MustNot]", f"got={v_with}")
        else:
            # Relay BFS finds a shortest trace; if it used drop_act it's rejected, else May.
            if dist_w is None:
                require(f"lts_{seed}_with_refuted", v_with.startswith("[(Rejected (NoStep "), f"got={v_with}")
            else:
                require(f"lts_{seed}_with_valid_or_refuted",
                        v_with == "[May]" or v_with.startswith("[(Rejected (NoStep "),
                        f"got={v_with}")

        # 4) Depth-bounded check matches exact Python shortest distance <= depth
        exp_wb = "[May]" if (dist_b is not None and dist_b <= depth) else f"[(MustNotWithin {depth})]"
        require(f"lts_{seed}_within_base", v_wb == exp_wb, f"got={v_wb} exp={exp_wb}")
        if dist_b is None or dist_b > depth:
            require(f"lts_{seed}_within_withdrawn", v_ww == f"[(MustNotWithin {depth})]", f"got={v_ww}")

        # 5) Resume across growth & withdrawal always matches exact target reachability on the new graph
        exp_resg = "[May]" if dist_g is not None else "[MustNot]"
        exp_resw = "[May]" if dist_w is not None else "[MustNot]"
        require(f"lts_{seed}_res_grown", v_resg == exp_resg, f"got={v_resg} exp={exp_resg}")
        require(f"lts_{seed}_res_withdrawn", v_resw == exp_resw, f"got={v_resw} exp={exp_resw}")


# ── 6. Independent Python oracle: parameterized funded races ────────────────

def py_race_model(unlock_cost, burn_cost, purse, lend_amt, max_loans, guard_after_unlock):
    start = (purse, False, False, 0)
    if start[2]:
        return 0
    visited = {start}
    q = deque([(start, 0)])
    while q:
        (p, u, b, l), d = q.popleft()
        if b:
            continue
        succs = []
        if not u and p >= unlock_cost:
            succs.append((p - unlock_cost, True, False, l))
        if p >= burn_cost:
            succs.append((p - burn_cost, u, True, l))
        if l < max_loans and (not guard_after_unlock or u):
            succs.append((p + lend_amt, u, False, l + 1))
        for nxt in succs:
            if nxt in visited:
                continue
            if nxt[2]:
                return d + 1
            visited.add(nxt)
            q.append((nxt, d + 1))
    return None


def test_differential_funded_races(runner):
    configs = [
        (1, 5, 2, 0, 0, False),
        (1, 5, 2, 3, 1, False),
        (1, 5, 2, 3, 1, True),
        (1, 5, 2, 2, 1, False),
        (1, 5, 2, 2, 2, False),
        (1, 5, 2, 2, 2, True),
        (2, 5, 5, 0, 0, False),
        (1, 6, 2, 3, 1, False),
        (1, 6, 2, 3, 2, False),
        (1, 6, 2, 3, 2, True),
        (3, 5, 2, 3, 1, False),
        (3, 5, 2, 3, 1, True),
        (1, 4, 2, 3, 1, True),
        (2, 6, 3, 3, 1, False),
        (2, 6, 3, 3, 1, True),
        (1, 7, 1, 2, 3, False),
    ]
    for idx, (uc, bc, p, la, ml, guard) in enumerate(configs):
        dist = py_race_model(uc, bc, p, la, ml, guard)
        if guard:
            sys_expr = (
                f"(funded:race-guarded-lender {uc} {bc} {la} {ml} "
                f"(fn s (fn a (fn n (if (== a lend) ((funded:is-unlocked) s) True)))))"
            )
        elif ml == 0:
            sys_expr = f"(funded:race-solo {uc} {bc})"
        else:
            sys_expr = f"(funded:race-with-lender {uc} {bc} {la} {ml})"

        prog = f"""
!(import! &self funded)
(= (sys) {sys_expr})
(= (s0) (funded:race-start {p}))
!(bind! &obs (funded:observe (sys) (s0) (funded:is-burned) 100))
!(funded:check (sys) (s0) (funded:is-burned) &obs)
!(bind! &w1 (funded:observe-within (sys) (s0) (funded:is-burned) 1 100))
!(funded:check-within (sys) (s0) (funded:is-burned) 1 &w1)
!(bind! &w2 (funded:observe-within (sys) (s0) (funded:is-burned) 2 100))
!(funded:check-within (sys) (s0) (funded:is-burned) 2 &w2)
"""
        exp_all = "[May]" if dist is not None else "[MustNot]"
        exp_w1 = "[May]" if (dist is not None and dist <= 1) else "[(MustNotWithin 1)]"
        exp_w2 = "[May]" if (dist is not None and dist <= 2) else "[(MustNotWithin 2)]"
        runner.check_lines(f"race_cfg_{idx}", prog, [exp_all, exp_w1, exp_w2])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--seeds", type=int, default=25)
    opts = parser.parse_args()
    if opts.seeds < 1:
        parser.error("supply positive --seeds")
    runner = FundedRunner(opts.binary)
    test_example_funded_race(runner)
    test_environments_and_bounds(runner)
    test_growth_withdrawal_and_resume(runner)
    test_adversarial_forgeries_and_spy(runner)
    test_differential_random_lts(runner, opts.seeds)
    test_differential_funded_races(runner)
    print(f"PASS: funded observer suite ({opts.seeds} LTS seeds, 16 race configs, "
          f"forgeries, spy replay, example; {runner.count} runs)")


if __name__ == "__main__":
    main()
