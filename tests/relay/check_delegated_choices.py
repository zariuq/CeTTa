"""Verify examples/relay/delegated_choices.metta via independent finite enumeration & probes."""
import argparse
from itertools import product
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/delegated_choices.metta"
WORLDS = [("Steel", "Clear"), ("Steel", "Crack"), ("Ceramic", "Clear"), ("Ceramic", "Crack")]
ACTIONS = {0: ("Inspect", "Bypass"), 1: ("Pass", "Grind", "Lap"), 2: ("Ship", "Hold")}
DISALLOWED = frozenset({"add-atom", "remove-atom", "add-reduct", "add-atoms", "change-state!", "new-state"})
BUILTINS = frozenset({"if", "case", "==", "+", "-", ">", "and", "or", "map-atom", "filter-atom",
                      "foldl-atom", "unique-atom", "car-atom", "cdr-atom", "cons-atom"})

def py_step(ctx, stage, state, act):
    t, f, st = state
    if stage == 0:
        return (-1, state, f) if act == "Inspect" else (0, state, "Unseen")
    if stage == 1:
        r = 0 if act == "Pass" else (-1 if act == "Grind" else -2)
        ns = ("Good" if f == "Clear" else "Flawed") if act == "Pass" else ("Overcut" if f == "Clear" else (
             ("Broken" if ctx == "Changed" and t == "Ceramic" else "Good") if act == "Grind" else ("Good" if t == "Ceramic" else "Flawed")))
        return (r, (t, f, ns), "Intact" if ns in ("Good", "Flawed") else "Ruined")
    return ((10 if st == "Good" else (-10 if st == "Broken" else -6)) if act == "Ship" else 0, state, "Done")

def py_eval_action(ctx, stage, belief, act):
    steps = [py_step(ctx, stage, s, act) for s in belief]
    imm = sum(r for r, _, _ in steps)
    return imm if stage == 2 else imm + sum(
        max(py_eval_action(ctx, stage + 1, [ns for _, ns, o in steps if o == obs], a)
            for a in ACTIONS[stage + 1]) for obs in dict.fromkeys(o for _, _, o in steps))

def py_best_action(ctx, stage, belief):
    scored = [(py_eval_action(ctx, stage, belief, a), a) for a in ACTIONS[stage]]
    winners = [a for v, a in scored if v == max(x[0] for x in scored)]
    check(len(winners) == 1, f"non-unique action in {ctx} stage {stage}: {scored}")
    return winners[0]

def py_run_episode(ctx, world, mode, plan=None, worlds=WORLDS):
    st, obs, acts, rew, delibs = (world[0], world[1], "Raw"), world[0], [], 0, 0
    bel = [(w[0], w[1], "Raw") for w in worlds if w[0] == obs]
    saved = None
    for stage in range(3):
        if mode == "Replan":
            act, delibs = py_best_action(ctx, stage, bel), delibs + 1
        elif mode == "Mem1":
            act = plan[(stage, obs, saved)]
            saved = obs if stage == 0 else None
        else:
            act = plan[stage] if mode == "Fixed" else plan[(stage, obs)]
        r, st, obs = py_step(ctx, stage, st, act); acts.append(act); rew += r
        if mode == "Replan" and stage < 2:
            bel = [ns for _, ns, o in (py_step(ctx, stage, s, act) for s in bel) if o == obs]
    return (world, tuple(acts), st[2], rew, delibs)

def py_enumerate_context(ctx, worlds=WORLDS, check_memoryless=True):
    f_all = [(sum(e[3] for e in eps), seq, eps) for seq in product(ACTIONS[0], ACTIONS[1], ACTIONS[2])
             for eps in [[py_run_episode(ctx, w, "Fixed", seq, worlds) for w in worlds]]]
    f_best = [(seq, eps) for s, seq, eps in f_all if s == max(x[0] for x in f_all)]
    check(len(f_best) == 1, f"non-unique fixed optimum in {ctx}: {f_best}")
    cheap = {(0, "Steel"): "Inspect", (0, "Ceramic"): "Inspect", (1, "Clear"): "Pass", (1, "Crack"): "Grind",
             (1, "Unseen"): "Pass", (2, "Intact"): "Ship", (2, "Ruined"): "Hold"}
    del_eps = [py_run_episode(ctx, w, "Delegated", cheap, worlds) for w in worlds]
    if check_memoryless:
        obs0, obs1, obs2 = ("Steel", "Ceramic"), ("Clear", "Crack", "Unseen"), ("Intact", "Ruined")
        best_dv = max(sum(py_run_episode(ctx, w, "Delegated", {
            **dict(zip(((0, o) for o in obs0), a0s)), **dict(zip(((1, o) for o in obs1), a1s)),
            **dict(zip(((2, o) for o in obs2), a2s))}, worlds)[3] for w in worlds)
            for a0s in product(ACTIONS[0], repeat=2) for a1s in product(ACTIONS[1], repeat=3)
            for a2s in product(ACTIONS[2], repeat=2))
        check(sum(e[3] for e in del_eps) == best_dv, f"delegated not memoryless-optimal in {ctx}")
    remembered = {(0, tool, None): "Inspect" for tool in ("Steel", "Ceramic")}
    remembered.update({(1, flaw, tool): "Pass" if flaw == "Clear" else
                       ("Lap" if ctx == "Changed" and tool == "Ceramic" else "Grind")
                       for tool, flaw in WORLDS})
    remembered.update({(2, "Intact", None): "Ship", (2, "Ruined", None): "Hold"})
    return {"Fixed": f_best[0], "Delegated": (None, del_eps),
            "Remember": (None, [py_run_episode(ctx, w, "Mem1", remembered, worlds) for w in worlds]),
            "Replan": (None, [py_run_episode(ctx, w, "Replan", worlds=worlds) for w in worlds])}

def walk_syms(expr):
    if isinstance(expr, (S, int)):
        yield expr.text if isinstance(expr, S) else str(expr)
    elif isinstance(expr, tuple):
        for p in expr:
            yield from walk_syms(p)

def verify_surface():
    hdr_s, sum_s = EXAMPLE.read_text().split("; --- SUMMARY ---", 1)
    hdr, summ = parse_sexprs(hdr_s, source="header"), parse_sexprs(sum_s, source="summary")
    check(not (DISALLOWED & (set(walk_syms(tuple(hdr))) | set(walk_syms(tuple(summ))))), "disallowed symbol")
    eq_list, binds, i = [], {}, 0
    while i < len(hdr):
        t = hdr[i]
        if isinstance(t, tuple) and len(t) == 3 and t[0] == S("="):
            eq_list.append(t); i += 1
        elif t == S("!") and i + 1 < len(hdr) and isinstance(hdr[i + 1], tuple) and hdr[i + 1][0] == S("bind!"):
            binds[hdr[i + 1][1].text] = hdr[i + 1][2]; i += 2
        else:
            raise AssertionError(f"unexpected top-level form in header: {t!r}")
    check(set(binds) == {"&worlds", "&cheap-intention"} and not ({"Steady", "Changed", "&worlds", "step", "best-act"} & set(walk_syms(binds["&cheap-intention"]))), "bad bindings")
    eqs = {t[1][0].text: (t[1], t[2]) for t in eq_list}
    check(len(eq_list) == len(eqs) and not (BUILTINS & set(eqs)), "duplicate '=' or shadowed builtin")
    check(all(isinstance(p, S) and p.text.startswith("$") for p in eqs["eval-context"][0][1:]), "non-var eval-context params")
    check(not ({"&worlds", "34", "33", "24", "8", "12"} & set().union(*(set(walk_syms(b)) for _, b in eqs.values()))), "pasted literal in header")
    for fn, req in [("eval-context", {"best-fixed", "eval-policy", "&cheap-intention"}), ("eval-policy", {"run-ep", "ep-del"}),
                    ("run-ep", {"run-loop"}), ("run-loop", {"decide", "step"}), ("decide", {"belief-init", "best-act"}),
                    ("best-act", {"actions", "eval-act"}), ("eval-act", {"step", "unique-atom", "best-act"}), ("best-fixed", {"actions", "run-ep"})]:
        check(req <= set(walk_syms(eqs[fn][1])), f"{fn} missing {req}")
    exp_sum = (S("!"), (S("DelegatedChoices"), (S("Horizon"), 3), (S("Steady"), (S("eval-context"), S("Steady"), S("&worlds"))),
               (S("Changed"), (S("eval-context"), S("Changed"), S("&worlds")), (S("Forgets"), S("tool-at-step-0")))))
    check(tuple(summ) == exp_sum, f"unexpected summary AST: {summ!r}")

def check_context(node, ctx, exp):
    check(node[0] == S("Context") and node[1] == S(ctx) and len(node) == 5 and len(node[4]) == 4, f"bad Context: {node!r}")
    del_tot, rep_tot = sum(e[3] for e in exp["Delegated"][1]), sum(e[3] for e in exp["Replan"][1])
    missed = tuple((S(e[0][0]), S(e[0][1])) for e in exp["Delegated"][1] if e[2] != "Good")
    check(node[2] == (S("Regret"), rep_tot - del_tot) and node[3] == (S("DelegatedMissed"), missed), f"{ctx} mismatch")
    for pnode, (name, up, note) in zip(node[4], [
        ("Fixed", 1, (S("Plan"), tuple(S(a) for a in exp["Fixed"][0]))),
        ("Delegated", 1, (S("Memory"), S("current-obs"))),
        ("Remember", 1, (S("Memory"), S("material"))),
        ("Replan", 0, (S("Memory"), S("full-belief"))),
    ], strict=True):
        eps = exp[name][1]
        exp_eps = tuple((S("Ep"), (S(w[0]), S(w[1])), tuple(S(a) for a in a_), S(st), r, d) for w, a_, st, r, d in eps)
        exp_p = (S("Policy"), S(name), note, (S("Total"), sum(e[3] for e in eps)),
                 (S("Good"), sum(1 for e in eps if e[2] == "Good")), (S("Delibs"), up, sum(e[4] for e in eps)), (S("Episodes"), exp_eps))
        check(pnode == exp_p, f"{ctx}/{name} mismatch:\n  got={pnode!r}\n  exp={exp_p!r}")

def verify_example_and_probes(binary):
    exp_s, exp_c = py_enumerate_context("Steady"), py_enumerate_context("Changed")
    check(sum(e[3] for e in exp_s["Delegated"][1]) == sum(e[3] for e in exp_s["Replan"][1]) == 34, "Steady tie")
    check(sum(e[3] for e in exp_c["Replan"][1]) == 33 and sum(e[3] for e in exp_c["Delegated"][1]) == 24, "Changed gap")
    for results in (exp_s, exp_c):
        check([e[:4] for e in results["Remember"][1]] == [e[:4] for e in results["Replan"][1]],
              "one-bit policy did not recover every full-information choice")
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 1 and len(rows[0]) == 4 and rows[0][0] == S("DelegatedChoices") and rows[0][1] == (S("Horizon"), 3), f"bad: {rows!r}")
    check(len(rows[0][2]) == 2 and rows[0][2][0] == S("Steady") and len(rows[0][3]) == 3
          and rows[0][3][0] == S("Changed") and rows[0][3][2] == (S("Forgets"), S("tool-at-step-0")), f"bad sections: {rows[0]!r}")
    check_context(rows[0][2][1], "Steady", exp_s); check_context(rows[0][3][1], "Changed", exp_c)
    probe = EXAMPLE.read_text().split("; --- SUMMARY ---", 1)[0] + """
!(let* (($w1 (quote ((Ceramic Crack)))) ($w2 (quote ((Steel Crack) (Ceramic Crack))))
        ($w3 (quote ((Steel Clear) (Ceramic Clear) (Ceramic Crack)))) ($bc (quote ((State Ceramic Clear Raw) (State Ceramic Crack Raw))))
        ($b2 (quote ((State Steel Clear Good) (State Steel Crack Flawed) (State Steel Crack Flawed)))))
   (Probe (eval-context Changed $w1) (eval-context Steady $w2) (eval-context Changed $w3)
          (best-act Changed 0 $bc) (best-act Changed 1 $bc) (best-act Steady 1 $bc) (best-act Changed 2 $b2)
          (let (Dec $a $_c $d) (decide Changed 1 Crack (Delegated (fn s (fn o Lap))) &worlds) ($a $d))))"""
    prows = [parse_row(r) for r in run(binary, probe)]
    check(len(prows) == 1 and prows[0][0] == S("Probe"), f"bad probe: {prows!r}")
    for node, ctx, ws in [(prows[0][1], "Changed", [("Ceramic", "Crack")]), (prows[0][2], "Steady", [("Steel", "Crack"), ("Ceramic", "Crack")]),
                          (prows[0][3], "Changed", [("Steel", "Clear"), ("Ceramic", "Clear"), ("Ceramic", "Crack")])]:
        check_context(node, ctx, py_enumerate_context(ctx, ws, check_memoryless=False))
    check(prows[0][4:] == ((S("Choice"), S("Inspect"), 16), (S("Choice"), S("Lap"), 6),
                           (S("Choice"), S("Grind"), 8), (S("Choice"), S("Hold"), 0), (S("Lap"), 0)), f"probe: {prows[0][4:]!r}")

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=ROOT / "cetta")
    ap.add_argument("--bench", action="store_true"); ap.add_argument("--runs", type=int, default=3)
    args = ap.parse_args(); check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    verify_surface(); verify_example_and_probes(binary)
    print("PASS: delegated_choices (exact finite enumeration: 12 fixed, 432 memoryless, 1-bit sufficiency, belief replan + probes)")
    if args.bench:
        ex_lines = run(binary, EXAMPLE); txt = EXAMPLE.read_text()
        ins, rss, dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], args.runs, ex_lines)
        print(f"BENCH delegated_choices.metta: {len(txt.splitlines())} lines ({len(txt.encode())} B) | {ins/1e6:.2f}M ins | proc_RSS {rss/1024:.1f} MiB | proc_sec {dt:.3f}s")

if __name__ == "__main__":
    main()
