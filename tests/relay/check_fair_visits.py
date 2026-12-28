"""Verify examples/relay/fair_visits.metta via an independent Python scheduler, stress controls & width scaling."""
import argparse
from collections import Counter
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/fair_visits.metta"
DISALLOWED = frozenset({"add-atom", "remove-atom", "add-reduct", "add-atoms", "change-state!", "new-state"})
BUILTINS = frozenset({
    "if", "case", "==", "+", "-", "*", ">", "<", "and", "or", "not", "let", "let*", "fn", "quote",
    "get-metatype", "get-type", "map-atom", "filter-atom", "foldl-atom", "car-atom", "cdr-atom",
    "cons-atom", "search", "take", "amb", "work:input", "work:cancel",
})


# --- Independent Python discrete-event reference model of retained searches & round-robin/greedy scheduling ---

class RefSearch:
    """Reference retained-search behavior matching Relay's bounded take, input, fault, and cancel."""
    def __init__(self, kind, **kw):
        self.kind = kind
        self.kw = kw
        self.pos = 0
        self.status = kw.get("init_status", "live")  # live | waiting | complete | cancelled | faulted
        self.subscribed = False
        self.woken_val = None

    def take(self, cap):
        if self.status == "cancelled":
            return "cancelled"
        if self.status == "complete":
            return ("Page", (), "complete")
        if self.kind == "spin":
            return ("Page", (), "paused")
        if self.kind == "empty":
            self.status = "complete"
            return ("Page", (), "complete")
        if self.kind == "stream":
            vals = tuple(range(self.pos, self.pos + cap))
            self.pos += cap
            return ("Page", vals, "more")
        if self.kind == "finite":
            xs = self.kw["vals"]
            chunk = tuple(xs[self.pos:self.pos + cap])
            self.pos += len(chunk)
            if self.pos >= len(xs):
                self.status = "complete"
                return ("Page", chunk, "complete")
            return ("Page", chunk, "more")
        if self.kind == "blocked":
            prefix = self.kw.get("prefix", ())
            rem = prefix[self.pos:]
            if self.woken_val is None:
                take_p = rem[:cap]
                self.pos += len(take_p)
                if self.pos < len(prefix):
                    return ("Page", take_p, "more")
                if len(take_p) < cap:
                    self.status = "waiting"
                    self.subscribed = True
                    return ("Page", take_p, "waiting")
                return ("Page", take_p, "more")
            self.status = "complete"
            return ("Page", (self.woken_val + self.kw["k"],), "complete")
        if self.kind == "prefix_spin":
            prefix = self.kw["prefix"]
            take_p = prefix[self.pos:self.pos + cap]
            self.pos += len(take_p)
            return ("Page", take_p, "paused")
        if self.kind == "fault":
            prefix = self.kw.get("prefix", ())
            take_p = prefix[self.pos:self.pos + cap]
            self.pos += len(take_p)
            self.status = "faulted"
            return ("Page", take_p, ("fault", self.kw["err"]))
        raise AssertionError(f"unknown kind: {self.kind}")

    def wake(self, val):
        if self.kw.get("no_wake"):
            return "no-input"
        if self.status == "cancelled":
            return "cancelled"
        if self.kind == "blocked" and self.subscribed and self.status == "waiting":
            self.woken_val = val
            self.subscribed = False
            self.status = "live"
            return 1
        return 0

    def cancel(self):
        self.status = "cancelled"
        self.subscribed = False
        return "cancelled"


def py_run_sched(mode, cap, limit, events, jobs):
    active = list(jobs)
    waiting, retired, log, emits = [], [], [], []
    stop = "BudgetReached"
    for step in range(limit + 1):
        if step == limit:
            stop = ("AllDone" if not waiting else "IdleWaiting") if not active else "BudgetReached"
            break
        for at, kind, *args in events:
            if at != step:
                continue
            if kind == "Cancel":
                jid = args[0]
                hit = [j for j in active if j[0] == jid] or [j for j in waiting if j[0] == jid]
                if not hit:
                    why = "already-retired" if any(r[0] == jid for r in retired) else "absent"
                    log.append(("EvtCancel", step, jid, why))
                else:
                    job = hit[0]
                    res = job[1].cancel()
                    active = [j for j in active if j[0] != jid]
                    waiting = [j for j in waiting if j[0] != jid]
                    retired.append((jid, res, job[1]))
                    log.append(("EvtCancel", step, jid, res))
            elif kind == "Wake":
                jid, val = args
                hit_w = [j for j in waiting if j[0] == jid]
                if hit_w:
                    job = hit_w[0]
                    res = job[1].wake(val)
                    if type(res) is int:
                        if res > 0:
                            active.append(job)
                            waiting = [j for j in waiting if j[0] != jid]
                    elif res != "no-input":
                        waiting = [j for j in waiting if j[0] != jid]
                        retired.append((jid, res, job[1]))
                    log.append(("EvtWake", step, jid, val, res))
                else:
                    hit_a = [j for j in active if j[0] == jid]
                    hit_r = [r for r in retired if r[0] == jid]
                    if hit_a:
                        res = hit_a[0][1].wake(val)
                    elif hit_r:
                        res = "already-retired"
                    else:
                        res = "absent"
                    log.append(("EvtWake", step, jid, val, res))
        if not active:
            stop = "AllDone" if not waiting else "IdleWaiting"
            break
        job = active.pop(0)
        jid, src = job
        page = src.take(cap)
        if isinstance(page, tuple) and page[0] == "Page":
            _, vals, st = page
            for v in vals:
                emits.append((jid, v))
            log.append(("Turn", step, jid, st, vals))
            if st in ("more", "paused"):
                if mode == "Fair":
                    active.append(job)
                else:
                    active.insert(0, job)
            elif st == "waiting":
                waiting.append(job)
            else:
                retired.append((jid, st, src))
        else:
            retired.append((jid, page, src))
            log.append(("Turn", step, jid, page, ()))
    return {
        "mode": mode, "stop": stop,
        "active": [j[0] for j in active],
        "waiting": [j[0] for j in waiting],
        "retired": [(r[0], r[1]) for r in retired],
        "emits": emits, "log": log,
    }


def ast_id(jid):
    return (S("W"), jid[1]) if isinstance(jid, tuple) else S(jid)


def to_ast(v):
    if isinstance(v, str):
        return S(v)
    if isinstance(v, tuple):
        return tuple(to_ast(x) for x in v)
    return v


def ref_to_ast(r):
    log_ast = []
    for entry in r["log"]:
        tag = entry[0]
        if tag == "Turn":
            _, step, jid, st, vals = entry
            log_ast.append((S("Turn"), step, ast_id(jid), to_ast(st), tuple(to_ast(v) for v in vals)))
        elif tag == "EvtCancel":
            _, step, jid, res = entry
            log_ast.append((S("EvtCancel"), step, ast_id(jid), to_ast(res)))
        else:
            _, step, jid, val, res = entry
            log_ast.append((S("EvtWake"), step, ast_id(jid), val, to_ast(res)))
    return (
        S("Run"), S(r["mode"]), (S("Stop"), S(r["stop"])),
        (S("Active"), tuple(ast_id(j) for j in r["active"])),
        (S("Waiting"), tuple(ast_id(j) for j in r["waiting"])),
        (S("Retired"), tuple((S("Done"), ast_id(j), to_ast(st)) for j, st in r["retired"])),
        (S("Emits"), tuple((S("Emit"), ast_id(j), v) for j, v in r["emits"])),
        (S("Log"), tuple(log_ast)),
    )


def main_jobs_ref():
    return [
        ("loop", RefSearch("spin")), ("empty", RefSearch("empty")), ("stream", RefSearch("stream")),
        ("quick", RefSearch("finite", vals=(7, 2))), ("blocked", RefSearch("blocked", k=1)),
    ]


def main_events_ref():
    return [(5, "Cancel", "loop"), (7, "Wake", "blocked", 1), (10, "Wake", "blocked", 99)]


def width_jobs_ref(k):
    jobs = [("loop", RefSearch("spin")), ("stream", RefSearch("stream")), ("blocked", RefSearch("blocked", k=1))]
    for i in range(k):
        jobs.append((("W", i), RefSearch("finite", vals=(100 + i, 2))))
    return jobs


# --- Surface hygiene & verification ---

def walk_syms(expr):
    if isinstance(expr, S):
        yield expr.text
    elif isinstance(expr, int):
        yield str(expr)
    elif isinstance(expr, tuple):
        for p in expr:
            yield from walk_syms(p)


def verify_surface():
    text = EXAMPLE.read_text()
    check("; --- SUMMARY ---" in text, "missing summary marker")
    hdr_s, sum_s = text.split("; --- SUMMARY ---", 1)
    hdr, summ = parse_sexprs(hdr_s, source="header"), parse_sexprs(sum_s, source="summary")
    check(not (DISALLOWED & (set(walk_syms(tuple(hdr))) | set(walk_syms(tuple(summ))))), "disallowed mutation symbol")
    eq_list = []
    imp = parse_sexprs("!(import! &self rotation)")
    check(hdr[:2] == imp, "expected the shared visits library")
    for t in hdr[2:]:
        check(isinstance(t, tuple) and len(t) == 3 and t[0] == S("="), f"unexpected header form: {t!r}")
        eq_list.append(t)
    eqs = {t[1][0].text: (t[1], t[2]) for t in eq_list}
    check(len(eq_list) == len(eqs) and not (BUILTINS & set(eqs)), "duplicate '=' or shadowed builtin")
    for fn, req in [
        ("mk-blocked", {"search", "work:input"}),
        ("mk-main-jobs", {"search", "spin", "amb", "from", "mk-blocked"}),
        ("run-width", {"rotation:run", "mk-workers", "mk-blocked"}),
    ]:
        check(fn in eqs and req <= set(walk_syms(eqs[fn][1])), f"helper {fn} missing {req}")
    exp_sum = (S("!"), (
        S("FairVisits"),
        (S("FairMain"), (S("rotation:run"), S("Fair"), 1, 40, 12, (S("main-events"),), (S("mk-main-jobs"),))),
        (S("GreedyMain"), (S("rotation:run"), S("Greedy"), 1, 40, 12, (S("main-events"),), (S("mk-main-jobs"),))),
        (S("Width4"), (S("run-width"), 1, 1, 40)),
    ))
    check(tuple(summ) == exp_sum, f"unexpected summary AST: {summ!r}")


def verify_example(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 1 and len(rows[0]) == 4 and rows[0][0] == S("FairVisits"), f"bad output: {rows!r}")
    fair_exp = py_run_sched("Fair", 1, 12, main_events_ref(), main_jobs_ref())
    greedy_exp = py_run_sched("Greedy", 1, 12, main_events_ref(), main_jobs_ref())
    w4_exp = py_run_sched("Fair", 1, 12, [(4, "Wake", "blocked", 1)], width_jobs_ref(1))

    # A pure dispatch quantum can visit the same jobs. Fuel and
    # dispatch counts need not agree in general.
    sliced = EXAMPLE.read_text().split("; --- SUMMARY ---", 1)[0] + """
!(rotation:run Fair 1 (Dispatches 40) 12 (main-events) (mk-main-jobs))
"""
    job, = run(binary, sliced)
    check(parse_row(job) == ref_to_ast(fair_exp), job)
    dup2_sources = [jid for jid, v in fair_exp["emits"] if v == 2]
    check(dup2_sources == ["quick", "stream", "blocked"], f"expected 3 distinct sources for 2: {dup2_sources}")
    check([jid for jid, _ in greedy_exp["emits"]] == ["stream"] * 6, f"greedy should starve quick/blocked: {greedy_exp['emits']}")
    check(fair_exp["log"][0] == ("Turn", 0, "loop", "paused", ()), "turn 0 must be silent paused")
    check(fair_exp["log"][1] == ("Turn", 1, "empty", "complete", ()), "turn 1 must be empty complete")
    check(fair_exp["log"][4] == ("Turn", 4, "blocked", "waiting", ()), "turn 4 must be parked waiting")

    check(rows[0][1] == (S("FairMain"), ref_to_ast(fair_exp)), f"FairMain mismatch:\n{rows[0][1]!r}")
    check(rows[0][2] == (S("GreedyMain"), ref_to_ast(greedy_exp)), f"GreedyMain mismatch:\n{rows[0][2]!r}")
    check(rows[0][3] == (S("Width4"), ref_to_ast(w4_exp)), f"Width4 mismatch:\n{rows[0][3]!r}")


def verify_stress_controls_and_widths(binary):
    """Stress controls: fault retirement, small fuel, non-empty waiting/paused, cancel/late-input, exact-limit, widths."""
    hdr = EXAMPLE.read_text().split("; --- SUMMARY ---", 1)[0]
    probe = hdr + """
!(let* (
    ; Control A: cancel b1 before late input; b2 wakes late & completes; stream uninterrupted!
    ($jobsA (cons-atom (mk-blocked b1 10) (cons-atom (mk-blocked b2 1) (cons-atom (Job stream (search (from 0)) None) ()))))
    ($runA  (rotation:run Fair 1 40 8 (quote ((Evt 3 (Cancel b1)) (Evt 4 (Wake b1 5)) (Evt 5 (Wake b2 1)))) $jobsA))

    ; Control B: out-of-order wakes (b2@3, b1@4) + cap=2 draining quick & stream -> AllDone + cap=2 stream check.
    ($jobsB (cons-atom (mk-blocked b1 1) (cons-atom (mk-blocked b2 1) (cons-atom (Job quick (search (amb 7 2)) None) ()))))
    ($runB  (rotation:run Fair 2 40 7 (quote ((Evt 3 (Wake b2 1)) (Evt 4 (Wake b1 1)))) $jobsB))
    ($runB2 (rotation:run Fair 2 40 3 () (cons-atom (Job stream (search (from 0)) None) ())))

    ; Control C: empty + blocked with no wake -> IdleWaiting (exact-limit boundary check too!).
    ($runC1 (rotation:run Fair 1 40 1 () (cons-atom (Job empty (search (amb)) None) ())))
    ($runC2 (rotation:run Fair 1 40 1 () (cons-atom (mk-blocked b1 1) ())))

    ; Control D: loop never cancelled + cancel duplicate-2 source (quick) leaving stream & blocked intact!
    ($runDF (rotation:run Fair   1 40 8 () (mk-main-jobs)))
    ($runDG (rotation:run Greedy 1 40 8 () (mk-main-jobs)))
    ($runDQ (rotation:run Fair   1 40 10 (quote ((Evt 2 (Cancel quick)) (Evt 5 (Wake blocked 1)))) (mk-main-jobs)))

    ; Control E: faulted search (with prefix answer 5) retires cleanly under BOTH Fair and Greedy; pre-cancelled retires cleanly.
    ($mk-fault (fn ignored (Job bad (search (amb 5 (take (search 1) 1 10))) None)))
    ($runEF (rotation:run Fair   2 40 5 () (cons-atom ($mk-fault ()) (cons-atom (Job quick (search (amb 7 2)) None) ()))))
    ($runEG (rotation:run Greedy 2 40 5 () (cons-atom ($mk-fault ()) (cons-atom (Job quick (search (amb 7 2)) None) ()))))
    ($hpre (search (amb 1 2))) ($_cp (work:cancel $hpre))
    ($runEP (rotation:run Fair 1 40 3 () (cons-atom (Job pre $hpre None) ())))

    ; Control F: non-empty waiting & paused pages (cap=2) + Wake returning no-input (None waker) + tiny fuel=2 pausing productive stream!
    ($h-pw (search (amb 5 (+ $z 1))))
    ($j-pw (Job pwait $h-pw (Some (fn v (work:input $h-pw $z v)))))
    ($j-pp (Job ppause (search (amb 9 (spin))) None))
    ($j-nw (Job nowake (search (+ $u 1)) None))
    ($runF1 (rotation:run Fair 2 40 5 (quote ((Evt 2 (Wake pwait 10)) (Evt 3 (Wake nowake 1))))
              (cons-atom $j-pw (cons-atom $j-pp (cons-atom $j-nw ())))))
    ($runF2 (rotation:run Fair 1 2 6 () (cons-atom (Job stream (search (from 0)) None) ())))

    ; Control G: width scaling W=8 (k=5) and W=16 (k=13).
    ($runW8  (run-width 5  1 40))
    ($runW16 (run-width 13 1 40)))
   (Stress $runA $runB $runB2 $runC1 $runC2 $runDF $runDG $runDQ $runEF $runEG $runEP $runF1 $runF2 $runW8 $runW16))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    check(len(rows) == 1 and rows[0][0] == S("Stress") and len(rows[0]) == 16, f"bad Stress output: {rows!r}")

    expA = py_run_sched("Fair", 1, 8, [(3, "Cancel", "b1"), (4, "Wake", "b1", 5), (5, "Wake", "b2", 1)],
                        [("b1", RefSearch("blocked", k=10)), ("b2", RefSearch("blocked", k=1)), ("stream", RefSearch("stream"))])
    check(rows[0][1] == ref_to_ast(expA), f"Control A mismatch:\n{rows[0][1]!r}")

    expB = py_run_sched("Fair", 2, 7, [(3, "Wake", "b2", 1), (4, "Wake", "b1", 1)],
                        [("b1", RefSearch("blocked", k=1)), ("b2", RefSearch("blocked", k=1)), ("quick", RefSearch("finite", vals=(7, 2)))])
    expB2 = py_run_sched("Fair", 2, 3, [], [("stream", RefSearch("stream"))])
    check(rows[0][2] == ref_to_ast(expB) and expB["stop"] == "AllDone", "Control B mismatch")
    check(rows[0][3] == ref_to_ast(expB2) and expB2["emits"] == [("stream", i) for i in range(6)], "Control B2 cap=2 stream mismatch")

    expC1 = py_run_sched("Fair", 1, 1, [], [("empty", RefSearch("empty"))])
    expC2 = py_run_sched("Fair", 1, 1, [], [("b1", RefSearch("blocked", k=1))])
    check(rows[0][4] == ref_to_ast(expC1) and expC1["stop"] == "AllDone", f"Control C1 exact-limit AllDone failed: {rows[0][4]!r}")
    check(rows[0][5] == ref_to_ast(expC2) and expC2["stop"] == "IdleWaiting", f"Control C2 exact-limit IdleWaiting failed: {rows[0][5]!r}")

    expDF = py_run_sched("Fair", 1, 8, [], main_jobs_ref())
    expDG = py_run_sched("Greedy", 1, 8, [], main_jobs_ref())
    expDQ = py_run_sched("Fair", 1, 10, [(2, "Cancel", "quick"), (5, "Wake", "blocked", 1)], main_jobs_ref())
    check(rows[0][6] == ref_to_ast(expDF) and rows[0][7] == ref_to_ast(expDG), "Control D no-cancel mismatch")
    check(expDG["emits"] == [] and len(expDF["emits"]) == 4, "Control D starvation check")
    check(rows[0][8] == ref_to_ast(expDQ) and [j for j, v in expDQ["emits"] if v == 2] == ["blocked", "stream"],
          f"Control DQ (cancel quick, keep blocked & stream dup-2) mismatch: {rows[0][8]!r}")

    err_ast = ("Error", ("search", 1), "ReadOnlyCollection")
    expEF = py_run_sched("Fair", 2, 5, [], [("bad", RefSearch("fault", prefix=(5,), err=err_ast)),
                                            ("quick", RefSearch("finite", vals=(7, 2)))])
    expEG = py_run_sched("Greedy", 2, 5, [], [("bad", RefSearch("fault", prefix=(5,), err=err_ast)),
                                              ("quick", RefSearch("finite", vals=(7, 2)))])
    expEP = py_run_sched("Fair", 1, 3, [], [("pre", RefSearch("finite", vals=(1, 2), init_status="cancelled"))])
    check(rows[0][9] == ref_to_ast(expEF) and expEF["stop"] == "AllDone", f"Control EF fault Fair mismatch: {rows[0][9]!r}")
    check(rows[0][10] == ref_to_ast(expEG) and expEG["stop"] == "AllDone", f"Control EG fault Greedy mismatch: {rows[0][10]!r}")
    check(rows[0][11] == ref_to_ast(expEP) and expEP["stop"] == "AllDone", f"Control EP pre-cancelled mismatch: {rows[0][11]!r}")

    expF1 = py_run_sched("Fair", 2, 5, [(2, "Wake", "pwait", 10), (3, "Wake", "nowake", 1)], [
        ("pwait", RefSearch("blocked", prefix=(5,), k=1)),
        ("ppause", RefSearch("prefix_spin", prefix=(9,))),
        ("nowake", RefSearch("blocked", k=1, no_wake=True)),
    ])
    check(rows[0][12] == ref_to_ast(expF1), f"Control F1 (non-empty wait/pause + no-input) mismatch:\n{rows[0][12]!r}")
    check(expF1["emits"] == [("pwait", 5), ("ppause", 9), ("pwait", 11)] and expF1["waiting"] == ["nowake"], "Control F1 semantics")

    # Control F2: tiny fuel=2 forces productive stream to pause silently before emitting 0, then continue without loss.
    f2_log = dict((s[0].text, s[1]) for s in rows[0][13][2:])
    f2_turns = f2_log["Log"]
    check(any(t[3] == S("paused") and t[4] == () for t in f2_turns), f"fuel=2 must trigger silent pause: {f2_turns!r}")
    f2_vals = [e[2] for e in f2_log["Emits"]]
    check(len(f2_vals) >= 1 and f2_vals == list(range(len(f2_vals))), f"fuel=2 must preserve contiguous stream values: {f2_vals!r}")

    for idx, k in ((14, 5), (15, 13)):
        w = 3 + k
        expW = py_run_sched("Fair", 1, 3 * w, [(w, "Wake", "blocked", 1)], width_jobs_ref(k))
        check(rows[0][idx] == ref_to_ast(expW), f"Width {w} mismatch")
        done_ids = {j for j, st in expW["retired"] if st == "complete"}
        check(done_ids == {"blocked"} | {("W", i) for i in range(k)}, f"Width {w}: all workers + blocked must complete")
        check(Counter(v for _, v in expW["emits"])[2] == k + 2, f"Width {w}: expected {k + 2} distinct copies of 2")


def run_bench(binary, runs):
    ex_lines = run(binary, EXAMPLE)
    ins, rss, dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    txt = EXAMPLE.read_text()
    print(f"\n=== FAIR-VISITS COSTS (median of {runs} runs) ===")
    print(f"  fair_visits.metta: {len(txt.splitlines())} lines ({len(txt.encode())} B) | "
          f"{ins/1e6:.2f}M ins | proc_RSS {rss/1024:.1f} MiB | proc_sec {dt:.3f}s")
    hdr = EXAMPLE.read_text().split("; --- SUMMARY ---", 1)[0]
    for k in (1, 5, 13, 29):
        w = 3 + k
        code = hdr + f"\n!(run-width {k} 1 40)\n"
        out = run(binary, code)
        wi, wr, wt = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", code], runs, out)
        print(f"  width W={w:2d} (3*{w}={3*w:2d} turns): {wi/1e6:7.2f}M ins | proc_RSS {wr/1024:5.1f} MiB | proc_sec {wt:.3f}s")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=ROOT / "cetta")
    ap.add_argument("--bench", action="store_true")
    ap.add_argument("--runs", type=int, default=3)
    args = ap.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    verify_surface()
    verify_example(binary)
    verify_stress_controls_and_widths(binary)
    print("PASS: fair_visits (Fair vs Greedy, paused/waiting/complete/fault, cancel/late-input, tiny-fuel, widths W=4,8,16)")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
