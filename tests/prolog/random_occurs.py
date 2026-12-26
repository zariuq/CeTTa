#!/usr/bin/env python3
"""Random clauses about values stored for good and the occurs check, on SWI-Prolog and on builds of the runtime.

    python3 random_occurs.py BIN... [--seed N=1] [--tests N=60] [--seconds N=50] [--jobs N=1] [--audit] [--keep]

All terms of a clause are made first. What follows makes no new variables of its own, so the newest ones are often
those of a value that was stored for good.
"""
import argparse, os, random, re, subprocess, sys, tempfile, time
from contextlib import nullcontext
ap = argparse.ArgumentParser(); ap.add_argument("bins", nargs="+"); ap.add_argument("--seed", type=int, default=1); ap.add_argument("--tests", type=int, default=60)
ap.add_argument("--seconds", type=float, default=50); ap.add_argument("--audit", action="store_true"); ap.add_argument("--keep", action="store_true")

HEAD = """:- initialization(main).
w(X) :- write(X).
c(X, Y) :- ( unify_with_occurs_check(X, Y) -> write(y) ; write(n) ).
in(T, V) :- arg(1, T, F), compound(F), functor(F, _, N), arg(N, F, V).
s(T) :- \\+ \\+ ( term_variables(T, Vs), num(Vs, 0), shape(T, 9) ).
num([], _).
num([v(N)|Vs], N) :- N1 is N + 1, num(Vs, N1).
shape(_, 0) :- !, write('.').
shape(v(N), _) :- !, write(N).
shape(T, D) :- compound(T), !, T =.. [F|As], write(F), write('('), D1 is D - 1, shapes(As, D1), write(')').
shape(T, _) :- write(T).
shapes([], _).
shapes([A|As], D) :- shape(A, D), write(','), shapes(As, D).
"""

def program(seed, tests):
    r = random.Random(seed)
    out = [HEAD]
    for k in range(tests):
        ts = ["T1", "T2", "T3"][:r.randint(1, 3)]; xs = ["X", "Y", "Z", "U", "W"][:r.randint(2, 5)]
        def small(d=2):
            c = r.random()
            if d == 0 or c < .3: return r.choice(ts + xs)
            if c < .4: return r.choice(["a", "0"])
            if c < .7: return f"f({small(d - 1)})"
            if c < .9: return f"g({small(d - 1)},{small(d - 1)})"
            return f"[{small(d - 1)},{small(d - 1)}|{small(0)}]"
        def stored():
            c = r.random()
            if c < .45: return r.choice(["f(_)", "g(_,_)", "[_|_]", "f(f(_))", "g(f(_),_)", "g(_,f(_))"])
            if c < .6: return r.choice(["a", "1", "f(a)"])
            return small(2)
        first = [f"{t} = t({r.choice(['0', '_', 'f(_)', 'a'])})" for t in ts] + [f"K = k({','.join(xs)})"]
        r.shuffle(first)
        body = list(first); fresh = 0
        def step(depth):
            nonlocal fresh
            c = r.random()
            if c < .25: return f"nb_setarg(1, {r.choice(ts)}, {stored()})"
            if c < .5: return f"c({r.choice(xs)}, {r.choice(['h(' + r.choice(ts) + ')', small(), small()])})"
            if c < .8:
                fresh += 1; v = f"V{fresh}"
                return f"( in({r.choice(ts)}, {v}) -> c({v}, {r.choice(['h(' + r.choice(ts) + ')', small()])}) ; w(-) )"
            if c < .85: return f"\\+ \\+ c({r.choice(xs)}, {small()})"
            if c < .9: return f"s({r.choice(ts)})"
            if depth: return f"( {', '.join(step(depth - 1) for _ in range(r.randint(1, 4)))}, fail ; true )"
            return "w(.)"
        for _ in range(r.randint(3, 14)): body.append(step(2))
        body += [f"s({t})" for t in ts] + ["s(K)"]
        out.append(f"t({k}) :- {', '.join(body)}.")
    out.append(f"main :- ( between(0, {tests - 1}, K), nl, write(K), write(': '), catch((t(K) -> true ; write(no)), E, (write('! '), s(E))), fail ; true ), nl, halt.\n")
    return "\n".join(out)

def lines(text):
    d = {}
    for line in text.splitlines():
        head, colon, rest = line.partition(": ")
        if colon and head.isdigit(): d[int(head)] = re.sub(r"_G?\d+", "_", rest)
    return d

if __name__ == "__main__":
    from case_workers import add_jobs, ordered_cases
    add_jobs(ap)
    a = ap.parse_args()
    def seeds():
        end = time.monotonic() + a.seconds
        seed = a.seed
        while time.monotonic() < end:
            yield seed
            seed += 1

    def one(seed):
        path = os.path.join(work, f"o{seed}.pl")
        with open(path, "w") as f: f.write(program(seed, a.tests))
        swi = lines(subprocess.run(["timeout", "-k", "2", "20", "swipl", "--stack-limit=200m", "-q", path], stdin=subprocess.DEVNULL, capture_output=True, text=True, errors="replace").stdout)
        env = {**os.environ, **({"CETTA_BINDINGS_DERIVED_AUDIT": "1"} if a.audit else {})}; answers = []
        for b in a.bins:
            d = subprocess.run(["timeout", "-k", "2", "20", os.path.abspath(b), "--lang", "prolog", "--profile", "swi", path], stdin=subprocess.DEVNULL, capture_output=True, text=True, errors="replace", env=env)
            answers.append((d.returncode, lines(d.stdout), d.stderr))
        if not a.keep: os.remove(path)
        return seed, swi, answers
    total = {b: [0, 0, 0] for b in a.bins}; shown = {b: 0 for b in a.bins}
    directory = (nullcontext(tempfile.mkdtemp(prefix="prolog-occurs-")) if a.keep else
                 tempfile.TemporaryDirectory(prefix="prolog-occurs-"))
    with directory as work:
        for seed, swi, answers in ordered_cases(one, seeds(), a.jobs):
            for b, (code, ours, err) in zip(a.bins, answers):
                t = total[b]
                if code:
                    t[2] += 1
                    if shown[b] < 8: shown[b] += 1; print(f"{b}: seed {seed}: exit {code} after test {max(ours, default=-1)}: {err.strip()[-200:]}", flush=True)
                for n, line in swi.items():
                    if n not in ours: continue
                    if ours[n] == line: t[0] += 1; continue
                    t[1] += 1
                    if shown[b] < 8: shown[b] += 1; print(f"{b}: seed {seed} test {n}: SWI {line[:110]} | ours {ours[n][:110]}", flush=True)
    for b, t in total.items(): print(f"{b}: {t[0]} agree, {t[1]} differ, {t[2]} files ended early")
