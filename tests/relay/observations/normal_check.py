"""Compare the library's normal forms with those of the existing checker.

Random plans are normalized twice: by `normal` in relay_observed_types.metta and by
occ:query-nf in ordered_completion_cert.metta, which ran the certificate of
the same law list in the same order. Run plan_model.py first.
"""
import random
import re
import sys

from runner import run, EX


def rand(rng, n):
    if n <= 1:
        return rng.choice(["done", "ask", "act"])
    k = rng.randrange(1, n)
    return (rng.choice(["then", "both"]), rand(rng, k), rand(rng, n - k))


def show(t):
    return t if isinstance(t, str) else f"({t[0]} {show(t[1])} {show(t[2])})"


def term(t):
    return f"(Const {t})" if isinstance(t, str) else f"(App {t[0]} ({term(t[1])} {term(t[2])}))"


def parse(s):
    toks = re.findall(r"[()]|[^\s()]+", s)

    def go(i):
        if toks[i] != "(":
            return toks[i], i + 1
        out, i = [], i + 1
        while toks[i] != ")":
            x, i = go(i)
            out.append(x)
        return tuple(out), i + 1
    result, end = go(0)
    if end != len(toks):
        raise ValueError(s)
    return result


def plain(t):
    if t[0] == "Const":
        return t[1]
    assert t[0] == "App", t
    return (t[1], *map(plain, t[2]))


if __name__ == "__main__":
    import plan_model as pm
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
    plans = [rand(rng, rng.randrange(1, 9)) for _ in range(120)]
    src = ('!(import! &self clauses (eq))\n!(import! &self observed-types (is? normal))\n' +
           (EX / "plan_world.metta").read_text() +
           "".join(f"!(normal (plans) {show(p)})\n" for p in plans))
    ours = [parse(x[1:-1]) for x in run(src, len(plans), 200)]
    sig = "(Sig (done ask act) ((then 2) (both 2)))"
    eqs = " ".join(f"(Eq {pm.engine.term_to_metta(l)} {pm.engine.term_to_metta(r)})" for l, r in pm.LAWS)
    theirs = [parse(x) for x in pm.check("\n".join(
        f"!(occ:query-nf {sig} {pm.ORDER.to_metta()} ({eqs}) 200 {term(p)})" for p in plans)).splitlines()]
    assert len(ours) == len(theirs) == len(plans), (len(ours), len(theirs))
    changed = 0
    for p, x, y in zip(plans, ours, theirs):
        y = y[1] if isinstance(y, tuple) and y[0] == "NF" else y
        if x != plain(y):
            sys.exit(f"DIFFERENT on {show(p)}: {x} / {plain(y)}")
        changed += show(p) != show(x)
    print(f"{len(plans)} plans, {changed} of them not in normal form: both normalizers agree")
