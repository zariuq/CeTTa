"""Open terms in sibling scopes and successive declarations.

A proof can use an older variable past unrelated inner binders. Variables
of the very same type are still different, and a local definition also
depends on its value. Every changed article ends at its faulty declaration.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

import inductive_blocks as b
from head_forms import equal, refl
from lean_test_support import ROOT, result
from test_neutral_and_prop_args import make_310, make_320


def claim(doc, name, args, ty, sides):
    def goal(*xs):
        l, r = sides(*xs)
        return equal(b.ONE, ty, l, r)

    def proof(*xs):
        return refl(b.ONE, ty, sides(*xs)[0])

    doc.theorem(name, b.every(*args, body=goal), b.fun(*args, body=proof))


def distinct(gap, change):
    d = b.Library().need("Eq", "Nat", "Bool")
    args = [b.NAT, *([b.BOOL] * gap), b.NAT]

    def succ(x):
        return b.call(b.const("Nat.succ"), x)

    claim(d, "start", [b.NAT, b.NAT], b.NAT, lambda x, y: (succ(x), succ(x)))
    claim(d, "middle", [b.BOOL, b.NAT, b.NAT], b.NAT, lambda z, x, y: (succ(y), succ(y)))
    claim(d, "finish", args, b.NAT, lambda *xs: (succ(xs[0]), succ(xs[-1] if change else xs[0])))
    return d


def valued(gap, change, ordinary):
    d = b.Library().need("Eq", "Nat", "Bool")
    zero, one = b.number(0), b.number(1)

    def inside(t):
        return b.let(b.NAT, t, lambda x: b.call(b.const("Nat.succ"), x))

    claim(d, "start", [b.NAT], b.NAT, lambda x: (inside(x), b.call(b.const("Nat.succ"), x)))
    claim(d, "earlier", [b.NAT], b.NAT, lambda x: (inside(zero), one))
    if ordinary:
        claim(d, "finish", [b.NAT, *([b.BOOL] * gap)], b.NAT,
              lambda x, *_: (b.call(b.const("Nat.succ"), x), one if change else inside(x)))
    else:
        claim(d, "finish", [b.NAT, *([b.BOOL] * gap)], b.NAT,
              lambda x, *_: (inside(one if change else zero), one))
    return d


def dependent(gap, change):
    d = b.Library().need("Nat", "Bool")
    family = b.arrow(b.NAT, b.TYPE)
    for name, n in [("start", 0), ("finish", gap)]:
        args = [family, b.NAT, *([b.BOOL] * n), b.NAT, lambda f, x, *_: b.call(f, x)]
        def codomain(f, x, *xs):
            return b.call(f, xs[-2] if name == "finish" and change else x)
        d.define(name, b.every(*args, body=codomain), b.fun(*args, body=lambda *xs: xs[-1]))
    return d


def eta(gap, change):
    d = b.Library().need("Eq", "Nat", "Bool")
    ty = b.arrow(b.NAT, b.NAT)

    def expanded(f):
        return b.fun(b.NAT, body=lambda x: b.call(f, x))

    claim(d, "start", [ty], ty, lambda f: (f, expanded(f)))
    claim(d, "finish", [ty, *([b.BOOL] * gap), ty], ty,
          lambda f, *xs: (f, expanded(xs[-1] if change else f)))
    return d


def unit(gap, change):
    d = b.Library().need("Eq", "Nat", "Bool")
    d.family("Only", b.TYPE, [("mk", [])])
    d.family("Many", b.TYPE, [("mk", [b.BOOL])])
    one = b.const("Only")
    many = b.const("Many")
    claim(d, "start", [one, one], one, lambda x, y: (x, y))
    claim(d, "finish", [many, *([one] * gap), many], many,
          lambda x, *xs: (x, xs[-1] if change else x))
    return d


def levels(change):
    d = b.Library()
    ty = b.sort(b.U)
    body = b.fun(ty, body=lambda x: b.call(b.fun(ty, body=lambda y: y), x))
    d.define("start", b.arrow(ty, ty), body, ["u"])
    d.define("finish", b.arrow(ty, ty), body, ["v"] if change else ["v", "u"])
    return d


def erased_level(change, label):
    """The level occurs only in a value that the outer function discards."""
    d = b.Library().need("Nat")
    u = b.param(label)
    ty = b.arrow(b.NAT, b.NAT)
    body = b.fun(b.NAT, body=lambda x: b.call(b.fun(b.sort(b.up(u)), body=lambda _: x), b.sort(u)))
    d.define("start", ty, body, [label, "other"])
    d.define("finish", ty, body, ["other"] if change else ["other", label])
    return d


def indirect(change, gap):
    """A local's value reads through a second local definition."""
    d = b.Library().need("Nat", "Bool", "Eq")
    zero, one = b.number(0), b.number(1)

    def deep(x):
        return b.let(b.NAT, x, lambda y: b.let(b.NAT, y, lambda z: b.call(b.const("Nat.succ"), z)))

    claim(d, "start", [b.NAT], b.NAT, lambda _: (deep(zero), one))
    claim(d, "finish", [b.NAT, *([b.BOOL] * gap)], b.NAT,
          lambda *_: (deep(one if change else zero), one))
    return d


def supplied(change):
    """The type supplied by one caller can contain a convertible extra name."""
    d = b.Library().need("Nat", "Bool")
    zero = b.number(0)

    def typed(a):
        return b.call(b.fun(b.NAT, body=lambda _: b.NAT), a)

    def argument(n):
        return b.call(b.const("Nat.succ"), n)

    d.define("start", b.every(b.NAT, b.NAT, body=lambda x, y: typed(y)),
             b.fun(b.NAT, b.NAT, body=lambda x, y: argument(x)))
    d.define("middle", b.arrow(b.NAT, b.NAT), b.fun(b.NAT, body=argument))
    d.define("finish", b.every(b.NAT, b.BOOL, body=lambda *_: b.BOOL if change else typed(zero)),
             b.fun(b.NAT, b.BOOL, body=lambda x, _: argument(x)))
    return d


def examples():
    for change in (False, True):
        for gap in (0, 1, 3, 32):
            for family in (distinct, dependent, eta, unit):
                yield f"{family.__name__}-{gap}", family(gap, change), change
            for ordinary in (False, True):
                yield f"ordinary-{ordinary}-{gap}", valued(gap, change, ordinary), change
            yield f"indirect-{gap}", indirect(change, gap), change
        yield "supplied", supplied(change), change
        yield "level scope", levels(change), change
        for param in ("u", "uncommon"):
            yield f"level erased {param}", erased_level(change, param), change


def article(doc, edition):
    if edition.startswith("4.38."):
        header = json.loads(doc.lines[0])
        header["meta"]["lean"] = {"version": edition, "githash": "0" * 40}
        header["meta"]["exporter"]["version"] = "3.2.0"
        doc.lines[0] = json.dumps(header)
        return make_320(doc)
    return make_310(doc, edition)


def verify(program, path, workers, data, error):
    p = subprocess.run([program, "--profile", "open", "--explain", "-j", str(workers), path],
                       stdin=subprocess.DEVNULL, capture_output=True, text=True)
    if p.returncode != int(error):
        raise ValueError(f"{program.name} exit {p.returncode}: {p.stdout[:350]} {p.stderr[:220]}")
    report = json.loads(p.stdout)
    if report["verdict"] != ("rejected" if error else "accepted") or report["line"] != len(data.splitlines()):
        raise ValueError(f"{program.name} incomplete or at the wrong line: {report}")


def verify_generated(binary, program, path, data, error):
    """The generated result must cover every preceding declaration."""
    rows = data.splitlines()
    declarations = sum(bool(set(json.loads(row)) & {"inductive", "def", "thm"}) for row in rows)
    p = subprocess.run([binary, "--no-results", "--lang", "petta", "tools/check_lean_export.metta",
                        "--reader", "json", "--compact-input", "--policy", "open", program, path],
                       cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True)
    answer = result(p.returncode, p.stdout, p.stderr)
    if (p.stderr or answer.status != ("refused" if error else "accepted")
            or answer.declarations != declarations - int(error)
            or (error and answer.line != len(rows)) or answer.aside or not answer.asked):
        raise ValueError(f"incomplete comparison {answer}: {p.stderr[:220]!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="*", type=Path, help="cetta-lean executables")
    parser.add_argument("--generated", nargs=2, type=Path, metavar=("CETTA", "PROGRAM"))
    parser.add_argument("--workers", nargs="+", default=[1], type=int)
    parser.add_argument("--edition", default="4.37.0")
    parser.add_argument("--reference", type=Path, help="matching leanchecker")
    args = parser.parse_args()
    if not (args.program or args.generated):
        parser.error("supply a native or generated program")
    if any(n < 1 for n in args.workers):
        parser.error("the number of workers must be positive")
    counts = Counter()
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "open.ndjson"
        for label, doc, error in examples():
            data = article(doc, args.edition)
            try:
                path.write_bytes(data)
                for program in args.program:
                    for jobs in args.workers:
                        verify(program.resolve(), path, jobs, data, error)
                if args.generated:
                    binary, program = args.generated
                    verify_generated(binary.resolve(), program.resolve(), path, data, error)
                if args.reference:
                    r = subprocess.run([args.reference.resolve(), "--from-export", path],
                                       capture_output=True, text=True, stdin=subprocess.DEVNULL)
                    if (r.returncode != int(error) or
                            (error and "finish" not in r.stdout + r.stderr)):
                        raise ValueError(f"leanchecker exit {r.returncode} {r.stdout[:450]} {r.stderr[:220]}")
            except (ValueError, KeyError) as e:
                raise ValueError(f"{label} changed={error}: {e}") from e
            counts["negative" if error else "positive"] += 1
        if counts != {"negative": 32, "positive": 32}:
            raise ValueError(f"incomplete matrix {counts}")
    if args.program:
        print(args.edition, dict(counts), "on", len(args.program), "programs with workers", args.workers)
    if args.generated:
        print(args.edition, dict(counts), "on the generated program")


if __name__ == "__main__":
    main()
