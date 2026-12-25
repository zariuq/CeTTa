#!/usr/bin/env python3
"""Measure a checked whole program and a stream of checked sample programs.

Charge construction, the stream's compatibility test and all consultations
up to a specified cut. Complete runs deliver alternating readings, record
both their submitted and interpreted values, and check the returned packet.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


def experiment(depth, stream, finish):
    term = "(again " * depth + "(sample zero)" + ")" * depth
    startup = "(study:open-stream &p &t)" if stream else "(consult:start &p (cons-atom &t ()) sample)"
    source = f"""!(import! &self consult)
!(import! &self study)
!(import! &self study (again sample))
!(bind! &p (study:plan))
!(bind! &t (quote {term}))
!(bind! &j {startup})
!(bind! &page (consult:pull &j Unbounded))
"""
    expected = ["()"]*7
    path = " ".join(["(Field 0)"] * depth)
    ticket = f"(Consult {depth} ({path}) study::sample zero)"
    if not finish:
        source += "!(consult:describe &page)\n!(work:cancel &j)"
        expected += [f"(Asked {ticket} Initial)", "cancelled"]
    else:
        source += "!(bind! &yes (quote (Has (Refl zero) (Id Nat zero zero))))\n"
        expected += ["()"]
        events = []
        # Every internal node is an 'again'. The pre-order offsets in
        # its right copy start after the entire first subtree.
        offsets = [0]
        for i in range(depth):
            offsets = [1+x for x in offsets] + [2**(i+1)+x for x in offsets]
        for number, ordinal in enumerate(offsets):
            ticket = f"(Consult {ordinal} ({path}) study::sample zero)"
            bit = "(succ zero)" if number % 2 else "zero"
            reply = f"(study::reported zero {bit})"
            events.append(f"(Observed {ticket} north {reply} (study::Reading zero) {reply})")
            source += f"""!(consult:describe &page)
!(bind! &a (consult:offer &page north (quote {reply}) &yes))
!(consult:submit &j &page (consult:letter &a))
!(bind! &sel (consult:pull &j Unbounded))
!(consult:describe &sel)
!(consult:decide &j &sel Continue)
!(bind! &page (consult:pull &j Unbounded))
"""
            expected += [f"(Asked {ticket} Initial)", "()", "1", "()", f"(Selected {ticket})", "1", "()"]
        source += "!(let $events &page $events)"
        expected += [f"(Page ({events[-1]} (Finished (Pair zero {reply}) ({' '.join(events)}))) complete)"]
    return source, "".join(f"[{x}]\n" for x in expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--starts", type=int, nargs="+", default=[1, 6, 8, 10])
    parser.add_argument("--full", type=int, nargs="+", default=[1, 2, 3])
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1 or min(*args.starts, *args.full) < 0:
        parser.error("use positive repetitions and nonnegative depths")
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("observer samples preparation instructions peak_KiB")
    for finish, depths in [(False, args.starts), (True, args.full)]:
        for depth in depths:
            runs = [experiment(depth, stream, finish) for stream in (False, True)]
            if runs[0][1] != runs[1][1]:
                raise AssertionError("different expected histories")
            groups = [[], []]
            for i in range(args.repeat):
                for which in ((0, 1) if i % 2 == 0 else (1, 0)):
                    groups[which].append(measure(binary, *runs[which]))
            for label, group in zip(("whole", "stream"), groups, strict=True):
                print("full" if finish else "first", 2**depth, label,
                      *map(median, zip(*group)), flush=True)


if __name__ == "__main__":
    main()
