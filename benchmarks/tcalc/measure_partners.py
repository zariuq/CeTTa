#!/usr/bin/env python3
"""Measure the same full runs on one or more binaries. Check every state.

Report the interpreter work and the bytes it prints separately from the
work of the host. A canonical run has quadratic output in the job count.
Keep --group small for comparisons with an exhaustive search.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from process_metrics import digest, measure


def state(rows):
    return "(state" + "".join(" " + row for row in sorted(rows)) + ")"


def workload(kind, n):
    joint = kind in ("maximal", "every")
    discipline = kind if joint else "one"
    # Equal-sized keys make the structural order explicit. Removing the
    # last ping leaves more of the earlier keys. A done or a restored
    # ping sorts before every pong and takes priority as soon as possible.
    keys = [f"k{i:0{len(str(n))}}" for i in range(n)]
    rows = {f"({head} {key})" for head in ("ping", "wait") for key in keys}
    before = state(rows)
    rules = ["(transform serve (take (wait $x)) (take (ping $x)) (make (pong $x)))"]
    if kind == "chain":
        rules.append("(transform ack (take (pong $x)) (make (done $x)))")
    if kind == "cycle":
        rules.append("(transform rearm (take (pong $x)) (make (wait $x)) (make (ping $x)))")
    if joint:
        states = [before, state(f"(pong {key})" for key in keys)]
        cost = (1 << n) + 1 if kind == "maximal" else 2
    else:
        states = [before]
        for key in reversed(keys):
            rows.remove(f"(ping {key})")
            rows.remove(f"(wait {key})")
            rows.add(f"(pong {key})")
            states.append(state(rows))
            if kind == "cycle":
                break
            if kind == "chain":
                rows.remove(f"(pong {key})")
                rows.add(f"(done {key})")
                states.append(state(rows))
        cost = len(states) + int(kind == "cycle")
    source = [f"(step {discipline})", "(space multiset)", "(observe run)",
              f"(budget {cost})", *rules]
    source.extend(f"({head} {key})" for head in ("ping", "wait") for key in keys)
    states.append(f"(explored (states {len(states)}) (work {cost}) (finished true) "
                  f"(cycle {str(kind == 'cycle').lower()}))")
    return "\n".join(source) + "\n", states, cost


def run(args, work):
    executables = [(p.resolve(), digest(p)) for p in args.binaries]
    for kind in ("independent", "chain", "cycle", "every", "maximal"):
        n = args.group if kind == "maximal" else args.size
        text, expected, cost = workload(kind, n)
        src = work / (kind + ".tcalc")
        src.write_text(text)
        checksum = None
        for trial in range(1, args.repeat + 1):
            order = 1 if trial % 2 else -1
            for workers in args.workers[::order]:
                for binary, identity in executables[::order]:
                    out, metrics = measure([binary, "--lang", "tcalc", "-j", str(workers), src], work, args)
                    if out[1:] != expected:
                        i = next((i for i, (a, b) in enumerate(zip(out[1:], expected)) if a != b),
                                 min(len(out) - 1, len(expected)))
                        raise AssertionError((kind, n, identity, i, out[1+i:2+i], expected[i:i+1]))
                    data = ("\n".join(out) + "\n").encode()
                    observed = sha256(data).hexdigest()
                    if checksum and checksum != observed:
                        raise AssertionError((kind, "different interpretations", identity))
                    checksum = observed
                    print(json.dumps({"case": kind, "size": n, "workers": workers, "trial": trial,
                                      "binary": identity, "input": digest(src), "output": observed,
                                      "states": len(expected) - 1, "work": cost, "bytes": len(data),
                                      **metrics}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--size", type=int, default=200)
    parser.add_argument("--group", type=int, default=12)
    parser.add_argument("--workers", type=int, nargs="+", default=[1])
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--timeout", type=float)
    parser.add_argument("--perf", action="store_true")
    args = parser.parse_args()
    if min(args.size, args.group, args.repeat, *args.workers) < 1 or args.group > 62:
        parser.error("all counts must be positive and the maximal run budget must fit in a signed word")
    with TemporaryDirectory() as work:
        run(args, Path(work))
