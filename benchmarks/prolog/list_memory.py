#!/usr/bin/env python3
"""Separate startup, collection, open alternatives and retained list data.

Cold trials use an ordinary fresh process to build a list and check its
length. A separate process pauses at named points for Linux RSS samples.
The latter also verifies every value in order, outside the measurements of
the retained list. The runtime's reported byte counts and process RSS have
different scopes. In particular a copying collection can raise the peak.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import select
import statistics
import subprocess
import tempfile
import time


PROGRAM = r"""
:- use_module(library(lists)).
pick(1).
pick(2).
choices(0,[]) :- !.
choices(N,[X|Xs]) :- pick(X),M is N-1,choices(M,Xs).

mark(Tag) :-
    statistics(globalused,G),statistics(localused,L),statistics(trailused,T),
    statistics(garbage_collection,[C|_]),statistics(cputime,S),
    format('~w ~d ~d ~d ~d ~16g~n',[Tag,G,L,T,C,S]),flush_output,
    get_code(user_input,10).

make_list(range,N,L) :- numlist(1,N,L).
make_list(answers,N,L) :- findall(I,(between(1,N,I);mark(collecting),fail),L).
make_list(symbols,N,L) :- findall(ok,(between(1,N,_);mark(collecting),fail),L).
make_list(choices,N,L) :- choices(N,L).

sequence([],_,_).
sequence([X|Xs],X,Step) :- Next is X+Step,sequence(Xs,Next,Step).
symbols([]).
symbols([ok|Xs]) :- symbols(Xs).
verify(symbols,Xs) :- symbols(Xs).
verify(range,Xs) :- sequence(Xs,1,1).
verify(answers,Xs) :- sequence(Xs,1,1).
verify(choices,Xs) :- sequence(Xs,1,0).

held(Kind,N) :-
    make_list(Kind,N,L),mark(built),!,
    garbage_collect,mark(kept),length(L,M),M==N,verify(Kind,L).
staged(Kind,N) :-
    garbage_collect,mark(start),held(Kind,N),
    garbage_collect,mark(released),writeln(verified).
"""
COLD = {
    "range": "numlist(1,{n},L)",
    "answers": "findall(I,between(1,{n},I),L)",
    "symbols": "findall(ok,between(1,{n},_),L)",
    "choices": "choices({n},L)",
}
FIELDS = ("global_bytes", "local_bytes", "trail_bytes", "collections")


def command(args, engine, source, goal):
    if engine == "swipl":
        return [args.swipl, "-q", "-f", "none", "-s", source, "-g", goal, "-t", "halt(1)"]
    return [args.native, "--lang", "prolog", "--profile", "swi", "--query", goal + ".", source]


def cold(args, engine, source, kind, n, env):
    goal = COLD[kind].format(n=n) + ",!,length(L,M),writeln(M),halt"
    cmd = command(args, engine, source, goal)
    usage = source.parent / "usage"
    start = time.perf_counter()
    run = subprocess.run(["/usr/bin/time", "-f", "%U %S %M", "-o", usage, *cmd],
                         capture_output=True, timeout=args.timeout, env=env,
                         stdin=subprocess.DEVNULL, text=True)
    wall = time.perf_counter() - start
    if run.returncode or run.stdout.strip() != str(n):
        raise RuntimeError(f"{engine} {kind}({n}) cold {run.stdout[:100]} {run.stderr[:300]}")
    user, system, rss = usage.read_text().split()
    return dict(cpu_s=float(user)+float(system), wall_s=wall, peak_kib=int(rss))


def process_bytes(pid):
    fields = {}
    for line in Path(f"/proc/{pid}/status").read_text().splitlines():
        if line.startswith(("VmHWM:", "VmRSS:")):
            key, n, unit = line.split()
            if unit != "kB":
                raise ValueError(f"Unknown RSS units {unit}")
            fields["rss_kib" if key == "VmRSS:" else "peak_kib"] = int(n)
    if len(fields) != 2:
        raise RuntimeError("Missing process size")
    return fields


def staged(args, engine, source, kind, n, env):
    cmd = command(args, engine, source, f"staged({kind},{n}),halt")
    stages = ["start"]
    if kind in ("answers", "symbols"):
        stages.append("collecting")
    stages.extend(["built", "kept", "released"])
    result = {}
    with tempfile.TemporaryFile(dir=source.parent) as errors, subprocess.Popen(
            cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors,
            env=env, text=True) as proc:
        try:
            for stage in stages:
                if not select.select([proc.stdout], [], [], args.timeout)[0]:
                    raise TimeoutError(stage)
                parts = proc.stdout.readline().split()
                if len(parts) != 6 or parts[0] != stage:
                    raise ValueError(f"{stage} expected, received {parts[:6]}")
                result[stage] = dict(zip(FIELDS, map(int, parts[1:5])),
                                     cpu_s=float(parts[5]), **process_bytes(proc.pid))
                proc.stdin.write("\n")
                proc.stdin.flush()
            output, _ = proc.communicate(timeout=args.timeout)
            if proc.returncode or output.strip() != "verified":
                raise ValueError(f"ordered verification failed {output[:100]}")
        except Exception as exc:
            proc.kill()
            proc.wait()
            errors.seek(0)
            raise RuntimeError(f"{engine} {kind}({n}) {exc} {errors.read(300)!r}") from exc
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--swipl", default="swipl")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--size", type=int, action="append")
    parser.add_argument("--case", action="append", choices=COLD)
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--mode", choices=("0", "auto", "eager"), default="auto")
    args = parser.parse_args()
    sizes = args.size or [1000, 100000]
    cases = args.case or list(COLD)
    if min([args.trials, args.timeout, *sizes]) < 1:
        parser.error("sizes, trials and timeout must be positive")
    if len(set(sizes)) != len(sizes) or len(set(cases)) != len(cases):
        parser.error("pass each size and case once")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, CETTA_PREPARED_PURE_NATIVE=args.mode, LC_NUMERIC="C")
    spec = PROGRAM + json.dumps(COLD, sort_keys=True)
    report = dict(native=hashlib.sha256(args.native.read_bytes()).hexdigest(),
                  swipl=subprocess.check_output([args.swipl, "--version"], text=True).strip(),
                  program_sha256=hashlib.sha256(spec.encode()).hexdigest(), complete=False,
                  mode=args.mode, trials=args.trials, sizes=sizes, cases=cases, results=[])
    print("case n engine cold_peak_kib start_kib collecting_kib built_kib kept_kib "
          "kept_global_bytes kept_local_bytes kept_trail_bytes released_kib")
    with tempfile.TemporaryDirectory(dir=args.out.parent) as work:
        source = Path(work)/"observe.pl"
        source.write_text(PROGRAM, encoding="utf-8")
        for kind in cases:
            for n in sizes:
                samples = {"swipl": [], "cetta": []}
                for trial in range(args.trials):
                    order = ["swipl", "cetta"] if trial % 2 == 0 else ["cetta", "swipl"]
                    for engine in order:
                        peak = cold(args, engine, source, kind, n, env)
                        observations = staged(args, engine, source, kind, n, env)
                        samples[engine].append(dict(cold=peak, **observations))
                for engine, rows in samples.items():
                    def median(stage, key="rss_kib"):
                        return statistics.median(r[stage][key] for r in rows) if stage in rows[0] else "-"
                    print(kind, n, engine, median("cold", "peak_kib"), median("start"),
                          median("collecting"), median("built"), median("kept"),
                          *(median("kept", key) for key in FIELDS[:3]), median("released"), flush=True)
                report["results"].append(dict(case=kind, size=n, samples=samples))
                args.out.write_text(json.dumps(report, indent=2)+"\n")
    report["complete"] = True
    args.out.write_text(json.dumps(report, indent=2)+"\n")


if __name__ == "__main__":
    main()
