"""Matched end-to-end workloads for finite observation.

Use a separate stats-enabled build for allocator and lookup counts. Each
sample starts a fresh process. Only equal answers earn a comparison.
"""
import argparse
import hashlib
import json
from pathlib import Path
import random
import re
import resource
import statistics
import subprocess
import tempfile
import time
from runner import BIN, EX

PRE = """!(import! &self clauses (eq))
!(import-as! &self observed-types obs)
!(import! &self observed-types (is?))
!(import-as! &self finite-memory mem)
""" + (EX / "plan_world.metta").read_text() + """
; A trusted direct baseline on these well-formed closed terms. Unlike
; is?, it pays no cost to validate an arbitrary declared program.
(= (fast done) (see done))
(= (fast ask) (see ask))
(= (fast act) (see act))
(= (fast (then $a $b)) (see (then (fast $a) (fast $b))))
(= (fast (both $a $b)) (see (both (fast $a) (fast $b))))
"""
Q = "!(bind! &q (mem:question v1 (plans) (quote (Consented Asks))))\n"
DISCOVER = Q + "!(bind! &image (mem:propose &q))\n"
CHECK = """!(mem:replay &q &image)
!(bind! &table (let (Image $asked $ns $s $map $t $pairs) &image $t))
"""
COUNTERS = {"persistent-arena-alloc-bytes", "eval-arena-alloc-bytes",
            "scratch-arena-alloc-bytes", "query-episode-survivor-arena-alloc-bytes",
            "bindings-lookup", "query-equations", "term-universe-lookup",
            "term-universe-insert", "hashcons-insert", "bindings-clone"}


def cpu():
    u = resource.getrusage(resource.RUSAGE_CHILDREN)
    return u.ru_utime + u.ru_stime


def once(binary, path, text, stats=False):
    path.write_text(text)
    command = [binary, "--quiet", "--lang", "relay"]
    if stats:
        command.append("--emit-runtime-stats")
    t, c = time.perf_counter(), cpu()
    child = subprocess.run([*command, path], cwd=path.parent, capture_output=True,
                           timeout=180, text=True, check=True)
    wall, seconds = time.perf_counter() - t, cpu() - c
    counters = {}
    for line in child.stderr.splitlines():
        count = re.fullmatch(r"runtime-counter (\S+) (\d+)", line)
        if count and stats:
            if count[1] in COUNTERS:
                counters[count[1]] = int(count[2])
        else:
            raise ValueError(f"diagnostic: {line[:200]}")
    if stats and not counters.get("persistent-arena-alloc-bytes"):
        raise ValueError("use ENABLE_RUNTIME_STATS=1 for the counter build")
    out = child.stdout.splitlines()
    return out, dict(wall_s=wall, cpu_s=seconds, input_B=len(text.encode()),
                     output_B=len(child.stdout.encode()), **counters)


def workload(depth, distinct):
    """External oracle; a comb of exactly depth+1 leaves, no recursive sharing."""
    result = []
    for seed in range(distinct):
        rng = random.Random(4200 + seed)
        t, bad, ask = "done", False, False
        for j in range(depth):
            op = rng.choice(["then", "both"])
            event = rng.choice(["ask", "done", "act"]) if j < depth-1 else ("ask" if seed % 2 else "act")
            bad = event == "act" or (bad and (op == "both" or event != "ask"))
            ask = event == "ask" or ask
            t = f"({op} {event} {t})"
        result.append((t, not bad, ask))
    return result


def program(mode, depth, count, distinct, change):
    # The source contains shared terms once. All arms ask exactly the
    # same sequence of predicates, including after each question edit.
    plans = workload(depth, distinct)
    finite = mode in ("table", "retained")
    code = [PRE, DISCOVER + CHECK if finite else ""]
    want = ["[(Verified 4 224)]"] if finite else []
    for j, (term, _, _) in enumerate(plans):
        code.append(f"!(bind! &v{j} (quote {term}))")
        if mode == "memo":
            code.append(f"!(bind! &d{j} (fast &v{j}))")
        if mode == "retained":
            code.append(f"!(bind! &k{j} (mem:at &table &v{j}))")
    lookups = 0
    for i in range(count):
        j = i % distinct
        p = "Asks" if change and (i // change) % 2 else "Consented"
        if mode == "direct":
            expr = f"({p} (fast &v{j}))"
        elif mode == "memo":
            expr = f"({p} &d{j})"
        elif mode == "retained":
            expr = f"(let (Answer $b) (mem:read &table {p} &k{j}) $b)"
        elif mode == "table":
            expr = f"(let (Answer $b) (mem:read &table {p} (mem:at &table &v{j})) $b)"
        elif mode == "checked":
            expr = f"(is? (plans) &v{j} {p})"
        else:
            raise ValueError(mode)
        code.append("!" + expr)
        want.append(f"[{plans[j][1 if p == 'Consented' else 2]}]")
        lookups += 1
    nodes = (2 * depth + 1) * (distinct if mode in ("retained","memo") else count)
    return "\n".join(code) + "\n", want, dict(queries=lookups, data_node_visits=nodes,
                question_edits=(count-1)//change if change else 0, states_stored=distinct if mode in ("retained","memo") else 0)


def phases(path):
    data, _ = once(BIN, path, PRE + DISCOVER + "!(let $z &image $z)")
    if len(data) != 1 or not data[0].startswith("[(Image "):
        raise ValueError(data[:1])
    packet = data[0][1:-1]
    sealed = Q + f"!(bind! &image (quote {packet}))\n"
    yield "startup", PRE + "!(+ 0 0)", ["[0]"]
    yield "closure", PRE + "!(let (Rows $rs) (obs:rows (plans) Base) (size-atom $rs))", ["[4]"]
    yield "minimize", PRE + DISCOVER + "!(let (Image $q $ns $s $p $t $pairs) &image (size-atom $pairs))", ["[6]"]
    yield "packet-load", PRE + sealed + "!(+ 0 0)", ["[0]"]
    yield "receive", PRE + sealed + CHECK, ["[(Verified 4 224)]"]
    yield "setup", PRE + DISCOVER + CHECK, ["[(Verified 4 224)]"]

    # Each timing includes process startup. Loading a frozen input is
    # a separate control, not a time subtracted from all samples.
    old, = once(BIN, path, PRE + """!(bind! &safe (mem:question v0 (plans) (Consented)))
!(let $z (mem:propose &safe) $z)""")[0]
    prior = sealed + "!(bind! &past (mem:question v0 (plans) (Consented)))\n"
    prior += f"!(bind! &old (quote {old[1:-1]}))\n"
    for state, result in [(1, "Recover 1"), (2, "NeedSource act (both act ask) (By Here Asks)")]:
        source = PRE + prior + f"!(mem:revise &past &old &q &image {state} Forgotten)"
        yield f"revision-{state}", source, [f"[({result})]"]
    from check_handoff import PRE as ASK, HERE
    article = (HERE / "handoff.sexp").read_text().strip()
    received = ASK + f"!(bind! &e (quote {article}))\n"
    yield "proof-load", received + "!(+ 0 0)", ["[0]"]
    yield "proof-replay", received + "!(observe:replay &goal &e 5000000)", ["[(Checked Superposition)]"]
    start = ASK + "!(bind! &p (reading:start &goal 1 0))\n"
    yield "search-pause", start + "!(let (Pending $q (Search $t)) &p paused)", ["[paused]"]
    seal = start + "!(bind! &s (reading:resume-with &goal &p gc:lightest 24 0))\n"
    yield "resume-search", seal + "!(let (Pending $q (Seal $ls)) &s sealed)", ["[sealed]"]
    yield "resume-and-seal", seal + "!(let (Evidence $q $proof) (reading:resume &goal &s 0 30000000) produced)", ["[produced]"]


def jobs(path, sweep):
    if sweep:
        # Keep depth and sharing fixed; vary only repetition count.
        for n in (64, 128, 256, 512, 768, 1536):
            case = 96, n, 1, 1
            for mode in ("direct", "memo", "retained"):
                yield (mode, *case), *program(mode, *case)
        return
    for phase, s, w in phases(path):
        yield (phase, 0, 0, 0, 0), s, w, {}
    cases = [
        # depth, queries, different source references, change question every k
        (1, 1, 1, 0), (8, 8, 2, 1), (12, 16, 16, 4), (32, 32, 1, 1),
        (64, 128, 1, 0), (64, 128, 1, 1), (64, 128, 128, 1),
        (96, 768, 1, 1), (96, 768, 8, 16),
    ]
    for case in cases:
        for mode in ("direct", "memo", "retained", "table", "checked"):
            if mode in ("table", "checked") and case[0]*case[1] > 1024:
                continue
            yield (mode, *case), *program(mode, *case)
            if not case[-1] and mode == "retained":
                src, want, costs = program(mode, *case)
                yield ("safety", *case), src.replace("(Consented Asks)", "(Consented)"), [
                    "[(Verified 3 224)]", *want[1:]], costs


def digest(binary):
    return hashlib.sha256(binary.read_bytes()).hexdigest()


def checked(binary, path, src, want, stats=False):
    got, metrics = once(binary, path, src, stats)
    if got != want:
        raise ValueError((len(got), len(want), got[:5], want[:5]))
    return metrics


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stats", type=Path, help="instrumented executable; counters only")
    cli.add_argument("--repeats", type=int, default=3)
    cli.add_argument("--sweep", action="store_true", help="fixed depth 96, vary repetition only")
    args = cli.parse_args()
    if args.repeats < 1:
        cli.error("need at least one sample")
    print(json.dumps({"binary": digest(BIN), "repeats": args.repeats,
                      "stats": digest(args.stats) if args.stats else None}), flush=True)
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "measure.metta"
        batch = list(jobs(path, args.sweep))
        series = {key: [] for key, *_ in batch}
        for rep in range(args.repeats):
            random.Random(31 + rep).shuffle(batch)
            for key, src, want, info in batch:
                m = checked(BIN, path, src, want)
                series[key].append(m)
                print(json.dumps(dict(sample=rep, workload=key, **m)), flush=True)
        for key, src, want, info in batch:
            costs = {k: statistics.median(x[k] for x in series[key]) for k in ("wall_s", "cpu_s")}
            extra = {}
            if args.stats:
                metrics = checked(args.stats.resolve(), path, src, want, True)
                extra = {k: metrics[k] for k in sorted(COUNTERS)}
            print(json.dumps(dict(median=key, **costs, **info, **extra)), flush=True)
        print(json.dumps(dict(children_peak_rss=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)))


if __name__ == "__main__":
    main()
