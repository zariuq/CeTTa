"""Measure the unmodified PeTTa reader on whole library forms.

Separate clock readings bracket text decoding, code conversion, removal
of comments, form splitting and term parsing. Compare all parsed rows in
order after the last clock reading. The process peak includes that check.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile

from petta_proofs import corpus, source_hashes


STAGES = ("start", "text", "chars", "strip", "forms", "parsed")
# Keep the intermediate lists local to the reader. Capturing them in the
# reporting loop would artificially extend their lifetime.
QUERY = """
strip_silent_flags(['--silent'],_),
assertz((reader_clock(Tag) :-
    statistics(cputime,C),get_time(T),
    statistics(garbage_collection,[G,_,MS|_]),
    statistics(inferences,I),statistics(stack,S),
    format('~w ~16g ~16g ~d ~d ~d ~d~n',[Tag,C,T,G,MS,I,S]),flush_output)),
assertz((read_library(Parsed) :-
    reader_clock(start),
    read_file_to_string('input.metta',S,[]),reader_clock(text),
    string_codes(S,Chars),reader_clock(chars),
    strip(Chars,0,Codes),reader_clock(strip),
    phrase(top_forms(Forms,1),Codes),reader_clock(forms),
    maplist(parse_form,Forms,Parsed),reader_clock(parsed))),
read_library(Parsed),length(Parsed,N),writeln(N),
forall(member(Row,Parsed),
       (numbervars(Row,0,_),
        write_term(Row,[numbervars(true),quoted(true),ignore_ops(true)]),nl)),
writeln(done),halt
""".strip()


def prefixes(data, sizes):
    """The converted library has one parenthesized expression per line."""
    if sizes == [0]:
        yield data
        return
    ends = []
    end = 0
    for line in data.splitlines(keepends=True):
        end += len(line)
        s = line.strip()
        if not s or s.startswith(b";"):
            continue
        if not (s.startswith(b"(") and s.endswith(b")") and s.count(b"(") == s.count(b")")):
            raise ValueError(f"expected a complete library form ending at byte {end}")
        ends.append(end)
    if not ends:
        raise ValueError("no forms")
    for end in sorted({next((i for i in ends if i >= k*1024), len(data)) if k else len(data)
                       for k in sizes}):
        yield data[:end]


def observation(stream):
    readings = []
    for expected in STAGES:
        line = stream.readline()
        parts = line.split()
        if len(parts) != 7 or parts[0].decode("ascii") != expected:
            raise ValueError(f"missing clock for {expected}, got {line[:160]!r}")
        readings.append((*map(float, parts[1:3]), *map(int, parts[3:])))
    count = int(stream.readline())
    if count <= 0:
        raise ValueError("empty result")
    digest = hashlib.sha256()
    for _ in range(count):
        line = stream.readline()
        if not line.startswith(b"parsed(") or not line.endswith(b")\n"):
            raise ValueError(f"invalid row {line[:160]!r}")
        digest.update(line)
    if stream.read() != b"done\n":
        raise ValueError("missing final marker or extra rows")
    by_stage = {}
    for stage, before, after in zip(STAGES[1:], readings, readings[1:]):
        cpu, wall, cycles, gc_ms, inferences = [a-b for b, a in zip(before[:5], after[:5])]
        if min(cpu, wall, cycles, gc_ms, inferences) < 0:
            raise ValueError(f"non-monotone measurement at {stage}")
        by_stage[stage] = dict(cpu_s=cpu, wall_s=wall, collections=cycles,
                               gc_ms=gc_ms, inferences=inferences, stack_bytes=after[5])
    return dict(rows=count, sha256=digest.hexdigest()), dict(
        startup_cpu_s=readings[0][0], stages=by_stage,
        reader_cpu_s=readings[-1][0]-readings[0][0], reader_wall_s=readings[-1][1]-readings[0][1])


def sample(engine, args, work):
    main = args.petta_dir / "src/main.pl"
    if engine == "swipl":
        cmd = ["swipl", "-q", "-f", "none", "-l", main, "-g", QUERY]
    else:
        cmd = [args.native, "--lang", "prolog", "--profile", "swi", "--query", QUERY + ".", main]
    usage = work / "usage"
    env = dict(os.environ, LC_NUMERIC="C", CETTA_PREPARED_PURE_NATIVE=args.mode)
    with tempfile.TemporaryFile(dir=work) as stream:
        with subprocess.Popen(["/usr/bin/time", "-o", usage, "-f", "%U %S %M", *cmd],
                              env=env, cwd=work, stdin=subprocess.DEVNULL, stdout=stream,
                              stderr=subprocess.PIPE, start_new_session=True) as run:
            try:
                _, err = run.communicate(timeout=args.timeout)
            finally:
                corpus.terminate_process_group(run)
            if run.returncode or err:
                raise ValueError(f"{engine} exit {run.returncode} {err[-600:]!r}")
        stream.seek(0)
        seen, result = observation(stream)
    u, s, rss = usage.read_text().split()
    result.update(process_cpu_s=float(u)+float(s), peak_rss_kib=int(rss))
    return seen, result


def compare(args, work, data):
    (work / "input.metta").write_bytes(data)
    expected = None
    samples = {"swipl": [], "cetta": []}
    for trial in range(args.trials):
        for engine in reversed(samples) if trial % 2 else samples:
            seen, result = sample(engine, args, work)
            if expected is not None and seen != expected:
                raise ValueError(f"{engine} parsed rows differ, got {seen}, expected {expected}")
            expected = seen
            samples[engine].append(result)
    for engine, rows in samples.items():
        def median(get):
            return statistics.median(map(get, rows))
        stages = [median(lambda x: x["stages"][stage]["cpu_s"]) for stage in STAGES[1:]]
        print(len(data), expected["rows"], engine, *(f"{n:.6f}" for n in stages),
              f"{median(lambda x: x['reader_cpu_s']):.6f}",
              median(lambda x: x["peak_rss_kib"]), flush=True)
    return dict(bytes=len(data), source_sha256=hashlib.sha256(data).hexdigest(),
                parsed=expected, samples=samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("native", "petta-dir", "bc-dir", "out"):
        parser.add_argument("--" + name, required=True, type=lambda s: Path(s).resolve())
    parser.add_argument("--part", type=int, action="append", choices=range(8),
                        help="library part, repeatable (default 0)")
    parser.add_argument("--kib", type=int, action="append",
                        help="end at the next complete form, repeatable (0 for the whole file)")
    parser.add_argument("--mode", choices=("0", "auto", "eager"), default="auto")
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--timeout", type=int, default=900)
    args = parser.parse_args()
    parts, sizes = args.part or [0], args.kib or [0]
    if min(sizes) < 0 or min(args.trials, args.timeout) < 1 or len(set(parts)) != len(parts):
        parser.error("use distinct parts, non-negative sizes and positive trials and timeout")
    report = dict(executable=corpus.sha256_file(args.native), mode=args.mode,
                  petta_sources=source_hashes(args.petta_dir), trials=args.trials,
                  swipl=subprocess.check_output(["swipl", "--version"], text=True).strip(),
                  query_sha256=hashlib.sha256(QUERY.encode()).hexdigest(),
                  parts=parts, kib=sizes, complete=False, results={})
    args.out.parent.mkdir(parents=True, exist_ok=True)

    def save():
        args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    save()
    print("bytes rows engine", *STAGES[1:], "reader_cpu_s peak_rss_kib")
    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        for index in parts:
            name = f"lib_{index}.metta"
            print(name, flush=True)
            data = (args.bc_dir / name).read_bytes()
            rows = report["results"][name] = []
            for prefix in prefixes(data, sizes):
                rows.append(compare(args, Path(tmp), prefix))
                save()
    report["complete"] = True
    save()


if __name__ == "__main__":
    main()
