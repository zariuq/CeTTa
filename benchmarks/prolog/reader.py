"""Qualify and time the original PeTTa reader on both Prolog implementations."""

import argparse
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests" / "prolog"))
from petta_coverage import check_reader, corpus
from petta_examples import with_corpus


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, required=True)
    parser.add_argument("--petta-dir", type=Path, required=True)
    parser.add_argument("--out", type=Path, default=Path(tempfile.gettempdir()),
                        help="parent directory for the temporary reader inputs")
    return with_corpus(parser, check)


def check(args, base):
    check = corpus.check_corpus(base, corpus.DEFAULT_MANIFEST, corpus.DEFAULT_OVERLAY_DIR,
                                corpus.DEFAULT_GOLDEN_DIR, True)
    if check.problems or check.entry_problems:
        raise SystemExit(str(check.problems or check.entry_problems))
    swipl = shutil.which("swipl")
    if not swipl:
        raise SystemExit("swipl is required for the reference run")
    native = args.native.resolve()
    with tempfile.TemporaryDirectory(dir=args.out) as directory:
        work = Path(directory)
        program, counts = check_reader(swipl, base, native, work, check.manifest["entries"])
        expected = "".join(f"{i}/{n}\n" for i, n in enumerate(counts))
        probe = work / "bench.pl"
        probe.write_text(program + """
count_forms([], N, N).
count_forms([_|Fs], N, Total) :- K is N+1, count_forms(Fs,K,Total).
bench :-
    example(I,Path), once(parsed_file(Path,Forms)), count_forms(Forms,0,N),
    write(I), write('/'), write(N), nl, fail.
bench.
""", encoding="utf-8")
        commands = {
            "cetta": [native, "--lang", "prolog", "--profile", "swi", "--query", "bench,halt.", probe],
            "swipl": [swipl, "-q", "-f", "none", "-s", probe, "-g", "bench", "-t", "halt"],
        }
        report = work / "usage"
        samples = {key: [] for key in commands}
        for i in range(7):
            for key in (commands if i % 2 else reversed(commands)):
                result = subprocess.run(
                    ["/usr/bin/time", "-o", report, "-f", "%U %S %M", *commands[key]],
                    capture_output=True, text=True, timeout=120)
                if result.returncode or result.stderr or result.stdout != expected:
                    raise SystemExit(f"{key} reader result changed, exit {result.returncode} "
                                     f"{result.stderr[:500]}")
                if i:
                    user, system, rss = report.read_text().split()
                    samples[key].append((float(user) + float(system), int(rss)))
        print("engine cpu_seconds peak_rss_kib")
        for key, values in samples.items():
            cpu, rss = zip(*values)
            print(key, f"{statistics.median(cpu):.3f}", int(statistics.median(rss)))


if __name__ == "__main__":
    main()
