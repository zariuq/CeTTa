"""Run a proof checker over files that are known to be right or wrong, and count what it says about them.

    qualify_proof_checker.py RIGHT WRONG [--suffix .dk] [--jobs N] [--seconds N] [--rows FILE] -- COMMAND...

RIGHT and WRONG are folders. All files below them with the suffix are taken, by default those that Lean's
exporter writes (.ndjson). COMMAND gets the file as its last argument, and says by its exit status whether
the file is accepted (0), refused (1) or neither (2). The table has a line for each exit status with the
reason that the checker gives for it. FILE gets a line for each test. The exit status is 0 if all right
files are accepted and no wrong one is.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys
import time

SAYS = {0: "accepted", 1: "refused", 2: "undecided"}
# (Checked (Refused 3 10 (NotAdmitted ...)) ...), (Checked (Limit 7 memory) ...) and
# (lean:refused "line 10: malformed JSON")
REASON = re.compile(r"\(Checked \((?:(Limit|NotRead) |\w+ (?:[^\s()]+ )*\(?([\w:-]+))|\"line \d+: ([^:\"]*)")


def ask(command, path, seconds):
    began = time.time()
    try:
        run = subprocess.run([*command, str(path)], capture_output=True, timeout=seconds)
        said = SAYS.get(run.returncode, f"exit status {run.returncode}")
        found = REASON.search((run.stdout + run.stderr).decode(errors="replace")) if run.returncode else None
        reason = next(filter(None, found.groups()), "") if found else ""
    except subprocess.TimeoutExpired:
        said, reason = "no answer in time", ""
    return said, reason, time.time() - began


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("right", type=Path)
    parser.add_argument("wrong", type=Path)
    parser.add_argument("--suffix", default=".ndjson")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--seconds", type=float, help="how long the checker may take for a file")
    parser.add_argument("--rows", type=Path)
    parser.add_argument("command", nargs="+")
    args = parser.parse_args()
    files = [(right, path) for right, folder in ((True, args.right), (False, args.wrong))
             for path in sorted(folder.rglob("*" + args.suffix)) if path.is_file()]
    if len({right for right, _ in files}) < 2:
        parser.error(f"files that end with {args.suffix} are needed in both folders")
    with ThreadPoolExecutor(args.jobs) as pool:
        answers = list(pool.map(lambda test: ask(args.command, test[1], args.seconds), files))
    rows = [(right, path, *answer) for (right, path), answer in zip(files, answers)]
    if args.rows:
        args.rows.write_text("".join(f"{'right' if right else 'wrong'}\t{path}\t{said}\t{reason}\t{took:.2f}\n"
                                     for right, path, said, reason, took in rows))
    count = Counter((right, said, reason) for right, _, said, reason, _ in rows)
    print(f"{'right':>7}{'wrong':>7}")
    for said, reason in sorted({key[1:] for key in count}):
        print(f"{count[True, said, reason]:7}{count[False, said, reason]:7}  {said}{reason and ': ' + reason}")
    against = [row for row in rows if row[0] != (row[2] == "accepted")]
    against = [(right, path, said, reason) for right, path, said, reason, _ in against]
    for right, path, said, reason in against:
        print(f"{'right' if right else 'wrong'} {path}: {said}{reason and ': ' + reason}")
    return bool(against)


if __name__ == "__main__":
    sys.exit(main())
