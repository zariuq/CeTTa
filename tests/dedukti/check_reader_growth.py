#!/usr/bin/env python3
"""Check that the memory to read a Dedukti file grows with the file.

usage: check_reader_growth.py CETTA

The file has comments, comments in comments, pragmas, commands, strings and quoted names, some of them on one
line. A reader that copied the rest of the text at each of them would take sixteen times as much memory for a
file that is four times as long. Five times as much is allowed, above what an empty file takes."""
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
N = 150
TIMES = 5
ENTRIES = 6                                             # a pragma is none
TEXT = """(; number {i} ;) c{i} : A.
(; number (; {i} (; and ;) ;) ;) d{i} : A.
#PRAGMA number {i}.
#ASSERT c{i} : A.
#PRINT "number \\"{i}\\"".
{{|c {i}|}} : A. (; number {i} ;) {{|d {i}|}} : A.
"""
PROGRAM = """!(import! &self "{reader}")
!(let* (($parser (dk:source-parser)) ($text (fs:read-text "{file}")) ($read (dk:text-lines $parser $text)))
   (case $read (((DkFileLines $lines) (let $n (size-atom $lines) (println! (entries $n)))) ($_ (println! $read)))))
"""


def peak(cetta, folder, n):
    """The most memory in KiB that reading takes. The reader has to find every entry."""
    source, program, told = (Path(folder) / name for name in ("File.dk", "read.metta", "peak"))
    source.write_text("".join(TEXT.format(i=i) for i in range(n)))
    program.write_text(PROGRAM.format(reader=ROOT / "lib/dk_source.metta", file=source))
    child = os.fork()
    if child == 0:                                      # it has no other children than this run
        done = subprocess.run([cetta, "--no-results", "--lang", "petta", str(program)], capture_output=True, text=True)
        if done.returncode or done.stdout.strip() != f"(entries {ENTRIES * n})":
            print(f"FAIL: exit status {done.returncode}\n{done.stdout[-500:]}{done.stderr[-500:]}", flush=True)
            os._exit(1)
        told.write_text(str(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
        os._exit(0)
    if os.waitpid(child, 0)[1]:
        sys.exit(1)
    return int(told.read_text())


def main():
    with tempfile.TemporaryDirectory() as folder:
        empty, some, more = (peak(str(Path(sys.argv[1]).resolve()), folder, n) for n in (0, N, 4 * N))
    right = more - empty <= TIMES * (some - empty)
    print(f"{'PASS' if right else 'FAIL'}: {some - empty} KiB for {ENTRIES * N} entries of Dedukti, "
          f"{more - empty} KiB for {4 * ENTRIES * N}")
    return not right


if __name__ == "__main__":
    sys.exit(main())
