#!/usr/bin/env python3
"""Check that the memory to read a Dedukti file grows with the file.

usage: check_reader_growth.py CETTA

The file has comments, comments in comments, pragmas, commands, strings and quoted names, some of them on one
line. A reader that copied the rest of the text at each of them would take sixteen times as much memory for a
file that is four times as long. Five times as much is allowed, above what an empty file takes. The file is read
by a parser, and once more by a program of the calculus, which needs more for each character. Both are stored
before, since compiling the grammar takes more memory than a short file."""
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SIZES = {"parser": 150, "transform": 40}
TIMES = 5
ENTRIES = 6                                             # a pragma is none
TEXT = """(; number {i} ;) c{i} : A.
(; number (; {i} (; and ;) ;) ;) d{i} : A.
#PRAGMA number {i}.
#ASSERT c{i} : A.
#PRINT "number \\"{i}\\"".
{{|c {i}|}} : A. (; number {i} ;) {{|d {i}|}} : A.
"""
GRAMMAR = ["dedukti/DkSyntax.module", "Syntax", "DkFile"]
PROGRAM = """!(import! &self "{library}")
!(checker:use-reader "{reader}")
!(let* (($parser (checker:stored-parser "{stored}" {grammar})) ($text (fs:read-text "{file}"))
        ($read (dk:text-lines $parser $text)))
   (case $read (((DkFileLines $lines) (let $n (size-atom $lines) (println! (entries $n)))) ($_ (println! $read)))))
"""


def peak(cetta, folder, reader, n):
    """The most memory in KiB that reading takes. The reader has to find every entry."""
    source, program, told = (Path(folder) / name for name in ("File.dk", "read.metta", "peak"))
    source.write_text("".join(TEXT.format(i=i) for i in range(n)))
    program.write_text(PROGRAM.format(library=ROOT / "lib/dk_source.metta", reader=reader, file=source,
                                      stored=Path(folder) / "stored", grammar=" ".join(f'"{part}"' for part in GRAMMAR)))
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
    wrong = 0
    for reader, n in SIZES.items():
        with tempfile.TemporaryDirectory() as folder:
            cetta = str(Path(sys.argv[1]).resolve())
            subprocess.run([cetta, "--no-results", "--lang", "petta", str(ROOT / "tools/compile_grammar.metta"),
                            "--reader", reader, str(Path(folder) / "stored"), *GRAMMAR], check=True)
            empty, some, more = (peak(cetta, folder, reader, m) for m in (0, n, 4 * n))
        right = more - empty <= TIMES * (some - empty)
        print(f"{'PASS' if right else 'FAIL'}: {some - empty} KiB for {ENTRIES * n} entries of Dedukti, "
              f"{more - empty} KiB for {4 * ENTRIES * n} ({reader})", flush=True)
        wrong += not right
    return wrong


if __name__ == "__main__":
    sys.exit(main())
