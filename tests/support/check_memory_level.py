#!/usr/bin/env python3
"""Programs that go round keep what they hold, not what went by.

usage: check_memory_level.py PROGRAM... [--answers-only]

A program's first line says how many rounds its shorter run takes, and in
which languages it runs:

    ; rounds 10000 in petta he

and the program goes round ROUNDS times.  Each language runs it with that
number and with twice as many.  Both runs must answer as the .expected file
beside the program, and the longer one's peak memory may be higher by at most
KEPT bytes for each further round, which is less than an atom and its place
in a table take.  Under a sanitizer, whose memory says nothing about the
program's, --answers-only leaves the measurement out.  The binary is
$CETTA_BIN."""
import os
from pathlib import Path
import re
import subprocess
import sys

KEPT = 64


def run(program, language, rounds):
    """The answers of one run and its peak memory in bytes."""
    text = program.read_text().replace('ROUNDS', str(rounds))
    source = Path('runtime') / f'memory-level-{os.getpid()}-{program.stem}.metta'
    source.write_text(text)
    try:
        child = subprocess.Popen(
            [os.environ['CETTA_BIN'], '--lang', language, '--profile',
             'extended', str(source)],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        answers = child.stdout.read()
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
    finally:
        source.unlink()
    if child.returncode:
        answers += f'exit {child.returncode}\n'
    return answers, usage.ru_maxrss * 1024


def main():
    programs = [Path(a) for a in sys.argv[1:] if a != '--answers-only']
    measure = '--answers-only' not in sys.argv
    if not programs:
        sys.exit(__doc__.split('\n\n')[1])
    failed = False
    for program in programs:
        header = re.match(r'; rounds (\d+) in ([a-z ]+)\n', program.read_text())
        if not header:
            sys.exit(f'{program}: the first line does not say its rounds')
        rounds, expected = int(header[1]), program.with_suffix('.expected').read_text()
        for language in header[2].split():
            peaks = []
            for count in (rounds, 2 * rounds):
                answers, peak = run(program, language, count)
                peaks.append(peak)
                if answers != expected:
                    print(f'FAIL: {program}, {language}, {count} rounds, '
                          f'answers:\n{answers}expected:\n{expected}')
                    failed = True
            kept = (peaks[1] - peaks[0]) / rounds
            if not measure:
                print(f'PASS: {program}, {language}: answers as expected')
            elif kept > KEPT:
                print(f'FAIL: {program}, {language}: {kept:.0f} bytes more '
                      f'for each further round ({peaks[0] >> 10} KiB at '
                      f'{rounds} rounds, {peaks[1] >> 10} KiB at {2 * rounds})')
                failed = True
            else:
                print(f'PASS: {program}, {language}: level '
                      f'({peaks[0] >> 10} KiB at {rounds} rounds, '
                      f'{peaks[1] >> 10} KiB at {2 * rounds})')
    return failed


if __name__ == '__main__':
    sys.exit(main())
