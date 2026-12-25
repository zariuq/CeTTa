#!/usr/bin/env python3
"""Programs that go round keep what they hold, not what went by.

usage: check_memory_level.py PROGRAM... [--answers-only] [--jobs N]

A program's first line says how many rounds its shorter run takes, in which
languages it runs, and on how many workers:

    ; rounds 1500 in petta on 1 4 workers, in he on 1 worker

and the program goes round ROUNDS times.  Each language runs it with that
number and with twice as many.  Both runs must answer as the .expected file
beside the program, and the longer one's peak memory may be higher by at most
KEPT bytes for each further round, which is less than the smallest atom takes,
and by SPREAD bytes for each worker, however many rounds it was: when garbage
is collected is chance.  Under a sanitizer, whose memory says nothing about
the program's, --answers-only leaves the measurement out.  The binary is
$CETTA_BIN."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys

KEPT = 16
SPREAD = 2 << 20
HEADER = re.compile(r'; rounds (\d+) (in .*)\n')
PLACE = re.compile(r'in ([a-z ]+?) on ([\d ]+?) workers?\b')


def run(program, language, workers, rounds):
    """The answers of one run and its peak memory in bytes."""
    text = program.read_text().replace('ROUNDS', str(rounds))
    name = f'{program.stem}-{language}-{workers}-{rounds}'
    source = Path('runtime') / f'memory-level-{os.getpid()}-{name}.metta'
    source.write_text(text)
    try:
        child = subprocess.Popen(
            [os.environ['CETTA_BIN'], '--lang', language, '--profile', 'extended',
             '--num-threads', str(workers), '--no-results', str(source)],
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True)
        answers = child.stdout.read()
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
    finally:
        source.unlink()
    if child.returncode:
        answers += f'exit {child.returncode}\n'
    return answers, usage.ru_maxrss * 1024


def cases(program):
    """What a program's first line asks for: its language, workers and rounds."""
    header = HEADER.match(program.read_text())
    places = PLACE.findall(header[2]) if header else []
    if not places:
        sys.exit(f'{program}: the first line does not say its rounds and where')
    return [(program, language, int(workers), int(header[1]))
            for languages, counts in places
            for language in languages.split() for workers in counts.split()]


def check(case, measure):
    """Whether the case holds, and what is to be said about it."""
    program, language, workers, rounds = case
    where = f'{program}, {language}, {workers} worker{"s" * (workers > 1)}'
    expected = program.with_suffix('.expected').read_text()
    peaks, wrong = [], ''
    for count in (rounds, 2 * rounds):
        answers, peak = run(program, language, workers, count)
        peaks.append(peak)
        if answers != expected:
            wrong += (f'FAIL: {where}, {count} rounds, '
                      f'answers:\n{answers}expected:\n{expected}')
    if wrong:
        return False, wrong.rstrip('\n')
    if not measure:
        return True, f'PASS: {where}: answers as expected'
    said = (f'({peaks[0] >> 10} KiB at {rounds} rounds, '
            f'{peaks[1] >> 10} KiB at {2 * rounds})')
    if peaks[1] - peaks[0] > KEPT * rounds + SPREAD * workers:
        return False, (f'FAIL: {where}: {(peaks[1] - peaks[0]) / rounds:.0f} bytes '
                       f'more for each further round {said}')
    return True, f'PASS: {where}: level {said}'


def main():
    parser = argparse.ArgumentParser(usage=__doc__.split('\n\n')[1][len('usage: '):])
    parser.add_argument('programs', nargs='+', type=Path)
    parser.add_argument('--answers-only', action='store_true')
    parser.add_argument('--jobs', type=int, default=2)
    options = parser.parse_args()
    every = [case for program in options.programs for case in cases(program)]
    failed = False
    with ThreadPoolExecutor(options.jobs) as pool:
        for held, said in pool.map(lambda case: check(case, not options.answers_only),
                                   every):
            print(said, flush=True)
            failed |= not held
    return failed


if __name__ == '__main__':
    sys.exit(main())
