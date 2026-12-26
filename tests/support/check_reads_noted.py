"""Is everything noted that the code of a let reads?

usage: check_reads_noted.py ENGINE petta|he COUNT FILE...

With CETTA_CHECK_READS=1 the engine compares what a let has asked the spaces with
what the firing rests on, and names on the error stream each question that the
firing does not know. It hears of every section on a space only where others could
act, as with CETTA_TRANSACTION_STEPS=1. Here nothing may be named, and the answers
have to be those without the check: for each FILE, and for the first COUNT random
programs of check_transform_answer_paths.py.
"""
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile

import check_transform_answer_paths as random_programs

NAMED = 'unreported reading: '
PER_FILE = 20


def run(command, path, **settings):
    p = subprocess.run([*command, str(path)], capture_output=True, text=True, timeout=300,
                       env={**os.environ, **settings})
    return p.returncode, p.stdout, p.stderr


def check(command, path):
    """What is wrong with PATH, as a list of lines."""
    plain = run(command, path, CETTA_TRANSACTION_STEPS='1')
    checked = run(command, path, CETTA_TRANSACTION_STEPS='1', CETTA_CHECK_READS='1')
    wrong = sorted({line for line in checked[2].splitlines() if line.startswith(NAMED)})
    if plain[:2] != checked[:2]:
        wrong.append('other answers with the check')
    return [f'{path}: {line}' for line in wrong]


def small(case):
    """Whether the model of the random programs goes through the CASE."""
    try:
        random_programs.expected(case)
    except random_programs.TooLarge:
        return False
    return True


def write_random(lang, out, count):
    random_programs.petta = lang == 'petta'
    head = random_programs.PETTA_HEAD if lang == 'petta' else random_programs.HE_HEAD
    for first in range(1, count + 1, PER_FILE):
        cases = [(k, random_programs.generate(k)) for k in range(first, min(first + PER_FILE, count + 1))]
        path = out / f'{lang}{first}.metta'
        path.write_text(head + '\n'.join(random_programs.program(k, case)
                                         for k, case in cases if small(case)) + '\n')
        yield path


def main():
    engine, lang, count, files = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4:]
    command = [engine, '--lang', lang, *(['--profile', 'extended'] if lang == 'he' else [])]
    with tempfile.TemporaryDirectory() as out, ThreadPoolExecutor(4) as pool:
        paths = [*map(Path, files), *write_random(lang, Path(out), count)]
        wrong = [line for lines in pool.map(lambda path: check(command, path), paths) for line in lines]
    for line in wrong[:40]:
        print(line)
    if wrong:
        sys.exit(f'FAIL: {lang}: {len(wrong)} places in {len(paths)} programs')
    print(f'PASS: {lang}: {len(paths)} programs note all that their lets read')


if __name__ == '__main__':
    main()
