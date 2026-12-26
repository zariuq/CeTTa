#!/usr/bin/env python3
"""A refused request for memory never becomes an answer or a verdict. Every request that the program makes for a
question or for a file of proofs is refused, one in each run. The run then ends as with all the memory, or with a
message and a status that is neither an answer nor a verdict.

usage: check_refused_memory.py BIN LIBRARY (tests/support/refuse_request.c as a shared library)"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import tempfile

FILES = Path(__file__).resolve().parents[1] / 'lean/computed_kernel/files'


def levels(inside):
    return '(s ' * 20 + inside + ')' * 20


def eightfold(name, part):
    """Bindings of a let*: the last one is a tree with 8 ** 4 times the part."""
    return ' '.join(f'(${name}{i} ({" ".join([f"${name}{i - 1}" if i > 1 else part] * 8)}))' for i in range(1, 5))


LONG = '''(= (long $n)
   (let $places (range-atom 0 $n) (foldl-atom $places () $all $i (cons-atom (part $i) $all))))'''
NAMES = [' '.join(f'(p ${letter}{i})' for i in range(9)) for letter in 'ab']
LEVELS = levels('z'), levels('$x'), levels('$y')

# What a question is about: what stands before it, the question, and the answers to both. The sizes are those at which
# the tables of the evaluator have to grow.
HE = {
    'a value of many parts and levels meets its pattern': ('', f'''
!(let* ({eightfold('a', '(p)')} {eightfold('b', '($v)')})
   (case (big $a4 {LEVELS[0]}) (((big $b4 {LEVELS[1]}) yes) ($other no))))''', '[yes]'),
    'many names': ('', f'!(=alpha ({NAMES[0]}) ({NAMES[1]}))', '[True]'),
    'many levels': ('', f'!(=alpha {LEVELS[1]} {LEVELS[2]})', '[True]'),
    'the variable of a term within a term': ('', '!(let $x 5 (quote (f (g $x))))', '[(quote (f (g 5)))]'),
    'a name for a long value': (LONG, '!(bind! &long (long 10))\n!(size-atom &long)', '[()]\n[10]'),
    'the pairs of a transform': ('''
!(import! &self (library lib_transform))
!(bind! &pairs (new-space))
!(add-atom &pairs (left 1))
!(add-atom &pairs (right 1))''', '!(collapse (transform &pairs (, (left $x) (right $x)) (meet $x)))',
        '[()]\n[()]\n[()]\n[()]\n[((meet 1))]'),
}
PETTA = {'a number is no name': ('', '!(== (+ 1 2) 3)', 'true')}


def proofs():
    """Each file with its name, the lines at its beginning whose requests are not refused, and the status of the
    checker: 0 accepts the file, 1 refuses it, any other one is no verdict."""
    for name, verdict in (('numbers', 0), ('small-recursor-at-u', 0), ('type-behind-a-definition', 0),
                          ('small-recursor', 1)):
        yield name, '', (FILES / f'{name}.ndjson').read_text(), verdict
    # The theorem Nat.log2 73786976294838206463 = 65, and the false one with 0 in the place of 65.
    text, right = (FILES / 'arithmetic.ndjson').read_text(), '"natVal":"65"'
    at = text.index(right)
    before, text = text[:text.rindex('\n', 0, at) + 1], text[:text.index('\n', text.index('{"thm"', at)) + 1]
    yield 'the length of a number', before, text, 0
    yield 'a false length of a number', before, text.replace(right, '"natVal":"0"'), 1


def cases():
    """The language, the name, the text before and the whole text, the status, and what is written, if that matters."""
    for language, questions in ('he', HE), ('petta', PETTA):
        for name, (before, question, answers) in questions.items():
            yield language, name, before + '\n', before + '\n' + question + '\n', 0, answers
    for name, before, text, verdict in proofs():
        yield 'lean', name, before, text, verdict, None


def run(binary, language, program, **environment):
    profile = ('--profile', 'open') if language == 'lean' else ()
    result = subprocess.run([binary, '--lang', language, *profile, program], stdin=subprocess.DEVNULL,
                            capture_output=True, text=True, errors='replace', timeout=120,
                            env={**os.environ, 'LD_PRELOAD': library, **environment})
    return result.returncode, result.stdout.strip(), result.stderr.strip()


def checked(binary, folder, language, name, before, text, right, answers, pool):
    """For each request that is made behind the text before: whether the run said that it has no answer without it."""
    program, counts = Path(folder, 'program'), [0]
    for part, end in ((before, 0),) * bool(before) + ((text, right),):
        program.write_text(part)
        status, output, message = run(binary, language, program, REQUESTS_FILE=str(program.with_suffix('.requests')))
        written = answers is None or output == answers or part is before and answers.startswith(output)
        assert status == end and written, f'{name}: status {status}, {output[-300:]!r}, {message[-300:]!r}'
        counts.append(int(program.with_suffix('.requests').read_text()))

    def without(request):
        status, output, message = run(binary, language, program, REFUSED_REQUEST=str(request))
        same = status == right and answers in (None, output)
        assert same or (status not in (0, 1) and output + message if language == 'lean' else status and message), \
            f'{name}, request {request}: status {status}, {output[-300:]!r}, {message[-300:]!r}'
        return not same

    return list(pool.map(without, range(counts[-2] + 1, counts[-1] + 1)))


def main():
    global library
    binary, library = (str(Path(name).resolve()) for name in sys.argv[1:3])
    tried = said = 0
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(len(os.sched_getaffinity(0))) as pool:
        for language, name, *case in cases():
            ended = checked(binary, folder, language, name, *case, pool)
            assert any(ended), f'{name}: no request was needed'
            tried, said = tried + len(ended), said + sum(ended)
    print(f'PASS: {tried} requests for memory refused, one in each run: {said} runs ended with a message, '
          f'{tried - said} ended as with all the memory')


if __name__ == '__main__':
    main()
