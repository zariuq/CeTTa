#!/usr/bin/env python3
"""Programs whose answer is known by the way they are made, in many sizes.

A table, a stack or a counter that ends somewhere shows here as a wrong answer,
an error or a crash. Each function below makes programs of one kind of size: how
many patterns a match has, how many variables a pattern, how many arguments a
function, how deep a term is nested, and so on. The sizes are those around powers
of two, where such tables end, and the largest one of each kind. Every program
runs in PeTTa and in HE, there also in the profile he-compat, which reads no
number that has more than 64 bits.

Usage: check_program_sizes.py BINARY [KIND...]"""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

LANGUAGES = {'petta': [], 'he': [], 'he-compat': ['--profile', 'he-compat']}
SIZES = (1, 2, 33, 64, 65, 128, 129, 257, 1025, 4097, 65537, 131073, 262145, 524289)
SECONDS = 300
KINDS = {}


def kind(top, low=1, he=None, compat=None):
    """the sizes go from `low` to `top`, in HE to `he` and in its profile to `compat`"""
    def add(make):
        KINDS[make.__name__] = (make, low, {'petta': top, 'he': he or top, 'he-compat': compat or he or top})
        return make
    return add


def tuple_of(items):
    return '(%s)' % ' '.join(map(str, items))


def symbols(n, letter='a'):
    return ['%s%d' % (letter, i) for i in range(n)]


def variables(n, letter='x'):
    return ['$%s%d' % (letter, i) for i in range(n)]


def nested(n, inside, wrap):
    """`inside`, wrapped n times: wrap(0, ...) is the outermost"""
    for i in reversed(range(n)):
        inside = wrap(i, inside)
    return inside


def lines(items):
    return '\n'.join(items) + '\n'


def count(collection):
    return '!(let $all (collapse %s) (size-atom $all))' % collection


def edges(n):
    return lines('(e%d k%d k%d)' % (i, i, i + 1) for i in range(n))


# Matches and patterns.

@kind(129)
def matches_in_one_another(n):
    return edges(n) + '!' + nested(n, '(way $x0 $x%d)' % n, lambda i, inside:
        '(match &self (e%d $x%d $x%d) %s)' % (i, i, i + 1, inside)), '(way k0 k%d)' % n


@kind(129)
def patterns_of_one_match(n):
    together = ' '.join('(e%d $x%d $x%d)' % (i, i, i + 1) for i in range(n))
    return edges(n) + '!(match &self (, %s) (way $x0 $x%d))' % (together, n), '(way k0 k%d)' % n


@kind(4097)
def variables_of_a_pattern(n):
    return '%s\n!(match &self %s (ends $x0 $x%d))' % (
        tuple_of(['t'] + symbols(n)), tuple_of(['t'] + variables(n)), n - 1), '(ends a0 a%d)' % (n - 1)


@kind(4097, low=2)
def places_of_one_variable(n):
    return '%s\n%s\n!(match &self %s (all $x))' % (
        tuple_of(['t'] + ['a'] * n), tuple_of(['t'] + ['a'] * (n - 1) + ['b']), tuple_of(['t'] + ['$x'] * n)), '(all a)'


@kind(1025)
def depth_of_a_pattern(n):
    term = nested(n, 'end', lambda i, inside: '(P %d %s)' % (i, inside))
    pattern = nested(n, '$end', lambda i, inside: '(P $x%d %s)' % (i, inside))
    return '(d %s)\n!(match &self (d %s) (ends $x0 $x%d $end))' % (term, pattern, n - 1), '(ends 0 %d end)' % (n - 1)


@kind(4097, he=2049)
def depth_of_a_value(n):
    return ('(= (len Z) 0)\n(= (len (S $n)) (+ 1 (len $n)))\n(d %s)\n!(match &self (d $x) (len $x))'
            % nested(n, 'Z', lambda i, inside: '(S %s)' % inside)), n


@kind(4097)
def atoms_with_one_head(n):
    return (lines('(p a%d b%d)' % (i, i) for i in range(n)) + count('(match &self (p $x $y) $x)')
            + '\n!(match &self (p a%d $y) $y)' % (n - 1)), 'b%d' % (n - 1)


@kind(1025)
def equations_as_data(n):
    return lines('(= (g a%d) b%d)' % (i, i) for i in range(n)) + count('(match &self (= (g $x) $y) ($x $y))'), n


# Functions.

@kind(4097)
def arguments_of_a_function(n):
    return '(= %s (ends $x0 $x%d))\n!%s' % (
        tuple_of(['f'] + variables(n)), n - 1, tuple_of(['f'] + symbols(n))), '(ends a0 a%d)' % (n - 1)


@kind(129)
def arguments_of_a_type(n):
    return '(: f (-> %s Number))\n(= %s (+ $x0 $x%d))\n!%s' % (
        ' '.join(['Number'] * n), tuple_of(['f'] + variables(n)), n - 1, tuple_of(['f', *range(1, n + 1)])), n + 1


@kind(129)
def variables_of_a_type(n):
    return '(: f (-> %s $t%d))\n(= %s $x%d)\n!%s' % (
        ' '.join(variables(n, 't')), n - 1, tuple_of(['f'] + variables(n)), n - 1, tuple_of(['f', *range(n)])), n - 1


@kind(129)
def types_of_a_symbol(n):
    return lines('(: a T%d)' % i for i in range(n)) + count('(get-type a)'), n


@kind(4097)
def equations_of_a_function(n):
    return lines('(= (f k%d) r%d)' % (i, i) for i in range(n)) + '!(f k%d)' % (n - 1), 'r%d' % (n - 1)


@kind(1025)
def equations_found_for_a_variable(n):
    return lines('(= (g a%d) b%d)' % (i, i) for i in range(n)) + count('(let $y (g $x) ($x $y))'), n


@kind(1025)
def answers_of_a_function(n):
    return lines('(= (f) %d)' % i for i in range(n)) + '(= (g $x) (h $x))\n' + count('(g (f))'), n


@kind(4097, he=257)
def functions_that_call_the_next(n):
    return lines('(= (f%d $x) (f%d (+ $x 1)))' % (i, i + 1) for i in range(n)) + '(= (f%d $x) $x)\n!(f0 0)' % n, n


@kind(1025)
def calls_in_one_another(n):
    return '(= (inc $x) (+ $x 1))\n!' + nested(n, '0', lambda i, inside: '(inc %s)' % inside), n


@kind(65537)
def calls_that_wait(n):
    return '(= (count $n) (if (== $n 0) 0 (+ 1 (count (- $n 1)))))\n!(count %d)' % n, n


@kind(65537)
def calls_at_the_end(n):
    return '(= (count $n $r) (if (== $n 0) $r (count (- $n 1) (+ $r 1))))\n!(count %d 0)' % n, n


# Forms of the language.

@kind(1025)
def lets_in_one_another(n):
    return '!(let $x0 1 %s)' % nested(n - 1, '$x%d' % (n - 1), lambda i, inside:
        '(let $x%d (+ $x%d 1) %s)' % (i + 1, i, inside)), n


@kind(1025)
def bindings_of_a_let(n):
    return '!(let* (($x0 1) %s) $x%d)' % (
        ' '.join('($x%d (+ $x%d 1))' % (i, i - 1) for i in range(1, n)), n - 1), n


@kind(4097)
def branches_of_a_case(n):
    return '!(case k%d %s)' % (n - 1, tuple_of('(k%d r%d)' % (i, i) for i in range(n))), 'r%d' % (n - 1)


@kind(1025)
def cases_in_one_another(n):
    return '!' + nested(n, 'found', lambda i, inside: '(case k%d ((k%d %s) ($_ lost)))' % (i, i, inside)), 'found'


@kind(1025)
def conditions_in_one_another(n):
    return '!' + nested(n, 'found', lambda i, inside: '(if (== %d %d) %s lost)' % (i, i, inside)), 'found'


@kind(4097)
def alternatives(n):
    return count('(superpose %s)' % tuple_of(symbols(n))), n


@kind(1025)
def collections_in_one_another(n):
    opened = ' '.join('($x%d (car-atom $x%d))' % (i + 1, i) for i in range(n))
    return '!(let* (($x0 %s) %s) $x%d)' % (
        nested(n, 'a', lambda i, inside: '(collapse %s)' % inside), opened, n), 'a'


# Lists, numbers, names and texts.

def with_lists(ask, *lists):
    facts = lines('(list%d %s)' % (i, tuple_of(items)) for i, items in enumerate(lists))
    return facts + '!' + nested(len(lists), ask, lambda i, inside: '(match &self (list%d $l%d) %s)' % (i, i, inside))


@kind(65537)
def length_of_a_list(n):
    return with_lists('(size-atom $l0)', range(n)), n


@kind(65537)
def last_of_a_list(n):
    return with_lists('(index-atom $l0 %d)' % (n - 1), range(n)), n - 1


@kind(65537, low=2)
def second_of_a_list(n):
    return with_lists('(let $rest (cdr-atom $l0) (car-atom $rest))', range(n)), 1


def grown_lists(ask):
    """`grow` puts an element before a list at each step, `look` takes the second element of the same list at each step"""
    return ('!(bind! &step (new-state 0))\n(= (grow $n $list) (if (== $n 0) $list\n'
            '   (let $_ (change-state! &step $n) (grow (- $n 1) (cons-atom $n $list)))))\n'
            '(= (look $n $list) (if (== $n 0) (ends (get-state &step) (size-atom $list))\n'
            '   (let ($first $rest) (decons-atom $list)\n'
            '      (let $_ (change-state! &step (car-atom $rest)) (look (- $n 1) $list)))))\n' + ask)


@kind(524289, he=4097)
def elements_put_before_a_list(n):
    return grown_lists('!(let $list (grow %d ()) (ends (car-atom $list) (index-atom $list %d) (size-atom $list)))'
                       % (n, n - 1)), '(ends 1 %d %d)' % (n, n)


@kind(524289, he=4097, low=2)
def looks_at_a_list(n):
    return grown_lists('(= (both $n) (look $n (grow $n ())))\n!(both %d)' % n), '(ends 2 %d)' % n



@kind(4097)
def different_in_a_list(n):
    return with_lists('(let $u (unique-atom $l0) (size-atom $u))', symbols(n) * 2), n


@kind(4097)
def list_without_another(n):
    return with_lists('(let $u (subtraction-atom $l0 $l1) $u)', symbols(n + 1), symbols(n)), '(a%d)' % n


@kind(4097)
def list_within_another(n):
    return with_lists('(let $u (intersection-atom $l0 $l1) (size-atom $u))', symbols(n), symbols(2 * n)), n


@kind(4097)
def list_beside_another(n):
    return with_lists('(let $u (union-atom $l0 $l0) (size-atom $u))', range(n)), 2 * n


@kind(4097, compat=2)
def digits_of_a_number(n):
    return '!(- (+ 1%s 1) 1%s)' % ('0' * n, '0' * n), 1


@kind(65537)
def length_of_a_name(n):
    name, other = 'n' * n, 'n' * n + 'o'
    return '(= (f %s) right)\n(= (f %s) wrong)\n!(f %s)' % (name, other, name), 'right'


@kind(65537)
def length_of_a_text(n):
    text = 't' * n
    return '(is "%s" right)\n(is "%so" wrong)\n!(match &self (is "%s" $which) $which)' % (text, text, text), 'right'


@kind(65537)
def length_of_a_comment(n):
    return '; %s\n!(+ 1 1)' % ('c' * n), 2


# What a program changes and what it reads.

@kind(4097)
def atoms_added(n):
    added = '!(let $all (collapse (let $x (superpose %s) (add-atom &self (in $x)))) (size-atom $all))\n' % tuple_of(symbols(n))
    return added + count('(match &self (in $x) $x)'), n


@kind(1025)
def atoms_taken_away(n):
    return (lines('(in a%d)' % i for i in range(n)) + lines('!(remove-atom &self (in a%d))' % i for i in range(n - 1))
            + '!(match &self (in $x) $x)'), 'a%d' % (n - 1)


@kind(1025)
def changes_of_a_state(n):
    return '!(bind! &s (new-state 0))\n%s!(get-state &s)' % lines('!(change-state! &s %d)' % (i + 1) for i in range(n)), n


@kind(1025)
def states(n):
    return (lines('!(bind! &s%d (new-state %d))' % (i, i) for i in range(n))
            + '!(ends (get-state &s0) (get-state &s%d))' % (n - 1)), '(ends 0 %d)' % (n - 1)


@kind(1025)
def spaces(n):
    return (lines('!(bind! &s%d (new-space))\n!(add-atom &s%d (in %d))' % (i, i, i) for i in range(n))
            + '!(match &s%d (in $x) (found $x))' % (n - 1)), '(found %d)' % (n - 1)


@kind(240)
def length_of_a_module_name(n):
    name = 'm' * n
    return '!(import! &self %s)\n!(match &self (from $x) $x)' % name, 'module', {name: '(from module)\n'}


@kind(120)
def modules_that_import_the_next(n):
    files = {'module%d' % i: ('!(import! &self module%d)\n' % (i + 1) if i + 1 < n else '') + '(from %d)\n' % i for i in range(n)}
    return '!(import! &self module0)\n' + count('(match &self (from $x) $x)'), n, files


def run(binary, place, language, name, size):
    program, answer, *files = KINDS[name][0](size)
    folder = Path(place) / ('%s-%s-%d' % (language, name, size))
    folder.mkdir()
    for module, text in (files[0] if files else {}).items():
        (folder / (module + '.metta')).write_text(text)
    path = folder / 'program.metta'
    path.write_text(program + '\n')
    command = [binary, '--lang', language.partition('-')[0], *LANGUAGES[language], str(path)]
    try:
        done = subprocess.run(command, capture_output=True, text=True, timeout=SECONDS, cwd=folder)
    except subprocess.TimeoutExpired:
        return 'no end'
    said = (done.stdout.strip().splitlines() or [''])[-1]
    if done.returncode == 0 and said == (str(answer) if language == 'petta' else '[%s]' % answer):
        return None
    return 'status %d, %s instead of %s %s' % (done.returncode, said[:80] or 'nothing', str(answer)[:60], done.stderr.strip()[:200])


def main():
    binary, chosen = os.path.abspath(sys.argv[1]), sys.argv[2:] or list(KINDS)
    jobs = [(language, name, size) for language in LANGUAGES for name in chosen
            for size in sorted({*SIZES, KINDS[name][2][language]})
            if KINDS[name][1] <= size <= KINDS[name][2][language]]
    workers = int(os.environ.get('CETTA_SUITE_FIXTURE_JOBS') or min(6, os.cpu_count() or 1))
    with tempfile.TemporaryDirectory(prefix='program-sizes-') as place, ThreadPoolExecutor(workers) as pool:
        results = list(pool.map(lambda job: run(binary, place, *job), jobs))
    wrong = [(job, result) for job, result in zip(jobs, results) if result]
    for (language, name, size), result in wrong:
        print('FAIL: %s, %s, size %d: %s' % (language, name.replace('_', ' '), size, result))
    if wrong:
        sys.exit(1)
    print('PASS: %d programs of %d kinds of size answer as they are made to' % (len(jobs), len(chosen)))


if __name__ == '__main__':
    main()
