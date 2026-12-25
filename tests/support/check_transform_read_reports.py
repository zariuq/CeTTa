"""Does everything that reads a space or a state say so?

usage: check_transform_read_reports.py ENGINE petta|he OUT

A premise has two paths. The first asks one construct, the second changes what
the construct has read and gives no answer. A rule may use the answer of the
first only if the construct still gives it after the change. If it does not,
the evaluation has read something without saying so.

Every construct is asked about a named space, about the program's own space
and about a state. What it met is taken away. Where it gathers answers, or
tests that there is none, something new is put in as well.
"""
import subprocess
import sys
from collections import Counter
from pathlib import Path

engine, lang, out = sys.argv[1], sys.argv[2], Path(sys.argv[3])
out.mkdir(parents=True, exist_ok=True)
he = lang == 'he'

# READ is one reading with one answer, S the space. A construct GATHERS if its
# value speaks about all answers there are. ABSENT ones speak about an atom
# that is not there.
ONE, GATHERS, ABSENT = 'one', 'gathers', 'absent'
SIZE = 'size-atom' if he else 'length'
CONSTRUCTS = {
    'plain': ('READ', ONE),
    'closed-pattern': ('(match S (fact 1) yes)', ONE),
    'joint-pattern': ('(match S (, (fact $x) (fact $y)) ($x $y))', ONE),
    'sourced-patterns': ('(match (, (S (fact $x)) (S (fact $y))) ($x $y))', ONE),
    'nested-match': ('(match S (fact $x) (match S (fact $x) $x))', ONE),
    'function': ('(facts S)', ONE),
    'argument': ('(same READ)', ONE),
    'data-field': ('(got READ 1)', ONE),
    'two-fields': ('(got READ READ)', ONE),
    'arithmetic': ('(+ READ 1)', ONE),
    'let': ('(let $y READ (+ $y 1))', ONE),
    'let*': ('(let* (($a READ) ($b (+ $a 1))) $b)', ONE),
    'if': ('(if (== READ 1) yes no)', ONE),
    'case': ('(case READ ((1 one) ($_ other)))', ONE),
    'once': ('(once READ)', ONE),
    'map-atom': ('(map-atom (1) $n READ)', ONE),
    'foldl-atom': ('(foldl-atom (1 2) 0 $a $b READ)', ONE),
    'transaction': ('(transaction READ)', ONE),
    'hyperpose': ('(hyperpose (READ (empty)))', ONE),
    'union-of-spaces': ('(match (| S &other) (fact $x) $x)', ONE),
    'meet-of-spaces': ('(match (, S &twin) (fact $x) $x)', ONE),
    'snapshot': ('(with-space-snapshot $kept S (match $kept (fact $x) $x))', ONE),
    'collapse': ('(collapse READ)', GATHERS),
    'collapse-atoms': ('(collapse (get-atoms S))', GATHERS),
    'collapse-superpose': ('(collapse (superpose (0 READ)))', GATHERS),
    'collapse-let': ('(collapse (let $y READ (+ $y 1)))', GATHERS),
    'collapse-function': ('(collapse (facts S))', GATHERS),
    'collapse-joint': ('(collapse (match S (, (fact $x) (fact $y)) ($x $y)))', GATHERS),
    'collapse-hyperpose': ('(collapse (hyperpose (READ (empty))))', GATHERS),
    'collapse-snapshot': ('(with-space-snapshot $kept S (collapse (match $kept (fact $x) $x)))', GATHERS),
    'collapse-transform': ('(collapse (transform S (, (read (fact $x))) (seen $x)))', GATHERS),
    'collapse-kept': ('(let $all (collapse READ) $all)', GATHERS),
    'collapse-field': ('(got (collapse READ) 1)', GATHERS),
    'size': (f'(let $all (collapse READ) ({SIZE} $all))', GATHERS),
    'default': ('(case (match S (absent $x) $x) ((1 one) (Empty none)))', ABSENT),
    'none-there': ('(let $all (collapse (match S (absent $x) $x)) (if (== $all ()) none some))', ABSENT),
}
if he:
    CONSTRUCTS |= {
        'chain': ('(chain READ $v (got $v))', ONE),
        'chain-eval': ('(chain (eval READ) $v (got $v))', ONE),
        'eval': ('(eval READ)', ONE),
        'evalc': ('(evalc READ &self)', ONE),
        'metta': ('(metta READ %Undefined% &self)', ONE),
        'function-return': ('(function (chain (eval READ) $v (return $v)))', ONE),
        'switch': ('(switch READ ((1 one) ($_ other)))', ONE),
        'unify': ('(unify S (fact $x) $x none)', ONE),
        'space-as-pattern': ('(let S (fact $x) $x)', ONE),
        'capture': ('(capture READ)', ONE),
        'directional': ('(pat:match% S (fact $x) $x)', ONE),
        'two-rules': ('(either S)', ONE),
        'collapse-two-rules': ('(collapse (either S))', GATHERS),
        'collapse-directional': ('(collapse (pat:match% S (fact $x) $x))', GATHERS),
        'collapse-bind': ('(collapse-bind READ)', GATHERS),
        'collapse-bind-size': ('(let $all (collapse-bind READ) (size-atom $all))', GATHERS),
        'chain-collapse': ('(chain (collapse READ) $v (got $v))', GATHERS),
        'evalc-collapse': ('(evalc (collapse READ) &self)', GATHERS),
        'metta-collapse': ('(metta (collapse READ) %Undefined% &self)', GATHERS),
        'function-collapse-bind': ('(function (chain (collapse-bind READ) $v (return $v)))', GATHERS),
        'map-collapse': ('(map-atom (1) $n (collapse READ))', GATHERS),
        'filter-collapse': ('(filter-atom (1 2) $n (== (collapse (match S (fact $n) $n)) (1)))', GATHERS),
        'assert': ('(assertEqual READ 1)', GATHERS),
        'assert-result': ('(assertEqualToResult READ (1))', GATHERS),
        'assert-includes': ('(assertIncludes READ (1))', GATHERS),
        'fold': ('(fold READ 0 $a $b (+ $a $b))', GATHERS),
        'collect': ('(collect READ)', GATHERS),
        'max': ('(let $all (collapse READ) (max-atom $all))', GATHERS),
        'unify-default': ('(unify S (absent $x) $x none)', ABSENT),
    }
else:
    CONSTRUCTS |= {
        'progn': ('(progn READ 1)', ONE),
        'prog1': ('(prog1 READ 1)', ONE),
        'maplist': ('(maplist (|-> ($n) (match S (fact $n) $n)) (1))', ONE),
        'eval': ('(eval READ)', ONE),
        'foldall': ('(foldall + (facts S) 0)', GATHERS),
        'forall': ('(forall (facts S) (small))', GATHERS),
        'sorted': ('(msort (collapse READ))', GATHERS),
        'member': ('(is-member 1 (collapse READ))', GATHERS),
        'unique': ('(unique-atom (collapse READ))', GATHERS),
        'transaction-collapse': ('(transaction (collapse READ))', GATHERS),
    }

STATE = '&count' if he else 'count'
PLACES = '&box', '&self', 'state'
# A branch of hyperpose is a thread of its own in PeTTa, without the states of
# this one. HE evaluates the atoms of a collapsed space, here the whole program,
# and its eval does not run get-state.
LEFT_OUT = {('petta', 'state', 'hyperpose'), ('petta', 'state', 'collapse-hyperpose'),
            ('he', '&self', 'collapse-atoms'), ('he', 'state', 'function-return')}


def items(text):
    """The items of a printed list."""
    text, depth, start, found = text.strip()[1:-1], 0, 0, []
    for at, char in enumerate(text + ' '):
        depth += (char == '(') - (char == ')')
        if char == ' ' and depth == 0:
            if text[start:at]:
                found.append(text[start:at])
            start = at + 1
    return Counter(found)


def program(place):
    """The lines, and what is asked: line N alone, N+1 while a second path
    makes the change, N+2 after the change."""
    state = place == 'state'
    space = '&box' if state else place
    lines = ['!(import! &self (library lib_transform))', '!(bind! &rules (new-space))', '!(bind! &box (new-space))',
             '!(bind! &other (new-space))', '!(bind! &twin (new-space))', '!(add-atom &twin (fact 1))',
             f'!(bind! {STATE} (new-state 1))' if he else f'!(change-state! {STATE} 1)',
             '(= (facts $s) (match $s (fact $x) $x))', '(= (same $x) $x)', '(= (small $x) (< $x 9))']
    if he:
        lines += ['!(import! &self (library pat))', '(= (either $s) (match $s (fact $x) $x))',
                  '(= (either $s) (match $s (fact $x) (again $x)))']
    if state:
        begin = [f'!(change-state! {STATE} 1)']
    else:
        begin = [f'!(collapse (match {space} (fact $x) (remove-atom {space} (fact $x))))',
                 f'!(collapse (match {space} (absent $x) (remove-atom {space} (absent $x))))',
                 f'!(add-atom {space} (fact 1))']
    asked = []

    def ask(paths):
        lines.append(f'!(line {ask.count} (collapse (transform &rules (let $v (superpose ({paths}))) (done $v))))')
        ask.count += 1

    ask.count = 0
    for construct, (code, kind) in CONSTRUCTS.items():
        if (lang, place, construct) in LEFT_OUT or state and ('READ' not in code or ' S ' in code):
            continue
        code = code.replace('READ', f'(get-state {STATE})' if state else '(match S (fact $x) $x)')
        code = code.replace('S ', f'{space} ').replace('S)', f'{space})')
        changes = []
        if state:
            changes.append(f'(change-state! {STATE} 2)')
        elif kind == ABSENT:
            changes.append(f'(add-atom {space} (absent 1))')
        else:
            changes.append(f'(remove-atom {space} (fact 1))')
            if kind == GATHERS:
                changes.append(f'(add-atom {space} (fact 2))')
        for change in changes:
            asked.append((ask.count, construct, code, change))
            lines.extend(begin)
            ask(code)
            lines.extend(begin)
            ask(f'{code} (let $_ {change} (empty))')
            lines.extend(begin + [f'!{change}'])
            ask(code)
    return lines, asked


wrong = count = 0
for place in PLACES:
    lines, asked = program(place)
    path = out / f'{lang}-{place.strip("&")}.metta'
    path.write_text('\n'.join(lines) + '\n')
    run = subprocess.run([engine, '--lang', lang, '--profile', 'extended', str(path)],
                         capture_output=True, text=True, timeout=600)
    seen = {}
    for line in run.stdout.splitlines():
        line = line[1:-1] if he and line.startswith('[') else line
        if line.startswith('(line '):
            number, answers = line[len('(line '):-1].split(' ', 1)
            seen[int(number)] = answers
    for number, construct, code, change in asked:
        count += 1
        alone, beside, after = (seen.get(number + i) for i in range(3))
        if None in (alone, beside, after):
            fault = 'NO LINE'
        elif '(done' not in alone:
            fault = 'NO ANSWER ALONE'
        elif items(beside) - items(after):
            fault = 'STALE ANSWER'
        else:
            continue
        wrong += 1
        print(f'{fault}: {construct} in {place}: {code} then {change}: '
              f'alone {alone}, beside the change {beside}, after it {after}')
    if run.returncode:
        print(run.stderr.strip()[-500:])
print(f'{lang}: {count} questions, {wrong} wrong')
sys.exit(1 if wrong else 0)
