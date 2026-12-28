#!/usr/bin/env python3
"""Observe projection semantics across call preparation and execution routes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

from engine_features import prime_built


EFFECTS = '''(: mark (-> Number %Undefined%))
(= (mark $value)
   (let $_ (add-atom &self (seen $value)) (payload $value tail)))
!(let $items (mark (superpose (1 1 2))) (car-atom $items))
!(collapse (match &self (seen $value) $value))
!(let $items (mark (superpose (3 3))) (cdr-atom $items))
!(collapse (match &self (seen $value) $value))
'''
LIVE = '''(= (project $value) (car-atom (later $value)))
!(project 0)
!(add-atom &self (unrelated row))
!(project 1)
!(add-atom &self (= (later $value) (answer $value)))
!(project 2)
!(add-atom &self (= (later $value) (second $value)))
!(collapse (project 3))
'''
CHOICE = '''(= (choose) left)
(= (choose) right)
!(car-atom ((choose) tail))
!(let $items ((choose) tail) (car-atom $items))
'''


def cases(petta, modern):
    wrap = (lambda value: value + '\n') if petta else (lambda value: '[' + value + ']\n')
    entries = []
    for operation in ('car-atom', 'cdr-atom'):
        for value in ('()', '5'):
            source = f'!({operation} {value})\n'
            if not petta and value != '()':
                # HE's typed check refuses a scalar where the signature
                # takes an Expression, before the operation runs.
                expected = (0, wrap(f'(Error ({operation} {value}) '
                                    '(BadArgType 1 Expression Number))'), '')
            elif not petta:
                expected = (0, wrap(f'(Error ({operation} {value}) "{operation} expects a '
                                    'non-empty expression as an argument")'), '')
            elif modern and operation == 'car-atom' and value == '()':
                expected = (2, '', 'error: uncaught PeTTa error: car_atom_empty: '
                                  'car-atom expects a non-empty expression\n')
            else:
                expected = (0, wrap('()'), '')
            entries.append((operation + '-' + ('empty' if value == '()' else 'scalar'), source, expected))
    entries += [('head', '!(car-atom (a b))\n', (0, wrap('a'), '')),
                ('tail', '!(cdr-atom (a b))\n', (0, wrap('(b)'), ''))]
    effects = ('payload\npayload\npayload\n(1 1 2)\n(3 tail)\n(3 tail)\n(1 1 2 3 3)\n'
               if petta else '[payload, payload, payload]\n[(1 1 2)]\n'
                    '[(3 tail), (3 tail)]\n[(1 1 2 3 3)]\n')
    choice = 'left\nright\nleft\nright\n' if petta else '[left, right]\n[left, right]\n'
    # A body translated before `later` is defined calls it once it is.
    live = 'later\ntrue\nlater\ntrue\nanswer\ntrue\n(answer second)\n' if petta else (
            # HE leaves car-atom's Expression argument unevaluated, so the
            # later equations never reach it (hyperon-experimental agrees).
            '[later]\n[()]\n[later]\n[()]\n[later]\n[()]\n[(later)]\n')
    entries += [('effects', EFFECTS, (0, effects, '')),
                ('returned-choice', CHOICE, (0, choice, '')),
                ('live-callability', LIVE, (0, live, ''))]
    if petta and not modern:
        entries.append(('returned-argument-contract', '''(: pure-guarded-input (-> Number Number))
(= (pure-guarded-input $x) (+ $x 1))
(= (pure-returned-input $role) (pure-guarded-input "bad"))
!(pure-returned-input 0)
(: guarded-input (-> Number Number))
(= (guarded-input $x)
   (let $_ (add-atom &self (input-body $x)) 7))
(= (returned-input $role) (guarded-input "bad"))
(= (valid-returned-input $role) (guarded-input 4))
!(returned-input 0)
!(collapse (match &self (input-body $x) $x))
!(valid-returned-input 0)
!(collapse (match &self (input-body $x) $x))
''', (0, '()\n7\n(4)\n', '')))
        entries.append(('returned-result-contract', '''(: pure-guarded-result (-> Number Number))
(= (pure-guarded-result $x) "bad")
(= (pure-returned-result $role) (pure-guarded-result 4))
!(pure-returned-result 0)
(: guarded-result (-> Number Number))
(= (guarded-result $x)
   (let $_ (add-atom &self (result-body $x)) "bad"))
(= (returned-result $role) (guarded-result 4))
!(returned-result 0)
!(collapse (match &self (result-body $x) $x))
''', (0, '(4)\n', '')))
        entries.append(('returned-held-and-duplicate-contracts', '''(: held-result (-> Atom Atom))
(= (held-result $x) $x)
(= (returned-held $role) (held-result (+ 1 2)))
(: guarded-duplicate (-> Number Number))
(= (guarded-duplicate $x) $x)
(= (returned-duplicate $role) (guarded-duplicate 4))
(= (returned-duplicate $role) (guarded-duplicate 4))
!(returned-held 0)
!(returned-duplicate 0)
''', (0, '(+ 1 2)\n4\n4\n', '')))
    return entries


def space_operand_cases(profile):
    """Count producer effects independently of the consumer's result shape."""
    if profile not in ('petta', 'petta-extended', 'prime', 'he-extended'):
        return
    petta = profile.startswith('petta')
    prefix = 'true\n' if petta else '[()]\n[()]\n'
    for op, args in [('add-atom', ' bar'), ('remove-atom', ' foo'),
                     ('get-atoms', ''), ('match', ' foo ok'),
                     ('space-len', ''), ('count-atoms', ''), ('size', ''), ('step!', '')]:
        # Stable PeTTa leaves a call of an extension as data, whose
        # arguments it evaluates as those of any other expression.
        source = f"""!(bind! &s (new-space))
!(add-atom &s foo)
(= (src) (let $_ (add-atom &self ran) &s))
!(let $_ (collapse ({op} (src){args})) done)
!(collapse (match &self ran hit))
"""
        output = 'done\n(hit)\n' if petta else '[done]\n[(hit)]\n'
        yield 'computed-' + op, source, (0, prefix + output, '')


def projected_data_cases(profile):
    # A sequence operation can return an expression which would compute
    # if read again. Consumers must observe the returned data.
    if profile == 'he-extended':
        yield 'constructed-size', """!(size (cons-atom + (1 2)))
!(bind! &st (new-state (cdr-atom (x frozen 1))))
(= (frozen $n) (+ 1 $n))
!(size (get-state &st))
!(get-state &st)
""", (0, '[3]\n[()]\n[2]\n[(frozen 1)]\n', '')
        # Both producers build (+ 1 2). The projection demands Expression
        # while cons-atom leaves the content type open.
        yield 'constructed-state-range', """!(collapse (new-state (cdr-atom (x + 1 2))))
!(collapse (new-state (cons-atom + (1 2))))
""", (0, '[((Error (_new-state 3 (Number)) (BadType (StateMonad Expression) '
          '(StateMonad Number))))]\n[((State 3))]\n', '')
    if profile != 'prime':
        return
    yield 'size-does-not-run-projected-code', """(= (boom) (let $_ (add-atom &self fired) (1 2 3 4)))
!(size (cdr-atom (x boom)))
!(collapse (match &self fired hit))
""", (0, '[1]\n[()]\n', '')
    yield 'projected-size', """(= (boom) (1 2 3 4))
!(size (cdr-atom (x + 1 2)))
!(size (cdr-atom (x empty)))
!(size (cdr-atom (x new-space)))
!(size (cdr-atom (x boom)))
""", (0, '[3]\n[1]\n[1]\n[1]\n', '')
    for op, answer in (
        ('space-len', '(Error (space-len (cdr-atom (x boom))) '
                      'space-len expects a space as its argument)'),
        ('count-atoms', '(count-atoms (cdr-atom (x boom)))'),
        ('step!', '(Error (step! (cdr-atom (x boom))) '
                  'step! expects a space as its first argument)'),
    ):
        source = f"""(= (boom) (let () (add-atom &self fired) &self))
!(collapse ({op} (cdr-atom (x boom))))
!(collapse (match &self fired hit))
"""
        yield 'projected-' + op, source, (0, f'[({answer})]\n[()]\n', '')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cetta', type=Path)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    binary = args.cetta.resolve()
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=False)
    profiles = [('prime', ['--lang', 'prime'], False, False),
                ('petta', ['--lang', 'petta'], True, False),
                ('petta-extended', ['--lang', 'petta', '--profile', 'extended'], True, False),
                ('petta11', ['--lang', 'petta@1.1.c'], True, True),
                ('he', ['--lang', 'he'], False, False),
                ('he-compat', ['--lang', 'he', '--profile', 'he-compat'], False, False),
                ('he-extended', ['--lang', 'he', '--profile', 'extended'], False, False)]
    if not prime_built(binary):
        profiles = [each for each in profiles if each[0] != 'prime']
    rows = []
    for profile, options, petta, modern in profiles:
        entries = [] if profile == 'prime' else cases(petta, modern)
        entries.extend(projected_data_cases(profile))
        entries.extend(space_operand_cases(profile))
        for name, source, expected in entries:
            path = args.out / (profile + '-' + name + '.metta')
            path.write_text(source)
            for machine, reference in [('0', '1'), ('1', '0'), ('1', '1')]:
                env = dict(os.environ, CETTA_PETTA_SEARCH_MACHINE=machine,
                           CETTA_OPEN_EQUATIONS_REFERENCE=reference)
                run = subprocess.run([str(binary), *options, str(path)],
                                     cwd=args.out, env=env, capture_output=True,
                                     text=True, timeout=30)
                actual = (run.returncode, run.stdout, run.stderr)
                row = dict(profile=profile, case=name, machine=machine,
                           reference=reference, correct=actual == expected,
                           rc=run.returncode, stdout=run.stdout, stderr=run.stderr)
                rows.append(row)
                if actual != expected:
                    (args.out / 'observations.json').write_text(json.dumps(rows, indent=2) + '\n')
                    raise AssertionError((profile, name, machine, reference, actual, expected))
    result = dict(binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(), rows=rows)
    (args.out / 'observations.json').write_text(json.dumps(result, indent=2) + '\n')
    print(f'PASS: {len(rows)} projection observations preserve empty-value policy, '
          'repeated replies, effects and versioned live callability')


if __name__ == '__main__':
    main()
