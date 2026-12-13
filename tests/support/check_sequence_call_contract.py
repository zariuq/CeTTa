#!/usr/bin/env python3
"""Observe projection semantics across call preparation and execution routes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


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
!(add-atom &self (unrelated atom))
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


def cases(profile, petta, modern):
    wrap = (lambda value: value + '\n') if petta else (lambda value: '[' + value + ']\n')
    entries = []
    for operation in ('car-atom', 'cdr-atom'):
        for value in ('()', '5'):
            source = f'!({operation} {value})\n'
            if not petta and value == '5':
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


def space_operand_cases(petta):
    """The producer runs once, even if handle classification precedes access."""
    output = 'true\ndone\n(hit)\n' if petta else '[()]\n[()]\n[done]\n[(hit)]\n'
    for op, args in [('add-atom', ' bar'), ('remove-atom', ' foo'),
                     ('get-atoms', ''), ('match', ' foo ok'),
                     ('space-len', ''), ('count-atoms', ''), ('size', ''), ('step!', '')]:
        source = f"""!(bind! &s (new-space))
!(add-atom &s foo)
(= (src) (let $_ (add-atom &self ran) &s))
!(let $_ (collapse ({op} (src){args})) done)
!(collapse (match &self ran hit))
"""
        yield 'computed-' + op, source, (0, output, '')


def prime_cases():
    yield 'size-of-projected-code', """(= (boom) (let $_ (add-atom &self fired) (1 2 3 4)))
!(size (cdr-atom (x boom)))
!(collapse (match &self fired hit))
""", (0, '[1]\n[()]\n', '')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cetta', type=Path)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--prime', action='store_true')
    args = parser.parse_args()
    binary = args.cetta.resolve()
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=False)
    profiles = [('petta', ['--lang', 'petta'], True, False),
                ('petta-extended', ['--lang', 'petta', '--profile', 'extended'], True, False),
                ('petta11c', ['--lang', 'petta@1.1.c'], True, True),
                ('he', ['--lang', 'he'], False, False),
                ('he-compat', ['--lang', 'he', '--profile', 'he-compat'], False, False),
                ('he-extended', ['--lang', 'he', '--profile', 'extended'], False, False)]
    profiles.append(('he-dtt', ['--lang', 'he', '--profile', 'he-dtt'], False, False))
    if args.prime:
        profiles.append(('prime', ['--lang', 'prime'], False, False))
    atoms = []
    for profile, options, petta, modern in profiles:
        entries = list(prime_cases()) if profile == 'prime' else cases(profile, petta, modern)
        entries.extend(space_operand_cases(petta))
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
                atom = dict(profile=profile, case=name, machine=machine,
                           reference=reference, correct=actual == expected,
                           rc=run.returncode, stdout=run.stdout, stderr=run.stderr)
                atoms.append(atom)
                if actual != expected:
                    (args.out / 'observations.json').write_text(json.dumps(atoms, indent=2) + '\n')
                    raise AssertionError((profile, name, machine, reference, actual, expected))
    result = dict(binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(), atoms=atoms)
    (args.out / 'observations.json').write_text(json.dumps(result, indent=2) + '\n')
    print(f'PASS: {len(atoms)} projection observations preserve empty-value policy, '
          'repeated replies, effects and versioned live callability')


if __name__ == '__main__':
    main()
