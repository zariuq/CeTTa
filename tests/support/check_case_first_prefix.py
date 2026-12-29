#!/usr/bin/env python3
"""Check the source-fuel boundary of case and Boolean match observations."""
import argparse
import os
from pathlib import Path
import re
import subprocess


def joint_observations(binary, env):
    # Compare each dialect with the observation it defines. In PeTTa
    # "once" may export a particular substitution to a following let,
    # even if neither branch uses it. "collapse" hides the substitution.
    fixture = Path(__file__).with_name('joint_presence.metta')
    bits = 'false true false true true false false true true false false'.split()
    tail = ['((pair a a) (pair a b) (pair b a) (pair b b))',
            '(found (hit hit hit hit))', '(body (hit hit hit hit) yes)']
    pe = [*bits, *tail]
    he = [f'[{a}]' for a in [*(a.title() for a in bits), *tail]]
    count = 0
    for flags in [('petta',), ('he',), ('he', '--profile', 'he-compat'),
                  ('he', '--profile', 'he-dtt')]:
        for reference in ['0', '1']:
            actual = subprocess.run([binary, '--lang', *flags, fixture], capture_output=True,
                                    timeout=30, text=True,
                                    env=dict(env, CETTA_NATIVE_QUERY_REFERENCE=reference))
            expected = pe if flags[0] == 'petta' else he
            assert actual.returncode == 0 and not actual.stderr and (
                actual.stdout.splitlines() == expected), (flags, reference, actual)
            count += len(expected)
    pattern = '(, (item $u $v) (item $u $w))'
    read = f'(match &self {pattern} hit)'
    case = f'(case (once {read}) ((Empty missing) ($a yes)))'
    for form, suffix, folds in [
            (case, 'k a a yes', 0),
            (f'(== () (collapse {read}))', '$V0 $V1 $V2 false', 1),
            (f'(== () (collapse (once {read})))', '$V0 $V1 $V2 false', 1),
            (f'(== 0 (size-atom (collapse {read})))', '$V0 $V1 $V2 false', 1)]:
        source = f'(item k a)\n(item k b)\n!(let $r {form} (body $u $v $w $r))'
        for ref in ['0', '1']:
            actual = subprocess.run([binary, '--lang', 'petta', '-e', source], text=True,
                                    capture_output=True, timeout=30, env=dict(
                                        env, CETTA_NATIVE_QUERY_REFERENCE=ref,
                                        CETTA_PETTA_MACHINE_STATS='1'))
            assert actual.returncode == 0 and actual.stdout == f'(body {suffix})\n', (form, actual)
            seen = re.findall(r'\bmatch_existence_observer_folds=(\d+)\b', actual.stderr)
            assert seen == [str(folds if ref == '0' else 0)], (form, ref, seen)
            count += 1
    print(f'PASS: {count} joint presence and escaping-value observations')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cetta', type=Path)
    binary = parser.parse_args().cetta.resolve()
    query = '!(case (once (match &self (missing 7) 11)) ((Empty absent) ($v present)))'
    env = {key: value for key, value in os.environ.items() if not key.startswith('CETTA_')}
    joint_observations(binary, env)
    # Each expression is checked at both sides of its source cost. Below
    # the cut, the Boolean observer cannot turn suspension into an answer.
    pair = '(, (key $x) (key $x))'
    examples = [
        ('case', query, b'absent\n', 8),
        ('equality', '!(== () (collapse (once (match &self (key m) hit))))', b'true\n', 10),
        ('present', '(key a)\n!(== () (collapse (once (match &self (key a) hit))))', b'false\n', 14),
        ('joint', f'(key a)\n!(== () (collapse (match &self {pair} hit)))', b'false\n', 15),
        ('joint-case', f'(key a)\n!(case (once (match &self {pair} hit)) ((Empty no) ($a yes)))',
         b'yes\n', 14),
        ('joint-count', f'(key a)\n!(== (size-atom (collapse (match &self {pair} hit))) 0)',
         b'false\n', 15),
    ]
    checks = 0
    for name, source, answer, needed in examples:
        for fuel in [None, *range(1, needed + 3), 32, 1024]:
            observations = []
            for fusion in ['0', '1']:
                command = [str(binary), '--lang', 'petta']
                if fuel is not None:
                    command += ['--fuel', str(fuel)]
                result = subprocess.run(command + ['-e', source], capture_output=True,
                                        timeout=30, env=dict(env, CETTA_PETTA_MATCH_EXISTENCE_FUSION=fusion))
                if fuel is not None and fuel < needed:
                    assert result.returncode != 0 and not result.stdout, (name, fuel, fusion, result)
                else:
                    assert result.returncode == 0 and result.stdout == answer and not result.stderr, (
                        name, fuel, fusion, result)
                observations.append((result.returncode, result.stdout, result.stderr))
                checks += 1
            assert observations[0] == observations[1], (name, fuel, observations)
    print(f'PASS: {checks} match existence prefixes preserve incomplete and published outcomes')


if __name__ == '__main__':
    main()
