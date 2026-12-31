#!/usr/bin/env python3
"""Check translation after new MeTTa and foreign definitions, also in transactions."""
import argparse
import os
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cetta', type=Path)
    parser.add_argument('--lib-prolog', type=int, choices=(0, 1), required=True)
    args = parser.parse_args()
    binary = args.cetta.resolve()
    fixtures = Path(__file__).resolve().parents[1] / 'petta/language_versions'
    profiles = [(['--lang', 'petta'], False),
                (['--lang', 'petta@1.1.c'], True)]
    observations = 0
    for options, modern in profiles:
        expected = {
            # Every version calls a definition once it is present.
            'late_definition': '(later 41)\ntrue\n42\n42\n',
            # A foreign import makes succ a call wherever it is reached,
            # also in a caller translated before it (P-DEF-4), in either
            # version, as stable-fixed answers.
            'late_foreign': ('(succ 41)\ntrue\n42\n42\n' if args.lib_prolog else
                             '(succ 41)\n(import_prolog_function succ)\n(succ 41)\n(succ 41)\n'),
        }
        for machine in ('0', '1'):
            environment = dict(os.environ, CETTA_PETTA_SEARCH_MACHINE=machine)
            for case, stdout in expected.items():
                run = subprocess.run([str(binary), *options,
                                      str(fixtures / (case + '.metta'))],
                                     env=environment, capture_output=True,
                                     text=True, timeout=30)
                actual = (run.returncode, run.stdout, run.stderr)
                if actual != (0, stdout, ''):
                    raise AssertionError((options, machine, case, actual, stdout))
                observations += 1
    # Code in a transaction calls what the transaction defines: from a module's
    # function, and at every depth beside another branch.
    for name in ('transaction_defines_for_a_module', 'transaction_in_a_branch'):
        program = fixtures.parent / (name + '.metta')
        stdout = program.with_suffix('.expected').read_text()
        for machine in ('0', '1'):
            for steps in ({}, {'CETTA_TRANSACTION_STEPS': '1'}):
                environment = dict(os.environ, CETTA_PETTA_SEARCH_MACHINE=machine, **steps)
                run = subprocess.run([str(binary), '--lang', 'petta', str(program)],
                                     env=environment, capture_output=True, text=True, timeout=30)
                actual = (run.returncode, run.stdout, run.stderr)
                if actual != (0, stdout, ''):
                    raise AssertionError((machine, steps, name, actual, stdout))
                observations += 1
    print(f'PASS: {observations} translation observations preserve the default '
          'and call late MeTTa definitions and foreign imports once present')


if __name__ == '__main__':
    main()
