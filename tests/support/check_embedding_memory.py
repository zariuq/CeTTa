#!/usr/bin/env python3
"""Inject native allocation refusal without sharing a damaged test process."""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import subprocess

PETTA_GOALS = ('conditional', 'conditional-query', 'answer-parts')
ACTIONS = (*PETTA_GOALS, 'parse', 'eval', 'run', 'hyperpose', 'parallel', 'equality', 'space', 'query', 'match', 'integer', 'bigint',
           'rational', 'string', 'large-string', 'expression', 'format', 'callback', 'register', 'buffer')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--consumer', type=Path, required=True)
    parser.add_argument('--mode', choices=('once', 'persistent', 'both'), default='both')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--actions', nargs='+', choices=ACTIONS, default=ACTIONS)
    parser.add_argument('--language', choices=('petta', 'he'))
    args = parser.parse_args()
    binary = args.consumer.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    modes = ('once', 'persistent') if args.mode == 'both' else (args.mode,)
    records = []
    for language in ((args.language,) if args.language else ('petta', 'he')):
        for action in args.actions:
            if action in PETTA_GOALS and language != 'petta':
                continue
            command = [str(binary), language, action]
            run = subprocess.run(command + [str(2**64 - 1), 'once'],
                                 capture_output=True, text=True, timeout=60)
            if run.returncode:
                raise AssertionError((language, action, 'positive', run.returncode, run.stdout, run.stderr))
            baseline = json.loads(run.stdout)
            if baseline['failed'] or baseline['status'] != 0:
                raise AssertionError((language, action, 'positive', baseline))
            count = baseline['calls']
            for mode in modes:
                reached = 0
                for index in range(count):
                    # Scheduling can change which worker reuses an arena and
                    # shorten the allocation sequence. Retry only when the
                    # injection never fired. A failed check is always final.
                    attempts = 16 if action in ('hyperpose', 'parallel') else 1
                    for attempt in range(1, attempts + 1):
                        run = subprocess.run(command + [str(index), mode],
                                             capture_output=True, text=True, timeout=60)
                        if run.returncode:
                            name = f'{language}-{action}-{mode}-{index}'
                            (args.output / (name + '.log')).write_text(run.stdout + run.stderr)
                            raise AssertionError((name, run.returncode, run.stdout, run.stderr))
                        observation = json.loads(run.stdout)
                        if observation['failed']:
                            reached += 1
                            break
                        if observation['calls'] > index or attempts == 1:
                            raise AssertionError((language, action, index, mode, observation))
                    records.append(dict(language=language, action=action, index=index, mode=mode,
                                        attempts=attempt, **observation))
                if not reached:
                    raise AssertionError((language, action, mode, 'no allocation refused'))
                print(f'EmbeddingMemory {language} {action} {mode}: {reached}/{count} refusals exercised', flush=True)
    if not records:
        parser.error('no applicable actions')
    receipt = {'consumer_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
               'injections': sum(r['failed'] for r in records),
               'checks': records}
    (args.output / 'results.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(f"EmbeddingMemory total: {receipt['injections']} refusals pass, "
          f"{len(records) - receipt['injections']} allocation indices not reached")


if __name__ == '__main__':
    main()
