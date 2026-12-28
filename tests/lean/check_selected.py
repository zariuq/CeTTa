"""Replay a selected theorem and its dependency closure on independent Lean readers.

The final record must be the requested theorem. Keep every type and parameter
and replace only the last proof by its type. Require a refusal of that record
on every selected route. Both portable processes also replay each other's
evidence for the positive and the negative case.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

from lean_test_support import ROOT, Reader, require

POLICY = 'standard'
STANDARD = {'Classical.choice', 'propext', 'Quot.sound'}


def pair(source, good, bad):
    """Retain one line of lookahead, even for large dependency closures."""
    digest = hashlib.sha256()
    lines = declarations = quotient = 0
    with source.open('rb') as stream, good.open('xb') as original, bad.open('xb') as changed:
        previous = None
        row = {}
        for line in stream:
            digest.update(line)
            original.write(line)
            lines += 1
            if previous is not None:
                changed.write(previous)
            previous = line
            row = json.loads(line)
            if 'quot' in row:
                if row['quot']['kind'] == 'type':
                    quotient += 1
            if {'def', 'thm', 'opaque', 'axiom', 'inductive', 'quot'}.intersection(row):
                declarations += 1
        require(lines > 1 and 'thm' in row, 'expected a final theorem')
        statement = row['thm']
        require(statement['value'] != statement['type'], 'the proposed change would do nothing')
        statement['value'] = statement['type']
        last = json.dumps(row, ensure_ascii=False, separators=(',', ':'))
        changed.write(last.encode() + b'\n')
    # Native and portable admission install the quotient in one step.
    return digest.hexdigest(), lines, declarations, declarations - 3 * quotient, last


def native(args, path, digest, line, count, expected):
    cmd = [args.binary, '--lang', 'lean', '--profile', POLICY, '--explain']
    if args.steps:
        cmd.extend(['--steps', str(args.steps)])
    run = subprocess.run([*cmd, path], cwd=ROOT, timeout=args.timeout, capture_output=True)
    require(run.returncode == expected, ('native', run.returncode, run.stdout[-480:], run.stderr[-160:]))
    record = json.loads(run.stdout)
    require(record['line'] == line and record['checked'] == count - expected, record)
    if expected:
        require(record['verdict'] == 'rejected' and record['attempted'] == args.root, record)
    else:
        require(record['verdict'] == 'accepted' and record['root'] == args.root and
                record['input_sha256'] == digest and record['root_proof_hash'] and
                not record['has_sorryAx'] and not record['has_trustCompiler'] and
                set(record['axioms']) <= STANDARD, record)
    return record


def derived(args, reader, path, line, count, expected):
    reply = reader.check_file(path, timeout=args.timeout, work=args.gslt_work, policy=POLICY)
    require(reply.status == ('refused' if expected else 'accepted') and
            reply.declarations == count - expected and not reply.aside, reply)
    if expected:
        require(reply.line == line and reply.reason == 'NotAdmitted', reply)
    names = [json.loads(name) for name in reply.axioms]
    require(set(names) <= STANDARD, names)
    return dict(verdict=reply.status, asked=reply.asked, computed=reply.computed, axioms=names)


def portable(args, path, last, count, expected):
    runner = ROOT / 'examples/lean_petta_swi/run_lean_petta.sh'
    cmd = [runner, '--runtime', 'both', '--cetta', args.binary, '--policy', POLICY,
           '--budget', str(args.work), path]
    run = subprocess.run(cmd, cwd=ROOT, timeout=args.timeout, capture_output=True)
    verdict = (f'(Refused {count - 1} {json.dumps(last, ensure_ascii=False)})'
               if expected else f'(Verified {count})')
    output = run.stdout.decode().splitlines()
    require(run.returncode == expected and len(output) == 5 and
            output[0] == f'SWI-PeTTa   rc={expected}  {verdict}' and
            output[1] == f'CeTTa-PeTTa rc={expected}  {verdict}' and
            output[3] == f'Cross-replay SWI->CeTTa (rc={expected}): {verdict}' and
            output[4] == f'Cross-replay CeTTa->SWI (rc={expected}): {verdict}',
            ('portable', run.returncode, output[-6:], run.stderr[-180:]))
    return dict(accepted_prefix=count - expected, witnesses=output[2])


def check(args, folder):
    good, bad = folder / 'original.ndjson', folder / 'changed.ndjson'
    digest, lines, count, issued, last = pair(args.input, good, bad)
    report = dict(root=args.root, input_sha256=digest, records=lines, declarations=issued,
                  changed_line=lines)
    sources = (good, bad)
    report['native'] = []
    for status, path in enumerate(sources):
        start = time.monotonic()
        record = native(args, path, digest, lines, issued, status)
        report['native'].append(dict(verdict=record['verdict'], elapsed_s=round(time.monotonic() - start, 3)))
        if not status:
            report.update(proof=record['root_proof_hash'], root_axioms=record['axioms'])
    if args.gslt:
        start = time.monotonic()
        reader = Reader(args.binary, folder)
        report['prepare_s'] = round(time.monotonic() - start, 3)
        results = []
        for status, path in enumerate(sources):
            start = time.monotonic()
            item = derived(args, reader, path, lines, count, status)
            item['elapsed_s'] = round(time.monotonic() - start, 3)
            results.append(item)
        require(results[0]['axioms'] == results[1]['axioms'], results)
        report['gslt'] = results
    if args.petta:
        report['petta'] = [portable(args, path, last, issued, status)
                           for status, path in enumerate(sources)]
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('input', type=Path)
    parser.add_argument('root', help='fully qualified name of the final theorem')
    parser.add_argument('--steps', type=int, help='native work budget for a complete file')
    parser.add_argument('--gslt', action='store_true', help='also compile and run the Transform reader')
    parser.add_argument('--gslt-work', type=int, default=10**12)
    parser.add_argument('--petta', action='store_true', help='also run both PeTTa hosts and cross-replay')
    parser.add_argument('--work', type=int, default=155000)
    parser.add_argument('--timeout', type=float, help='timeout per command, in seconds')
    args = parser.parse_args()
    args.binary = args.binary.resolve(strict=True)
    if any(n is not None and not 0 < n < float('inf')
           for n in (args.steps, args.gslt_work, args.work, args.timeout)):
        parser.error('limits must be positive and finite')
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(args, Path(work)), sort_keys=True))


if __name__ == '__main__':
    main()
