#!/usr/bin/env python3
"""Exercise contracted document outcomes through the actual process boundary."""
import argparse
import contextlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import tempfile
import time


def check_answers_file(binary, root):
    """The answers of a run wait in a file. If it has no room for a part of an answer, the run says so and fails, also
    where there is room again for what follows."""
    if not hasattr(resource, 'prlimit') or not Path('/proc/self/fd').exists():
        return
    source, room = root / 'long-answer.metta', 100000
    source.write_text('!(range-atom 0 300000)\n')

    def little_room():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (room, resource.RLIM_INFINITY))

    def waiting():
        """The size of the largest file that the run has open in its folder for temporary files."""
        sizes = [0]
        for descriptor in files.iterdir():
            with contextlib.suppress(OSError):
                if os.readlink(descriptor).startswith(str(root)):
                    sizes.append(descriptor.stat().st_size)
        return max(sizes)

    run = subprocess.Popen([str(binary), '--lang', 'he', str(source)], env=dict(os.environ, TMPDIR=str(root)),
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, preexec_fn=little_room)
    files, end = Path(f'/proc/{run.pid}/fd'), time.monotonic() + 30
    with contextlib.suppress(OSError):
        while run.poll() is None and waiting() < room and time.monotonic() < end:
            pass
        resource.prlimit(run.pid, resource.RLIMIT_FSIZE, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    answers, message = run.communicate(timeout=30)
    assert run.returncode == 1 and b'output spool' in message, (run.returncode, len(answers), message)


def answers_shown_hidden_counted(binary, root, name, program, *language):
    source = root / f'{name}.metta'
    source.write_text(program)
    runs = [subprocess.run([str(binary), '--lang', *language, *option, str(source)], stdin=subprocess.DEVNULL,
                           capture_output=True, text=True, timeout=30)
            for option in ([], ['--no-results'], ['--count-only'])]
    return [(run.returncode, run.stdout, run.stderr) for run in runs]


def check_uncaught_errors(binary, root):
    """An uncaught error is no answer: its text stands on stderr, and the status is the same, whether the answers are
    shown, hidden or counted. An error that has been caught is an answer like any other."""
    def ways(name, program):
        return answers_shown_hidden_counted(binary, root, name, program, 'petta')

    function = '(= (bad) (+ 1 a))\n!(+ 40 2)\n'
    for name, program, error in (('missing-file', '!(import! &self "no/such/file")\n', 'existence_error source_sink'),
                                 ('own-error', function + '!(superpose (1 (bad) 3))\n', 'type_error evaluable')):
        shown, hidden, counted = ways(name, program)
        assert shown == hidden == counted, (shown, hidden, counted)
        assert shown[:2] == (2, '') and shown[2].startswith(f'error: uncaught PeTTa error: (Error ({error} '), shown
    shown, hidden, counted = ways('caught', function + '!(catch (bad))\n')
    assert shown[0] == 0 and shown[1].startswith('42\n(Error (type_error evaluable ') and not shown[2], shown
    assert hidden == (0, '', '') and counted == (0, '42\n1\n', ''), (hidden, counted)


def check_error_answers(binary, root):
    """An Error answer ends a run of these languages. Whoever hides or counts the answers is told so if the program
    goes on behind it."""
    told = 'warning: an Error answer ended the run; the rest of the program was not run\n'
    three, error = '!(+ 1 2)\n', '!(+ 1 "a")\n'
    answer = '[(Error (+ 1 "a") (BadArgType 2 Number String))]\n'

    def check(name, program, answers, counts, message, *language):
        ways = answers_shown_hidden_counted(binary, root, name, program, *language)
        assert ways == [(0, answers, ''), (0, '', message), (0, counts, message)], (name, language, ways)

    for language in ('he', 'relay', 'mm2'):
        check('error-first', three + error + three, '[3]\n' + answer, '3\n1\n', told, language)
        check('error-last', three + error + '; the end\n', '[3]\n' + answer, '3\n1\n', '', language)
        check('no-error', three, '[3]\n', '3\n', '', language)
    check('error-before-unreadable-text', three + error + '(open\n', '[3]\n' + answer, '3\n1\n', told, 'he')
    typed = '!(pragma! type-check auto)\n(: Nat Type)\n(: f (-> Nat Nat))\n(= (f $x) (f "a"))\n'
    refused = '[()]\n[(Error (f "a") (BadArgType 1 Nat String))]\n'
    for name, rest, message in (('refused-form', '', ''), ('refused-form-first', three, told),
                                ('refused-form-before-unreadable-text', '(open\n', told)):
        check(name, typed + rest, refused, '1\n1\n', message, 'he', '--profile', 'he-dtt')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('binary', type=Path)
    parser.add_argument('--artifacts', type=Path, default=Path('runtime'))
    parser.add_argument('--lib-prolog', action='store_true')
    args = parser.parse_args()
    binary = args.binary.resolve()
    args.artifacts.mkdir(parents=True, exist_ok=True)
    root = Path(tempfile.mkdtemp(prefix='run-cli.', dir=args.artifacts)).resolve()
    cases = [
        ('empty', '', 'petta', 0, 0, 0),
        ('error-shaped-data', '!(Error raw-data context)\n!(+ 40 2)\n', 'petta', 0, 2, 0),
        ('unknown-data', '!(unknown-call 1)\n', 'petta', 0, 1, 0),
        ('no-answers', '!(superpose ())\n', 'petta', 0, 1, 0),
        ('caught', '!(catch (/ 1 0))\n!(+ 40 2)\n', 'petta', 0, 2, 0),
        ('escaped', '!(/ 1 0)\n!(+ 40 2)\n', 'petta', 2, 2, 1),
        ('failed-test', '!(test 1 2)\n!(+ 40 2)\n', 'petta', 1, 2, 0),
        ('passed-test', '!(test 1 1)\n!(+ 40 2)\n', 'petta', 0, 2, 0),
        ('he-failed-test', '!(assertEqual 1 2)\n', 'he', 1, 1, 0),
        ('he-passed-test', '!(assertEqual 1 1)\n', 'he', 0, 1, 0),
    ]
    if args.lib_prolog:
        cases += [
            ('caught-prolog', '!(catch (callPredicate (Predicate (throw boom))))\n!(+ 40 2)\n', 'petta', 0, 2, 0),
            ('escaped-prolog', '!(callPredicate (Predicate (throw boom)))\n!(+ 40 2)\n', 'petta', 2, 2, 1),
        ]
    else:
        # A call to an absent provider remains data, not a raised exception.
        cases += [('unknown-provider', '!(callPredicate (Predicate (throw boom)))\n!(+ 40 2)\n', 'petta', 0, 2, 0)]
    check_answers_file(binary, root)
    check_uncaught_errors(binary, root)
    check_error_answers(binary, root)
    for route in ('0', '1'):
        env = dict(os.environ, CETTA_OPEN_EQUATIONS_REFERENCE=route)
        for name, text, language, status, declared, faults in cases:
            source = root / f'{name}-{route}.metta'
            source.write_text(text)
            report = source.with_suffix('.json')
            command = [str(binary), '--lang', language, '--run-contract', '--run-report', str(report), str(source)]
            result = subprocess.run(command, env=env, capture_output=True, text=True, timeout=30)
            (source.with_suffix('.stdout')).write_text(result.stdout)
            (source.with_suffix('.stderr')).write_text(result.stderr)
            document = json.loads(report.read_text())
            assert result.returncode == status, (name, route, result.returncode, result.stderr)
            assert document['contract_exit'] == status, (name, document)
            assert document['queries_declared'] == declared
            assert sum(q['faults'] for q in document['queries']) == faults
            if status == 0:
                assert all(q['observation_complete'] and q['finalization_ready'] and q['framing_ok'] for q in document['queries'])
            if name == 'failed-test':
                assert document['queries_unsettled'] == 1 and document['queries'][0]['tests'] == 1
            if name == 'no-answers':
                assert document['queries'][0]['answers'] == 0
            if name.startswith('escaped'):
                assert document['queries_unsettled'] == 1
            assert document['report_publication_acknowledged'] is False
        for language in ('he','petta'):
            source=root/f'fuel-{language}-{route}.metta'
            source.write_text('(= (loop) (loop))\n!(loop)\n!(+ 40 2)\n')
            report=source.with_suffix('.json')
            r=subprocess.run([str(binary),'--lang',language,'--fuel','100','--run-contract','--run-report',str(report),str(source)],
                             env=env,capture_output=True,text=True,timeout=30)
            d=json.loads(report.read_text())
            assert r.returncode==1 and d['queries_declared']==2 and d['queries_unsettled']==1,(language,r.stderr,d)
            assert not d['queries'][0]['observation_complete'] and sum(q['faults'] for q in d['queries'])==0
        # Construct deeply nested data through tail calls: the type service
        # reads it within its stack budget however deep it is, inferring and
        # guarding alike.
        for mode in ('inference', 'guard'):
            operation = '(get-type $v)' if mode == 'inference' else '(deep-same $v $v)'
            for depth in (128, 50000):
                source = root / f'type-stack-{mode}-{depth}-{route}.metta'
                source.write_text(
                    '(: deep-type (-> Number Number))\n'
                    '(: deep-same (-> $t $t Bool))\n'
                    '(= (deep-same $x $y) True)\n'
                    '(= (nest $n $v) (if (== $n 0) $v '
                    '(nest (- $n 1) (cons-atom deep-type ($v)))))\n'
                    f'(= (deep-use $v) (progn (println! before-type) {operation}))\n'
                    f'!(let $v (nest {depth} 1) (deep-use $v))\n'
                    '!(+ 40 2)\n')
                report = source.with_suffix('.json')
                r = subprocess.run(
                    [str(binary), '--lang', 'petta', '--run-contract',
                     '--run-report', str(report), str(source)],
                    env=env, capture_output=True, text=True, timeout=30)
                d = json.loads(report.read_text())
                assert r.returncode == 0 and d['contract_exit'] == 0, (mode, depth, route, r.stderr, d)
                answer = 'Number' if mode == 'inference' else 'true'
                assert r.stdout.splitlines() == ['before-type', answer, '42'], (mode, depth, route, r.stdout)
                assert d['queries_unsettled'] == 0 and d['diagnostics'] == []
        if args.lib_prolog:
            source=root/f'halt-{route}.metta';source.write_text('!(callPredicate (Predicate (halt 0)))\n!(+ 40 2)\n')
            report=source.with_suffix('.json')
            r=subprocess.run([str(binary),'--lang','petta','--run-contract','--run-report',str(report),str(source)],
                             env=env,capture_output=True,text=True,timeout=30)
            d=json.loads(report.read_text())
            assert r.returncode==1 and d['queries_declared']==2 and d['queries_unsettled']==2 and not d['document_framing_ok'],(r.stderr,d)
        source=root/f'workers-{route}.metta'
        source.write_text('!(collapse (hyperpose ((test 1 1) (test 2 2))))\n')
        report=source.with_suffix('.json')
        r=subprocess.run([str(binary),'--lang','petta','--num-threads','4','--run-contract','--run-report',str(report),str(source)],
                         env=env,capture_output=True,text=True,timeout=30)
        d=json.loads(report.read_text())
        assert r.returncode==0 and d['queries'][0]['tests']==2,(r.stdout,r.stderr,d)
        # The ordinary HE exit policy is preserved even when its JSON view
        # exposes an unsuccessful stricter contract.
        source = root / f'he-failed-test-{route}.metta'
        report = root / f'he-default-{route}.json'
        r = subprocess.run([str(binary), '--lang', 'he', '--run-report', str(report), str(source)],
                           env=env, capture_output=True, text=True, timeout=30)
        assert r.returncode == 0 and json.loads(report.read_text())['contract_exit'] == 1
        source = root / f'passed-test-{route}.metta'
        if Path('/dev/full').exists():
            with open('/dev/full', 'w') as sink:
                r = subprocess.run([str(binary), '--lang', 'petta', '--run-contract', str(source)],
                                   env=env, stdout=sink, stderr=subprocess.PIPE, timeout=30)
                assert r.returncode != 0
            r = subprocess.run([str(binary), '--lang', 'petta', '--run-report', '/dev/full', str(source)],
                               env=env, capture_output=True, timeout=30)
            assert r.returncode == 1 and b'publish run report' in r.stderr
        first = root / f'multi-first-{route}.metta'
        second = root / f'multi-second-{route}.metta'
        first.write_text('!(/ 1 0)\n')
        second.write_text('!(+ 40 2)\n!(+ 40 3)\n')
        report = root / f'multi-{route}.json'
        r = subprocess.run([str(binary), '--lang', 'petta', '--run-contract', '--run-report', str(report), str(first), str(second)],
                           env=env, capture_output=True, text=True, timeout=30)
        d = json.loads(report.read_text())
        assert r.returncode == 2 and d['queries_declared'] == 3 and d['queries_unsettled'] == 2
    print('PASS: CLI contracts account for queries, native verdicts, deep data typed within the stack budget, handled/escaped faults and output/publication failure on both routes')


if __name__ == '__main__':
    main()
