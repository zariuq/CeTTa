"""Arena scoring controls for the portable Lean checker."""
from contextlib import redirect_stdout
from io import StringIO
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import check_lean_kernel as kernel


class RecursiveGuards(unittest.TestCase):
    def test_accumulator_moves_but_counter_stays(self):
        stuck = '(= (loop $n $x) (if (== $n 0) $x (let $y (next $x) (loop $n $y))))'
        self.assertEqual(kernel.recursion_issues(stuck), [1])
        self.assertEqual(kernel.recursion_issues(stuck.replace('(loop $n $y)', '(loop (- $n 1) $y)')), [])
        self.assertEqual(kernel.recursion_issues(stuck.replace('(== $n 0)', '(== $n $x)')), [])

    def test_two_variable_guard(self):
        stuck = '(= (more $n $m) (if (< $m $n) (let $v (more $n $m) (next $v)) Done))'
        self.assertEqual(kernel.recursion_issues(stuck), [1])
        self.assertEqual(kernel.recursion_issues(stuck.replace('(more $n $m) (next', '(more $n (+ $m 1)) (next')), [])


class ProcessBoundary(unittest.TestCase):
    def test_wrapper_zero_count(self):
        runner = kernel.ROOT / 'examples/lean_petta_swi/run_lean_petta.sh'
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            source, verdict = folder / 'export.ndjson', folder / 'reply'
            header = b'{"meta":{"format":{"version":"3.1.0"}}}'
            for data, line, expected in (
                (header, '(Verified 0)', 0),
                (header + b'\n', '(Verified 0)', 0),
                (header + b'\n{}', '(Verified 0)', 2),
                (header + b'\n\n', '(Verified 0)', 2),
                (b'', '(Verified 0)', 2),
                (b'\n', '(Verified 0)', 2),
                (header, '(Verified 0 (Assuming (("bad"))))', 2),
            ):
                source.write_bytes(data)
                verdict.write_text(f"#!/bin/sh\necho '{line}'\n")
                verdict.chmod(0o700)
                result = subprocess.run(['sh', runner, '--runtime', 'cetta', '--cetta', verdict, source],
                                        capture_output=True)
                self.assertEqual(result.returncode, expected, (data, line, result))


    def test_all_three_hosts_replay_each_other(self):
        runner = kernel.ROOT / 'examples/lean_petta_swi/run_lean_petta.sh'
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work) / 'runtime inputs'
            folder.mkdir()
            source = folder / 'export.ndjson'
            source.write_text('{}\n')
            log = folder / 'replays'
            # Give each finder a distinct stream. The receiving checker
            # records its actual input, independently of the printed labels.
            program = r'''#!/bin/sh
set -eu
dir=$(dirname "$0")
case "$1" in
    --silent) host=swi; text=$(cat "$2") ;;
    --lang)
        case "$2" in
            petta) host=cetta; text=$5 ;;
            prolog)
                [ "$3" = --profile ] && [ "$4" = swi ] || exit 5
                [ "$5" = "$dir/src/main.pl" ] && [ "$6" = -- ] || exit 5
                [ "$7" = --silent ] || exit 5
                host=prolog; text=$(cat "$8") ;;
            *) exit 5 ;;
        esac ;;
    *) exit 5 ;;
esac
case "$text" in
    *search:main-with*) echo "$host" ;;
    *stream-check:main-with*)
        writer=$(cat)
        echo "$writer->$host" >> "$dir/replays"
        if [ -f "$dir/fault" ] && [ "$host" = prolog ] && [ "$writer" = swi ]; then
            echo '(Refused 1 End)'
            exit 1
        fi ;;
    *check:main-with*) ;;
    *) exit 5 ;;
esac
echo '(Verified 2)'
'''
            for exe in (folder / 'run.sh', folder / 'cetta'):
                exe.write_text(program)
                exe.chmod(0o700)

            def run(mode, *options):
                return subprocess.run(['sh', runner, '--runtime', mode,
                                       '--petta-dir', folder, '--cetta', folder / 'cetta',
                                       *options, source], capture_output=True, text=True)

            hosts = ('swi', 'cetta', 'prolog')
            pairs = [f'{a}->{b}' for a in hosts for b in hosts if a != b]
            result = run('all')
            self.assertEqual(result.returncode, 0, result)
            self.assertEqual(result.stdout.count('Cross-replay '), 6)
            self.assertCountEqual(log.read_text().splitlines(), pairs)
            (folder / 'fault').touch()
            mismatch = run('all')
            self.assertEqual(mismatch.returncode, 2, mismatch)
            self.assertIn('CROSS-REPLAY MISMATCH', mismatch.stderr)
            self.assertCountEqual(log.read_text().splitlines(), pairs * 2)
            saved = run('all', '--witnesses', log)
            self.assertEqual(saved.returncode, 0, saved)
            self.assertEqual(saved.stdout.count('(Verified 2)'), 3)
            self.assertNotIn('Cross-replay ', saved.stdout)
            single = run('cetta-prolog', '--witnesses', log)
            self.assertEqual(single.returncode, 0, single)
            self.assertEqual(single.stdout, '(Verified 2)\n')

    def test_refusal_needs_two_matching_replays(self):
        runner = kernel.ROOT / 'examples/lean_petta_swi/run_lean_petta.sh'
        # Both finders always agree. Vary only the answer of the reader.
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            source, cetta = folder / 'export.ndjson', folder / 'cetta'
            source.write_text('{}\n')
            for answer, rc, expected in (
                ('(Invalid 1 End)', 1, 1),
                ('(Invalid 0 End)', 1, 2),
                ('(Unproved 1 "thm" ("a"))', 2, 2),
                ('(Verified 2)', 0, 2),
                ('(Invalid 1 End)', 0, 2),
                ('(Invalid 1 End)\n(Invalid 1 End)', 1, 2),
            ):
                for target in ('swi', 'cetta'):
                    for host in ('swi', 'cetta'):
                        exe = folder / 'run.sh' if host == 'swi' else cetta
                        command = 'cat "$2"' if host == 'swi' else 'echo "$*"'
                        replay, code = ((answer, rc) if host == target else ('(Invalid 1 End)', 1))
                        exe.write_text(
                            f"#!/bin/sh\nif {command} | grep -q 'check:main'; then\n"
                            f"  echo '{replay}'\n  exit {code}\nfi\n"
                            "echo '(proof)'\necho '(Invalid 1 End)'\nexit 1\n")
                        exe.chmod(0o700)
                    result = subprocess.run(
                        ['sh', runner, '--runtime', 'both', '--petta-dir', folder, '--cetta', cetta, source],
                        capture_output=True)
                    self.assertEqual(result.returncode, expected, (target, answer, rc, result))
                    self.assertEqual(result.stdout.count(b'Cross-replay '), 2, result)

    def test_reader_owns_the_policy(self):
        runner = kernel.ROOT / 'examples/lean_petta_swi/run_lean_petta.sh'
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            source, cetta = folder / 'export.ndjson', folder / 'cetta'
            source.write_text('{}\n')
            def both(*options):
                return subprocess.run(['sh', runner, '--runtime', 'both', '--petta-dir', folder,
                                       '--cetta', cetta, *options, source],
                                      capture_output=True, text=True)
            for host in ('swi', 'cetta'):
                exe = folder / 'run.sh' if host == 'swi' else cetta
                command = 'cat "$2"' if host == 'swi' else 'echo "$*"'
                exe.write_text(
                    '#!/bin/sh\n'
                    f"if {command} | grep -q 'main-with \"sealed\"'; then\n"
                    f"  {command} | grep -q 'search:main-with' && echo '(proof)'\n"
                    "  echo '(Declined 1 (AxiomPolicy (\"P\")))'\n  exit 2\nfi\n"
                    "echo '(Verified 2 (Assuming ((\"P\"))))'\n")
                exe.chmod(0o700)
            result = both('--policy', 'sealed')
            self.assertEqual(result.returncode, 2, result)
            self.assertEqual(result.stdout.count('Cross-replay '), 2, result)
            self.assertEqual(result.stdout.count('(Declined 1 (AxiomPolicy ("P")))'), 4, result)
            self.assertNotIn('MISMATCH', result.stderr)
            # Even two agreeing workers cannot return extra assumptions
            # to a client that requested only the standard library.
            self.assertEqual(both('--policy', 'standard').returncode, 2)
            for invalid in [('--policy', 'other'), ('--policy', 'sealed', '--policy', 'open'),
                            ('--policy', ''), ('--budget', '00')]:
                stopped = both(*invalid)
                self.assertEqual(stopped.returncode, 2)
                self.assertFalse(stopped.stdout)

    def test_opaque_mode_is_selected_by_the_caller(self):
        runner = kernel.ROOT / 'examples/lean_petta_swi/run_lean_petta.sh'
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            source, proof, cetta = folder / 'export.ndjson', folder / 'witnesses', folder / 'cetta'
            source.write_text('{}\n')
            proof.write_text('(proof)\n')
            for host in ('swi', 'cetta'):
                exe = folder / 'run.sh' if host == 'swi' else cetta
                command = 'cat "$2"' if host == 'swi' else 'echo "$*"'
                exe.write_text(
                    '#!/bin/sh\n'
                    f"if {command} | grep -qF '(OpaqueByDeclaration \"standard\")'; then\n"
                    f"  {command} | grep -q 'search:main-with' && echo '(proof)'\n"
                    "  echo '(Refused 1 End)'\n  exit 1\nfi\n"
                    "echo '(Unproved 1 \"thm\" (\"claim\"))'\nexit 2\n")
                exe.chmod(0o700)

            def run(*options):
                return subprocess.run(['sh', runner, '--runtime', 'both', '--petta-dir', folder,
                                       '--cetta', cetta, '--policy', 'standard', *options, source],
                                      capture_output=True, text=True)

            default = run()
            self.assertEqual(default.returncode, 2)
            self.assertEqual(default.stdout.count('(Unproved '), 2)
            explicit = run('--opaque-by-declaration')
            self.assertEqual(explicit.returncode, 1, explicit)
            self.assertEqual(explicit.stdout.count('(Refused 1 End)'), 4)
            self.assertEqual(explicit.stdout.count('Cross-replay '), 2)
            saved = run('--opaque-by-declaration', '--witnesses', proof)
            self.assertEqual(saved.returncode, 1, saved)
            self.assertEqual(saved.stdout.count('(Refused 1 End)'), 2)
            repeated = run('--opaque-by-declaration', '--opaque-by-declaration')
            self.assertEqual(repeated.returncode, 2)
            self.assertFalse(repeated.stdout)

    def test_release_is_an_explicit_conversion_choice(self):
        runner = kernel.ROOT / 'examples/lean_petta_swi/run_lean_petta.sh'
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            source, cetta = folder / 'export.ndjson', folder / 'cetta'
            source.write_text('{}\n')
            for host in ('swi', 'cetta'):
                exe = folder / 'run.sh' if host == 'swi' else cetta
                command = 'cat "$2"' if host == 'swi' else 'echo "$*"'
                exe.write_text(
                    '#!/bin/sh\n'
                    f"if {command} | grep -qF '(ByRelease (OpaqueByDeclaration \"sealed\"))'; then\n"
                    f"  {command} | grep -q 'search:main-with' && echo '(proof)'\n"
                    "  echo '(Declined 2 (Conversion ProofMajor))'\n  exit 2\nfi\n"
                    "echo '(Verified 3)'\n")
                exe.chmod(0o700)

            def run(*options):
                return subprocess.run(['sh', runner, '--runtime', 'both', '--petta-dir', folder,
                                       '--cetta', cetta, '--policy', 'sealed', '--opaque-by-declaration',
                                       *options, source], capture_output=True, text=True)

            default = run()
            self.assertEqual(default.returncode, 0)
            self.assertEqual(default.stdout, run('--conversion', 'derivable').stdout)
            result = run('--conversion', 'release')
            self.assertEqual(result.returncode, 2, result)
            self.assertEqual(result.stdout.count('Cross-replay '), 2)
            self.assertEqual(result.stdout.count('(Declined 2 (Conversion ProofMajor))'), 4)
            self.assertFalse(result.stderr)
            for args in [('--conversion', 'other'), ('--conversion', 'release', '--conversion', 'derivable')]:
                stopped = run(*args)
                self.assertEqual(stopped.returncode, 2)
                self.assertFalse(stopped.stdout)

    def test_selected_theorem_uses_standard_policy(self):
        # A proof with no axioms would pass under either policy. Inspect
        # the policy of the call even on that path.
        with patch.object(sys, 'path', [str(kernel.ROOT / 'tests/lean'), *sys.path]):
            import check_selected
        args = SimpleNamespace(binary=Path('cetta'), work=123, timeout=None)
        reply = b'\n'.join((b'SWI-PeTTa   rc=0  (Verified 1)',
                            b'CeTTa-PeTTa rc=0  (Verified 1)',
                            b'Witness stream: BYTE-EXACT MATCH (1 lines)',
                            b'Cross-replay SWI->CeTTa (rc=0): (Verified 1)',
                            b'Cross-replay CeTTa->SWI (rc=0): (Verified 1)'))
        with patch.object(subprocess, 'run', return_value=subprocess.CompletedProcess([], 0, reply, b'')) as run:
            check_selected.portable(args, Path('proof.ndjson'), '', 1, 0)
        cmd = run.call_args.args[0]
        self.assertEqual(cmd.count('--policy'), 1)
        self.assertEqual(cmd[cmd.index('--policy') + 1], 'standard')

    def test_child_diagnostic(self):
        helper = kernel.ROOT / 'examples/lean_petta_swi/proof_process.sh'
        body = r"""
            set -eu
            WORKDIR=$1
            . "$2"
            run_proof_engine sh -c 'echo "(Verified 8)"; echo "$1" >&2; exit "$2"' sh "$3" "$4"
        """
        with tempfile.TemporaryDirectory() as work:
            for diagnostic, status, expected in (
                ('ERROR: Received fatal signal 11 (segv)', 0, 3),
                ('[FATAL ERROR: allocation failed]', 1, 3),
                ('Warning: slow', 0, 0), ('Warning: slow', 1, 1),
                ('', 2, 2),
            ):
                proc = subprocess.run(['sh', '-c', body, 'sh', work, helper, diagnostic, str(status)],
                                      capture_output=True, text=True)
                self.assertEqual(proc.stdout.strip(), '(Verified 8)')
                self.assertEqual(proc.stderr.strip(), diagnostic)
                self.assertEqual(proc.returncode, expected)


class ExportVerdicts(unittest.TestCase):
    def run_case(self, search, *, replay=None, good=False, diagnostics=(b'', b'')):
        # Feed the exact two process boundaries, including the on-disk witness stream.
        def execute(command, *, cwd, timeout, stdout, stderr, stdin=None):
            if stdout == subprocess.PIPE:
                self.assertIn('stream-check:main-with', command[-1])
                expected = search[1].splitlines(keepends=True)[:-1]
                if expected and expected[-1].startswith(b'(Stopped '):
                    expected.pop()
                self.assertEqual(stdin.read(), b''.join(expected))
                status, line = replay if replay is not None else (search[0], search[1].splitlines()[-1])
                return subprocess.CompletedProcess(command, status, stdout=line + b'\n', stderr=diagnostics[1])
            if search is None:
                raise subprocess.TimeoutExpired(command, timeout)
            status, lines = search
            stdout.write(lines + b'\n')
            return subprocess.CompletedProcess(command, status, stderr=diagnostics[0])

        log = StringIO()
        with patch.object(kernel.subprocess, 'run', execute), redirect_stdout(log):
            passed = kernel.exports('checker', [(kernel.HERE / 'data/small.ndjson', good, 10)], 1)
        return passed, log.getvalue()

    def test_withdrawal_position_comes_from_the_export(self):
        rows = ['{"inductive":{}}', '{"quot":{"kind":"type"}}', '{"quot":{"kind":"lift"}}',
                '{"ie":0,"sort":0}', '{"thm":{"name":7}}']
        with patch.object(sys, 'path', [str(kernel.HERE.parent), *sys.path]):
            for prefix, extra, suffix in [(2, [], ''), (3, ['{"axiom":{}}'], ' (Assuming (("a")))')]:
                code, pattern, position = kernel.observation_answer(extra + rows, True)
                self.assertEqual((code, position), (0, prefix))
                self.assertIsNotNone(re.fullmatch(pattern, f'(Verified {prefix + 1}{suffix})'))
                self.assertIsNone(re.fullmatch(pattern, f'(Verified {prefix}{suffix})'))
                code, pattern, position = kernel.observation_answer(extra + rows, False)
                self.assertEqual((code, position), (1, prefix))
                self.assertIsNone(re.fullmatch(pattern, f'(Verified {prefix + 1}{suffix})'))
            with self.assertRaises(ValueError):
                kernel.observation_answer(rows[:-1], True)

    def test_quotient_record_count(self):
        # The four wire records install one package. Even identical
        # producer and replay outputs cannot justify a wrong position.
        with patch.object(sys, 'path', [str(kernel.HERE.parent), *sys.path]):
            import conversion_paths as paths
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            source = folder / 'export.ndjson'
            source.write_text('{"inductive":{}}\n{"quot":{"kind":"type"}}\n'
                              '{"quot":{"kind":"ctor"}}\n{"quot":{"kind":"lift"}}\n'
                              '{"quot":{"kind":"ind"}}\n{"thm":{"name":7}}\n')

            def rejection(position):
                text = paths.invalid_line(source, 6, position)
                return subprocess.CompletedProcess([], 1, text + b'\n', b'')

            with patch.object(paths, 'check', side_effect=[rejection(2), rejection(2)]):
                self.assertEqual(paths.authored('checker', source, 1, folder, 10), 'invalid')
            for first, second in [(5, 5), (2, 5), (1, 1)]:
                with patch.object(paths, 'check', side_effect=[rejection(first), rejection(second)]):
                    with self.assertRaises(ValueError):
                        paths.authored('checker', source, 1, folder, 10)

    def test_only_messages_reach_the_second_process(self):
        for body in (b'(Step (Sort Zero Zero))\n(Proof 0 () ())\n',
                     b'(Step (Sort Zero Zero))\r\n(Proof 0 () ())\r\n'):
            self.assertTrue(self.run_case((0, body + b'(Verified 3)'), good=True)[0])
            self.assertTrue(self.run_case((1, body + b'(Invalid 3 End)'))[0])
            self.assertFalse(self.run_case(
                (2, body + b'(Stopped "value")\n(Unproved 3 "def" ("x"))'))[0])

    def test_correct_label_required(self):
        for result, good in [((0, b'(Verified 8)'), True), ((1, b'(Invalid 0 End)'), False),
                             ((1, b'(Invalid 0 (InvalidUtf8 2))'), False), ((1, b'(Invalid 1 "bad")'), False)]:
            self.assertTrue(self.run_case(result, good=good)[0])
            self.assertFalse(self.run_case(result, good=not good)[0])

    def test_empty_export_requires_a_header_only(self):
        for result in (b'(Verified 0)', b'(Verified 0 (Assuming (("P"))))'):
            self.assertFalse(self.run_case((0, result), good=True)[0])
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / 'zero.ndjson'
            head = b'{"meta":{"format":{"version":"3.2.0"}}}'
            for bad in (b'', b'{}', b'\xff', b'{"meta":{"format":null}}',
                        head + b'\n{}', head + b'\n\n', b'{"meta":{"format":{"version":"3.0"}}}'):
                path.write_bytes(bad)
                self.assertFalse(kernel.header_only(path))
            for ok in (head, head + b'\n', head + b'\r\n'):
                path.write_bytes(ok)
                self.assertTrue(kernel.header_only(path))

    def test_either_requires_one_replayed_decision(self):
        for result, expected in (((0, b'(Verified 3)'), True), ((1, b'(Invalid 1 End)'), True),
                                 ((2, b'(Unproved 3 "thm" ("t"))'), False),
                                 ((3, b'(Failed (Resource memory))'), False), (None, False)):
            passed, log = self.run_case(result, good=None)
            self.assertEqual(passed, expected)
            self.assertIn('Either ', log)
        self.assertFalse(self.run_case((0, b'(Verified 3)'), replay=(1, b'(Invalid 1 End)'),
                                       good=None)[0])

    def test_arena_exit_needs_an_explicit_refusal(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            for label in ('good', 'bad'):
                group = folder / label
                group.mkdir()
                (group / 'question.ndjson').touch()
            for flags in ([], ['--require-rejection']):
                for negative in ('Unproved', 'Timeout', 'Resource', 'Error', 'Invalid'):
                    def decision(_exe, path, _timeout, _work):
                        if path.parent.name == 'good':
                            return 'Verified', 'ok', None
                        return negative, 'result', 'work-limit' if negative == 'Unproved' else None
                    args = ['check_lean_kernel.py', sys.executable, '--arena', str(folder), *flags]
                    with patch.object(sys, 'argv', args), patch.object(kernel, 'check_export', decision), \
                            redirect_stdout(StringIO()):
                        self.assertEqual(kernel.main(), negative != 'Invalid', (flags, negative))

    def test_arena_categories_and_allowances(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            for name in ('bad', 'either', 'good'):
                path = folder / name / 'case.ndjson'
                path.parent.mkdir()
                path.touch()
                if name != 'good':
                    with self.assertRaises(ValueError):
                        kernel.arena_cases(folder, 12, [])
            cases = kernel.arena_cases(folder, 12, [('either/case.ndjson', '21')])
            self.assertEqual([(expected, work) for _, expected, work in cases],
                             [(False, 12), (None, 21), (True, 12)])
            (folder / 'unknown.ndjson').touch()
            with self.assertRaises(ValueError):
                kernel.arena_cases(folder, 12, [])

    def test_open_never_scores_as_a_refusal(self):
        for phase in ('value', 'no-evidence', 'work-limit'):
            search = 2, f'(Stopped "{phase}")\n(Unproved 3 "thm" ("t"))'.encode()
            passed, log = self.run_case(search)
            self.assertFalse(passed)
            self.assertIn('OPEN ', log)
            self.assertIn('Invalid=0, Unproved=1', log)
            self.assertIn(f'{phase}=1', log)
            self.assertIn('0/1 explicit verdicts', log)
            self.assertFalse(self.run_case(search, good=True)[0])

    def test_exhaustion_on_either_side_fails(self):
        for fault in ((3, b'(Failed (Resource memory))'),
                      (3, b'(Failed (Evaluator "(resource_error stack)"))')):
            for result, replay in ((fault, None), ((1, b'(Invalid 1 End)'), fault)):
                passed, log = self.run_case(result, replay=replay)
                self.assertFalse(passed)
                self.assertIn('Resource=1', log)
                self.assertIn('0/1 explicit verdicts', log)
        self.assertFalse(kernel.exhausted(0, b'(Failed (Resource stack))'))
        self.assertFalse(kernel.exhausted(3, b'(Failed (Resource stack)) extra'))

    def test_worker_failure_overrides_even_a_matching_verdict(self):
        fatal = b'\nERROR: Received fatal signal 11\nThread: 2 (gc)\n'
        for status, good in [((0, b'(Verified 8)'), True), ((1, b'(Invalid 1 End)'), False)]:
            for pair in ((fatal, b''), (b'', fatal)):
                passed, log = self.run_case(status, good=good, diagnostics=pair)
                self.assertFalse(passed)
                self.assertIn('Error=1', log)
            self.assertTrue(self.run_case(status, good=good, diagnostics=(b'Warning: slow\n', b''))[0])

    def test_no_credit_for_timeout_error_or_disagreement(self):
        for search in (None, (1, b'(Invalid 0 (Unread "file" Error))'), (1, b'(Invalid 0'),
                       (1, b'(Invalid 0 Undecided)'), (1, b'(Unproved 3 "thm" ("t"))'), (3, b'(Failed Undecided)')):
            self.assertFalse(self.run_case(search)[0])
        for replay in ((2, b'(Invalid 0 End)'), (1, b'(Invalid 1 End)'), (1, b'other\n(Invalid 0 End)')):
            self.assertFalse(self.run_case((1, b'(Invalid 0 End)'), replay=replay)[0])
        self.assertFalse(self.run_case((2, b'(Unproved 3 "thm" ("t"))'), replay=(1, b'(Invalid 3 End)'))[0])


if __name__ == '__main__':
    unittest.main()
