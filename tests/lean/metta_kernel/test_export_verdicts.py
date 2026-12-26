"""Arena scoring controls for the portable Lean checker."""
from contextlib import redirect_stdout
from io import StringIO
import subprocess
import unittest
from unittest.mock import patch

import check_lean_kernel as kernel


class ExportVerdicts(unittest.TestCase):
    def run_case(self, search, *, replay=None, good=False, strict=False):
        # Feed the exact two process boundaries, including the on-disk witness stream.
        def execute(command, *, cwd, timeout, stdout):
            if stdout == subprocess.PIPE:
                status, line = replay if replay is not None else (search[0], search[1].splitlines()[-1])
                return subprocess.CompletedProcess(command, status, stdout=line + b'\n')
            if search is None:
                raise subprocess.TimeoutExpired(command, timeout)
            status, lines = search
            stdout.write(lines + b'\n')
            return subprocess.CompletedProcess(command, status)

        log = StringIO()
        with patch.object(kernel.subprocess, 'run', execute), redirect_stdout(log):
            passed = kernel.exports('checker', [(kernel.HERE / 'data/small.ndjson', good, 10)], 1, strict)
        return passed, log.getvalue()

    def test_correct_label_required_in_both_modes(self):
        for result, good in [((0, b'(Verified 8)'), True), ((1, b'(Refused 0 End)'), False),
                             ((1, b'(Refused 0 (InvalidUtf8 2))'), False), ((1, b'(Refused 1 "bad")'), False)]:
            for strict in (False, True):
                self.assertTrue(self.run_case(result, good=good, strict=strict)[0])
                self.assertFalse(self.run_case(result, good=not good, strict=strict)[0])

    def test_open_never_scores_as_a_refusal(self):
        for phase in ('value', 'no-evidence', 'work-limit'):
            search = 2, f'(Stopped "{phase}")\n(Unproved 3 "thm" ("t"))'.encode()
            for strict in (False, True):
                passed, log = self.run_case(search, strict=strict)
                self.assertEqual(passed, not strict)
                self.assertIn('OPEN ', log)
                self.assertIn('Refused=0, Unproved=1', log)
                self.assertIn(f'{phase}=1', log)
                self.assertIn('0/1 explicit verdicts', log)
                self.assertFalse(self.run_case(search, good=True, strict=strict)[0])

    def test_no_credit_for_timeout_error_or_disagreement(self):
        for search in (None, (1, b'(Refused 0 (Unread "file" Error))'), (1, b'(Refused 0'),
                       (1, b'(Refused 0 Undecided)'), (1, b'(Unproved 3 "thm" ("t"))'), (3, b'(Failed Undecided)')):
            self.assertFalse(self.run_case(search)[0])
        for replay in ((2, b'(Refused 0 End)'), (1, b'(Refused 1 End)'), (1, b'other\n(Refused 0 End)')):
            self.assertFalse(self.run_case((1, b'(Refused 0 End)'), replay=replay)[0])
        self.assertFalse(self.run_case((2, b'(Unproved 3 "thm" ("t"))'), replay=(1, b'(Refused 3 End)'))[0])


if __name__ == '__main__':
    unittest.main()
