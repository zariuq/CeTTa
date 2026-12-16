"""Controls for the all-engines qualification gate."""
from collections import Counter
import unittest

from check_proof_engines import MG_THEOREMS, SIZES, expected_outcomes, full_coverage


class Coverage(unittest.TestCase):
    def test_one_missing_result_fails(self):
        for kernel, (size, positives) in SIZES.items():
            with self.subTest(kernel=kernel):
                counts = Counter(reference=MG_THEOREMS, checked=MG_THEOREMS)
                rows = []
                for i in range(size):
                    positive = i < positives
                    name = str(i)
                    reference = {name: (1 if positive else 2,)}
                    expected = expected_outcomes(kernel, name, positive, reference)
                    rows.append(dict(name=name, positive=positive, expected=expected, verdict=expected[0]))
                self.assertTrue(full_coverage(kernel, rows, counts))
                self.assertFalse(full_coverage(kernel, rows[1:], counts))
                self.assertFalse(full_coverage(kernel, rows[:-1] + [rows[-2]], counts))
                for bad in ('decline', 'refuse', 'error', 'resource', 'timeout', 'mismatch'):
                    self.assertFalse(full_coverage(kernel, [dict(rows[0], verdict=bad), *rows[1:]], counts))
                self.assertFalse(full_coverage(kernel, rows[:-1] + [dict(rows[-1], verdict='accept')], counts))
                if kernel == 'mg':
                    self.assertFalse(full_coverage(kernel, [dict(rows[0], verdict='accept'), *rows[1:]], counts))
                    counts['checked'] -= 1
                    self.assertFalse(full_coverage(kernel, rows, counts))

    def test_negative_classifications(self):
        self.assertEqual(expected_outcomes('mm0', 'spec-input-output', False, {}), ('decline',))
        self.assertEqual(expected_outcomes('mm0', 'hypothesis-missing', False, {}), ('refuse',))
        self.assertEqual(expected_outcomes('hol', 'truncated', False, {}), ('refuse',))
        self.assertEqual(expected_outcomes('mg', 'm', False, {'m': (2,)}), ('refuse',))
        self.assertEqual(expected_outcomes('lean', 'invalid', False, {}), ('refuse', 'decline'))


if __name__ == '__main__':
    unittest.main()
