"""Controls for the all-engines qualification gate."""
from collections import Counter
import json
from subprocess import CompletedProcess
import unittest

from check_proof_engines import (ENGINES, MG_THEOREMS, SIZES, expected_outcomes, full_coverage,
                                 classify, lean_observation, ranking, same_judgments, schedule)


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
        self.assertEqual(expected_outcomes('lean', 'invalid', False, {}), ('refuse',))
        self.assertEqual(classify('hol', CompletedProcess([], 2, b'', b'(hol:error "MALFORMED" "x" 1)')), 'refuse')
        self.assertEqual(classify('hol', CompletedProcess([], 2, b'', b'(hol:error "INTERNAL" "x" 1)')), 'error')
        self.assertEqual(classify('mm0', CompletedProcess([], 3, b'', b'(mm0:refused x)')), 'error')

    def test_interleaving_and_promotion(self):
        rotations = list(schedule(ENGINES, 0, 3))
        for i in range(3):
            self.assertCountEqual(rotations[i::3], ENGINES)
            self.assertEqual(rotations[3*i:3*i+3], list(schedule(ENGINES, i, 1)))
        for costs, best in [((12, 10, 11), 'metta'), ((12, 10, 9), 'derived'), ((9, 10, 16), 'native')]:
            runs = {e: [dict(median_ns=n)] for e, n in zip(ENGINES, costs)}
            self.assertEqual(ranking(runs)[0], best)
        runs = {e: [dict(median_ns=wall, median_cpu_ns=cpu)] for e, wall, cpu in
                zip(ENGINES, (20, 17, 15), (10, 12, 13))}
        self.assertEqual(ranking(runs)[0], 'derived')
        self.assertEqual(ranking(runs, 'median_cpu_ns')[0], 'native')

    def test_lean_judgment_includes_dependencies(self):
        row = dict(verdict='accepted', line=11, checked=1, decl_count=1, root='id', input_sha256='a',
                   root_type_hash='t', root_proof_hash='p', axioms=[], checker_backend='native',
                   has_sorryAx=False, has_trustCompiler=False)

        def result(code=0, **fields):
            out = json.dumps(row | fields).encode()
            status, obs = lean_observation(CompletedProcess([], code, out, b''), 'native', 'a')
            return dict(name='example', verdict=status, observation=obs)

        self.assertEqual(result()['verdict'], 'accept')
        self.assertTrue(same_judgments([result()], [result(work=30, proofs=12)]))
        for change in (dict(axioms=['h']), dict(root='x'), dict(root_type_hash='s'), dict(input_sha256='b'),
                       dict(checker_backend='derived'), dict(line=10)):
            self.assertFalse(same_judgments([result()], [result(**change)]))
        refused = result(code=1, verdict='rejected', reason='constant universe arity')
        self.assertEqual(refused['verdict'], 'refuse')
        self.assertEqual(result(code=1, verdict='rejected', reason='value typing')['verdict'], 'mismatch')
        conflict = result(code=1, verdict='rejected', reason='projection field out of range')
        self.assertFalse(same_judgments([refused], [conflict]))


if __name__ == '__main__':
    unittest.main()
