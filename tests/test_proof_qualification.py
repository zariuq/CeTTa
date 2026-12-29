"""Controls of the check of whole documents."""
import json
from subprocess import CompletedProcess
import unittest

from check_proof_documents import (MG_REPORTS, MG_THEOREMS, MG_VERDICTS, SIZES, expected_outcomes, matches_expectations,
                                   classify, lean_observation, same_judgments)


class Coverage(unittest.TestCase):
    def test_one_missing_result_fails(self):
        for kernel, (size, positives) in SIZES.items():
            with self.subTest(kernel=kernel):
                names = [str(i) for i in range(size)]
                if kernel == 'mg':
                    accepted, refused = ([n for n, v in MG_VERDICTS.items() if v == verdict]
                                         for verdict in ('accept', 'refuse'))
                    names[:len(accepted)] = accepted
                    names[positives:] = refused
                totals = MG_THEOREMS, MG_REPORTS
                rows = []
                for i, name in enumerate(names):
                    expected = expected_outcomes(kernel, name, i < positives)
                    rows.append(dict(name=name, positive=i < positives, expected=expected, verdict=expected[0]))
                self.assertTrue(matches_expectations(kernel, rows, *totals))
                self.assertFalse(matches_expectations(kernel, rows[1:], *totals))
                self.assertFalse(matches_expectations(kernel, rows[:-1] + [rows[-2]], *totals))
                for bad in ('pending', 'decline', 'refuse', 'error', 'resource', 'timeout', 'mismatch'):
                    self.assertFalse(matches_expectations(kernel, [dict(rows[0], verdict=bad), *rows[1:]], *totals))
                self.assertFalse(matches_expectations(kernel, rows[:-1] + [dict(rows[-1], verdict='accept')], *totals))
                if kernel == 'mg':
                    self.assertEqual({r['verdict'] for r in rows}, {'accept', 'conditional', 'refuse'})
                    for r in (dict(rows[0], verdict='conditional'), dict(rows[positives - 1], verdict='accept')):
                        self.assertFalse(matches_expectations(kernel, [r] + [x for x in rows if x['name'] != r['name']], *totals))
                    self.assertFalse(matches_expectations(kernel, rows, MG_THEOREMS - 1, MG_REPORTS))
                    self.assertFalse(matches_expectations(kernel, rows, MG_THEOREMS, '0' * 64))

    def test_negative_classifications(self):
        self.assertEqual(expected_outcomes('mm0', 'spec-input-output', False), ('pending',))
        self.assertEqual(classify('mm0', CompletedProcess([], 2, b'(mm0:pending)\n', b'')), 'pending')
        self.assertEqual(classify('mm0', CompletedProcess([], 2, b'', b'')), 'error')
        self.assertEqual(classify('mm0', CompletedProcess([], 0, b'(mm0:pending)', b'')), 'error')
        self.assertEqual(expected_outcomes('mm0', 'hypothesis-missing', False), ('refuse',))
        self.assertEqual(expected_outcomes('hol', 'truncated', False), ('refuse',))
        self.assertEqual(expected_outcomes('mg', 'mml21/t48_ordinal3.mg', False), ('refuse',))
        self.assertEqual(expected_outcomes('lean', 'invalid', False), ('refuse',))
        self.assertEqual(classify('hol', CompletedProcess([], 2, b'', b'(hol:error "MALFORMED" "x" 1)')), 'refuse')
        self.assertEqual(classify('hol', CompletedProcess([], 2, b'', b'(hol:error "INTERNAL" "x" 1)')), 'error')
        self.assertEqual(classify('mm0', CompletedProcess([], 3, b'', b'(mm0:refused x)')), 'error')

    def test_lean_judgment_includes_dependencies(self):
        row = dict(verdict='accepted', line=11, checked=1, decl_count=1, root='id', input_sha256='a',
                   root_type_hash='t', root_proof_hash='p', axioms=[],
                   has_sorryAx=False, has_trustCompiler=False)

        def result(code=0, **fields):
            out = json.dumps(row | fields).encode()
            status, obs = lean_observation(CompletedProcess([], code, out, b''), 'a')
            return dict(name='example', verdict=status, observation=obs)

        self.assertEqual(result()['verdict'], 'accept')
        self.assertTrue(same_judgments([result()], [result(work=30, proofs=12)]))
        for change in (dict(axioms=['h']), dict(root='x'), dict(root_type_hash='s'), dict(input_sha256='b'),
                       dict(line=10)):
            self.assertFalse(same_judgments([result()], [result(**change)]))
        refused = result(code=1, verdict='rejected', reason='constant universe arity')
        self.assertEqual(refused['verdict'], 'refuse')
        self.assertEqual(result(code=1, verdict='rejected', reason='value typing')['verdict'], 'mismatch')
        conflict = result(code=1, verdict='rejected', reason='projection field out of range')
        self.assertFalse(same_judgments([refused], [conflict]))


if __name__ == '__main__':
    unittest.main()
