"""The comparison driver preserves invocations and distinguishes incomplete checks."""

from pathlib import Path
import tempfile
import unittest

from compare_dk import (derived_status, dk_command, missing_object_source, pattern_options, profile,
                        reference_suite, reference_verdict, same_missing_import)


class Comparison(unittest.TestCase):
    def test_uniform_reference_profile(self):
        source = Path('tests/OK/example.dk')
        folder = Path('tests/LIB')
        for flags, arity in (([], 'strict'), (['--eta'], 'functional')):
            self.assertEqual(dk_command('dk', source, [folder], flags),
                             ['dk', 'check', '--no-color', *flags, '-I', folder, source])
            self.assertEqual(pattern_options(flags)[5], arity)
            self.assertEqual(pattern_options([*flags, '--sr-check', '4']), pattern_options(flags))

    def registrations(self, lines, inputs):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / 'tests').mkdir()
            (root / 'tests/main.ml').write_text('\n'.join(lines))
            return reference_suite(root, [Path(p) for p in inputs])

    def test_options_and_repeated_inputs(self):
        positive = Path('tests/OK/eta/example.dk')
        negative = Path('tests/KO/eta/example.dk')
        cases = self.registrations([
            'let filename = "tests/OK/eta/" ^ basename in',
            'ok ~basename:"example.dk" [Eta];',
            'ok ~basename:"example.dk" [Import "tests/LIB"; Standard; Sr_check 2]',
            'let filename = "tests/KO/eta/" ^ basename in',
            'ko ~error:(\x60Code 506) ~basename:"example.dk" []',
        ], [positive, negative])
        self.assertEqual(cases, [
            (positive, ['--eta'], [], None),
            (positive, ['-I', 'tests/LIB', '--standard', '--sr-check', '2'], [Path('tests/LIB')], None),
            (negative, [], [], 506),
        ])
        self.assertNotIn('--explicit-import', pattern_options(cases[0][1]))
        for options in (cases[1][1], ['--explicit-import']):
            self.assertEqual(pattern_options(options)[-2:], ['--explicit-import', 'true'])

    def test_independent_pattern_options(self):
        for eta in (False, True):
            for linear in (False, True):
                args = (['--eta'] if eta else []) + (['--ll'] if linear else [])
                self.assertEqual(pattern_options(['--type-lhs', *args]),
                                 ['--guards', 'checked', '--roots', 'first', '--arity', 'functional' if eta else 'strict',
                                  '--left-linear', 'true' if linear else 'false',
                                  '--type-lhs', 'true'])
                self.assertEqual(pattern_options(args)[-2:], ['--type-lhs', 'false'])
                self.assertEqual(pattern_options(args, 'conditional', 'all')[:4],
                                 ['--guards', 'conditional', '--roots', 'all'])
                self.assertEqual(profile(args), 'eta' if eta else 'patterns')
                self.assertEqual(profile(['--type-lhs', *args]), 'eta' if eta else 'patterns')

    def test_unknown_options_and_missing_entries(self):
        for command in ('ok ~basename:"x.dk" [Mystery]', 'ok ~basename:"xx.dk" []',
                        'ko ~basename:"x.dk" []', 'ok ~basename:"x.dk" [Import "../"]'):
            with self.subTest(command=command), self.assertRaises(ValueError):
                self.registrations(['let filename = "tests/OK/" ^ basename in', command],
                                   ['tests/OK/x.dk'])

    def test_reference(self):
        success, error = '[SUCCESS] a.dk', '[ERROR CODE:506] bad arity'
        expected = ([], [], 506)
        self.assertEqual(reference_verdict(0, success), 'Accepted')
        self.assertEqual(reference_verdict(255, error, expected), 'Invalid')
        for status, log in ((0, ''), (255, ''), (-9, error), (255, success), (0, error),
                            (255, error + '\n' + error), (255, '[ERROR CODE:SYSTEM]')):
            self.assertEqual(reference_verdict(status, log), 'Error')
        self.assertEqual(reference_verdict(255, '[ERROR CODE:700]', expected), 'Error')
        self.assertEqual(reference_verdict(255, error, ([], [], None)), 'Error')
        self.assertEqual(reference_verdict(0, success, expected), 'Error')

    def test_missing_import_is_not_a_proof_decision(self):
        path = Path('Scope.dk')
        text = '("Scope.dk" (Checked (NotRead "Scope" 0 (NoFile "Parts")) (asked 0)))'
        diagnostic = '[ERROR CODE:900] at line 1\nNo file for module Parts in path.\n'
        self.assertEqual(reference_verdict(255, diagnostic), 'MissingImport')
        self.assertEqual(reference_verdict(255, diagnostic, ([], [], 900)), 'MissingImport')
        self.assertEqual(reference_verdict(255, diagnostic, ([], [], 101)), 'Error')
        self.assertEqual(reference_verdict(255, '[ERROR CODE:900] unspecified'), 'Error')
        self.assertEqual(same_missing_import(path, text, 2, diagnostic), 'Parts')
        self.assertEqual(derived_status(path, text, 2), 'NotRead')
        for src, code, log in ((text, 1, diagnostic), (text, 2, diagnostic * 2),
                               (text.replace('Parts', 'Else'), 2, diagnostic),
                               (text, 2, diagnostic.replace('900', '101')),
                               (text.replace('NoFile', 'Unknown'), 2, diagnostic),
                               (text.replace('Scope.dk', 'B.dk'), 2, diagnostic)):
            self.assertIsNone(same_missing_import(path, src, code, log))

    def test_reference_has_no_decision(self):
        absent = '[ERROR CODE:902] at line 1\nNo object file (.dko) found for module A located at A.dko\n'
        self.assertEqual(reference_verdict(255, absent), 'MissingObject')
        self.assertEqual(missing_object_source(absent.replace('A.dko', 'tests/KO/A.dko')),
                         Path('tests/KO/A.dk'))
        self.assertIsNone(missing_object_source(absent + absent))
        self.assertIsNone(missing_object_source(absent.replace('A.dko', 'A.dk')))
        self.assertEqual(reference_verdict(255, '[ERROR CODE:902] unspecified'), 'Error')
        self.assertEqual(reference_verdict(255, '[ERROR CODE:207] at line 1\nFeature not implemented.\n'),
                         'Unsupported')
        self.assertEqual(reference_verdict(255, '[ERROR CODE:207] unspecified'), 'Error')

    def test_import_errors_never_count_as_refusals(self):
        ambiguous = '[ERROR CODE:901] at line 1\nSeveral files correspond to module def.\n'
        self.assertEqual(reference_verdict(255, ambiguous), 'Error')
        for code in (303, 304, 305, 402, 901):
            self.assertEqual(reference_verdict(255, f'[ERROR CODE:{code}]', ([], [], code)), 'Error')

    def test_checked_line(self):
        name = Path('A.dk')
        line = '("A.dk" (Checked (Invalid "A" 3 "wrong") (asked 4)))'
        self.assertEqual(derived_status(name, line, 1), 'Invalid')
        self.assertEqual(derived_status(name, line.replace('Invalid', 'Undecided'), 2), 'Undecided')
        for message in ('', line[:-1], line + line, line.replace('A.dk', 'B.dk'),
                        line.replace('asked 4', 'asked -4'), line.replace('3 "wrong"', '3 one two'),
                        line.replace('"wrong"', '"wrong'), line.replace('Checked', '"Checked"')):
            self.assertEqual(derived_status(name, message, 1), 'Error')
        self.assertEqual(derived_status(name, line, 2), 'Error')


if __name__ == '__main__':
    unittest.main()
