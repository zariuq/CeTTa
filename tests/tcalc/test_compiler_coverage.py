"""Small positive and negative controls for the compiler coverage comparison."""
import contextlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import check_compiler_coverage as coverage


class ResponseTests(unittest.TestCase):
    def response(self, text, *, current=True, frozen=False, original=None, output=None):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            path = root / "example.tcalc"
            Path(str(path) + ".status").write_text(text)
            if output is not None:
                path.write_text(output)
            return coverage.result(path, root, None, current, 1, frozen=frozen, original=original)

    def test_legacy_is_strictly_historical(self):
        old = '(gslt:refused "bad sort" ("Nat" "Map"))'
        self.assertEqual(self.response(old)["status"], "unknown")
        self.assertEqual(self.response(old, current=False)["status"], "refused")
        self.assertEqual(self.response(old, frozen=True)["status"], "refused")
        new = '(gslt:invalid "bad sort" ("Nat" "Map"))'
        self.assertEqual(self.response(new), dict(status="invalid", reason="bad sort",
                                                 error='("Nat" "Map"))'))
        self.assertEqual(self.response(new, output="(step one)")["status"], "partial")

    def test_inventory_preserves_failures(self):
        case = coverage.Case("Choice.module", "named", "Base")
        for status in ("program", "header", "invalid", "unknown", "load-error", "unmapped-output", "silent", "open"):
            row = coverage.classify(case, {"current": {"status": status}}, {"status": "agrees"}, [])
            self.assertEqual(row["change"], "uncompared")
            self.assertEqual(bool(row["blocking"]), status not in {"program", "header"})
            self.assertIsNone(coverage.totals([row], [])["label_diagnostics"])

    def test_noise_and_incomplete_terms(self):
        for reply in ["", " ", '(gslt:invalid "reason")', '(gslt:invalid "reason" X',
                      '(gslt:invalid "r" X) logging', '(gslt:invalid "" X)',
                      '(gslt:invalid "r" X) (gslt:invalid "s" Y)']:
            with self.subTest(reply=reply):
                self.assertEqual(self.response(reply)["status"], "unknown")
        self.assertEqual(self.response('(Compiled 2 0 "partial" (skipped A))')["status"], "partial")
        self.assertEqual(self.response('(emitted 0 0 ())')["status"], "partial")

    def test_unevaluated_is_the_original_call(self):
        invocation = '(gslt:compile-transform "A.module" "Test" LNil)'
        self.assertEqual(self.response(invocation, original=invocation)["status"], "open")
        self.assertEqual(self.response(invocation, original='(different)')["status"], "unknown")

    def test_catalog_accepts_only_unique_well_formed_rows(self):
        valid = '(coverage 0 "MEntry" (("Use" 2)))'
        self.assertEqual(coverage.catalog_entries(valid, 1), {0: ("MEntry", [("Use", 2)])})
        for text in [valid + "\n" + valid, valid + "\nwarning", '(coverage 1 "MEntry" ())',
                     '(coverage 0 "MChosen" (extra))', '(coverage 0 "MEntry" (("Use" more)))']:
            with self.assertRaises(ValueError):
                coverage.catalog_entries(text, 1)


class SelectionTests(unittest.TestCase):
    def test_control_pages_are_real_and_distinct(self):
        controls = coverage.negative_fixtures()
        additional = {(f"tests/tcalc/{file}.module", "named", name)
                      for file, names in (
                          ("short_forms", ("BinderInCall", "BinderInBoth")),
                          ("purse_layers", ("JudgmentPaths", "PolymorphicPaths", "QuantifiedPurse", "RemoteEquation")))
                      for name in names}
        self.assertTrue(additional <= controls.keys())
        self.assertEqual(len(controls.keys() - additional), 127)
        for source, kind, selector in controls:
            path = coverage.ROOT / source
            self.assertTrue(path.is_file(), source)
            if kind == "named":
                options, _ = coverage.declarations(path.read_text())
                self.assertIn(selector, dict(options), source)
        for selector in ("TwoSorts", "Several"):
            for suffix in ("", "_in_words"):
                self.assertIn((f"tests/tcalc/undeclared_names{suffix}.module", "named", selector), controls)
        self.assertNotIn(("tests/tcalc/short_forms_in_words.module", "named", "OtherBinder"), controls)

    def test_supplemental_controls_are_separate_and_exact(self):
        controls = coverage.supplemental_fixtures()
        self.assertEqual(len(controls), 6)
        self.assertFalse(controls.keys() & coverage.negative_fixtures().keys())
        for key, expected in controls.items():
            case = coverage.Case(*key)
            self.assertEqual(coverage.control(case), expected)
            declarations, _ = coverage.declarations((coverage.ROOT / case.file).read_text())
            self.assertEqual(dict(declarations)[case.selector], 0)
            _, reason, detail = expected
            for value, verdict in [(detail, "expected-invalid"), ("unexpected", "control-difference")]:
                row = {"switch": {"status": "refused"},
                       "current": {"status": "invalid", "reason": reason, "error": value + ")"}}
                comparison = coverage.classify(case, row, {"status": "agrees"}, ["switch"])
                self.assertEqual(comparison["control"], verdict)
                self.assertTrue(comparison["blocking"])

    def test_comments_quotes_and_parameters(self):
        text = '''
        {- Module Fake { Theory Wrong() { } } -}
        Module Test {
          -- Theory Nope() { }
          Theory Terms {
            Terms { Weird . T ::= "Theory Ghost() { -- }" ; token Block '{' ; }
          }
          Theory Lift(X: Terms, Y: Terms) { X }
          Theory Use() { Lift(Terms(), Terms()) }
          theory Lift(Terms(), Terms())
        }
        '''
        self.assertEqual(coverage.declarations(text),
                         ([("Terms", 0), ("Lift", 2), ("Use", 0)], "Lift(Terms(),Terms())"))

    def test_import_only_and_no_default(self):
        self.assertEqual(coverage.declarations('import "M.module" as M Module F { theory M.Body }'),
                         ([], "M.Body"))
        self.assertEqual(coverage.declarations("Module M { Theory A() {} Theory B {} }"),
                         ([("A", 0), ("B", 0)], None))

    def test_builder_catalog(self):
        rows = coverage.catalog_entries(
            '(coverage 0 "BuilderEntry" (("Signature" 0) ("Use" 1)))\n'
            '(coverage 1 "BuilderNoEntry" (("Other" 0)))', 2)
        self.assertEqual(rows[0], ("BuilderEntry", [("Signature", 0), ("Use", 1)]))
        self.assertEqual(rows[1], ("BuilderNoEntry", [("Other", 0)]))

    def test_inventory_preserves_real_default(self):
        with tempfile.TemporaryDirectory() as d:
            base = Path(d)
            (base / "examples").mkdir()
            (base / "examples/app.module").write_text('Module App { Theory F(x:A) { x } }')
            modules, cases = coverage.inventory(base)
            self.assertEqual(modules[0]["default"], "needs-arguments")
            self.assertEqual([x.key for x in cases], ["examples/app.module#default:"])


class OutputTests(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.path = Path(d.name) / "probe.tcalc"

    def inspect(self, program, *, current=True, code=0):
        self.path.write_text(program)
        result = subprocess.CompletedProcess([], code, "", "reader error" if code else "")
        with patch("subprocess.run", return_value=result) as run:
            row = coverage.inspect_program(self.path, "runner", current, 3)
        self.assertEqual(run.call_args.args[0], ["runner", "--plans", self.path])
        return row

    def test_real_heads_only(self):
        text = '''(step one) ; (infer phantom)
                  (transform "real (rule)" (take (rewrite x))
                    (make (infer (mode data))))'''
        row = self.inspect(text)
        self.assertEqual(row["status"], "program")
        self.assertEqual(row["names"], [("transform", '"real (rule)"')])
        self.assertEqual(self.inspect(text + " (infer other)")["status"], "unmapped-output")
        self.assertEqual(self.inspect(text + " (mode a)")["status"], "unmapped-output")
        self.assertEqual(self.inspect(text + " (mystery a)")["status"], "unmapped-output")

    def test_headers_are_not_firings(self):
        self.assertEqual(self.inspect("(step one) (native-binder lam)")["status"], "header")
        self.assertEqual(self.inspect("(context F 0)", current=False)["status"], "program")
        self.assertEqual(self.inspect("(native-binder lam)", code=1)["status"], "load-error")

    def test_bad_output(self):
        for text in ("", "(", ")", "()", '(transform "open)', "orphan (step one)"):
            with self.subTest(text=text):
                self.assertEqual(self.inspect(text)["status"], "unmapped-output")
        self.assertEqual(self.inspect("(transform a) (transform a)")["status"], "unmapped-sites")


class AccountingTests(unittest.TestCase):
    def setUp(self):
        self.good = {"status": "program", "names": [("transform", '"R"')]}
        self.earlier = {"status": "program", "names": [("infer", "R")]}
        self.case = coverage.Case("tests/tcalc/x.module", "default", "")

    def test_replacement_does_not_cancel_losses(self):
        self.assertEqual(coverage.difference(self.earlier, self.good), ("retained", []))
        changed = {"status": "program", "names": [("transform", "Else"), ("transform", "More")]}
        self.assertEqual(coverage.difference(self.earlier, changed), ("retained", ["infer R"]))
        self.assertEqual(coverage.difference(self.earlier, {"status": "program"})[0], "unmapped")
        self.assertEqual(coverage.difference(self.earlier, {"status": "header"})[0], "emptied")
        self.assertEqual(coverage.difference({**self.earlier, "frames": 2},
                                             {**self.good, "frames": 1})[1], ["frame positions 2 -> 1"])
        self.assertEqual(coverage.difference(self.earlier, {"status": "refused"})[0], "lost-load")

    def test_no_unknowns_or_refusals_are_successes(self):
        for status in ("timeout", "parse", "selector", "refused", "host-error", "load-error", "unknown",
                       "unspecified", "unmapped-sites", "unmapped-output"):
            with self.subTest(status=status):
                row = {"switch": self.earlier, "current": {"status": status}}
                verdict = coverage.classify(self.case, row, {"status": "agrees"}, ["switch"])
                self.assertTrue(verdict["blocking"])
        self.assertEqual(coverage.difference({"status": "unknown"}, self.good)[0], "unknown")
        self.assertEqual(coverage.difference({"status": "refused"}, {"status": "refused"})[0], "not-loaded")

    def test_repair_is_possible_without_waiving_historical_loss(self):
        broken = {"status": "load-error"}
        data = {"switch": self.earlier, "initial": broken, "current": self.good}
        names = ["switch", "initial"]
        row = coverage.classify(self.case, data, {"status": "agrees"}, names)
        self.assertEqual(row["initial_change"], "recovered")
        self.assertFalse(row["blocking"])
        data["current"] = {"status": "unknown"}
        self.assertTrue(coverage.classify(self.case, data, {"status": "agrees"}, names)["blocking"])

    def test_normalization_is_distinct_from_an_omitted_rule(self):
        law = {"status": "program", "names": [("equation", "Cancel")]}
        output = {"status": "header", "counts": {"normal-cancel": 1}}
        self.assertEqual(coverage.difference(law, output)[0], "normalizer-only")
        self.assertEqual(coverage.difference(self.earlier, output)[0], "emptied")

    def test_negative_control_remains_visible(self):
        case = coverage.Case("tests/tcalc/modules/gslt/refused_import.module", "default", "")
        _, why, detail = coverage.control(case)
        row = {"switch": self.earlier, "current": {"status": "import", "reason": why, "error": detail + ")"}}
        verdict = coverage.classify(case, row, {"status": "agrees"}, ["switch"])
        self.assertEqual(verdict["control"], "expected-invalid")
        self.assertIn("lost-load", verdict["blocking"])

    def test_missing_and_duplicate_rows(self):
        with tempfile.TemporaryDirectory() as d, contextlib.redirect_stdout(io.StringIO()):
            out = Path(d)
            record = {"key": self.case.key, "switch": self.earlier, "current": self.good}
            raw = out / "initial.jsonl"
            (out / "catalog.jsonl").write_text(json.dumps({"file": self.case.file, "status": "agrees"}))
            raw.write_text(json.dumps(record))
            self.assertEqual(coverage.report(out, [self.case], ["switch"]), 0)
            raw.write_text("")
            self.assertNotEqual(coverage.report(out, [self.case], ["switch"]), 0)
            raw.write_text((json.dumps(record) + "\n") * 2)
            with self.assertRaises(ValueError):
                coverage.report(out, [self.case], ["switch"])


if __name__ == "__main__":
    unittest.main()
