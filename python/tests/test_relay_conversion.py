"""An external verdict is scoped to the installed, live checker."""
import sys
import unittest

from cetta import Engine, EvaluationError, Symbol
from cetta.conversion import Conversion


class ConversionTests(unittest.TestCase):
    def test_receipt_and_revocation(self):
        cmd = [sys.executable, "-c",
               "import sys; [print('Unresolved') for line in sys.stdin]"]
        with Engine(language="relay") as engine:
            checker = Conversion(engine, cmd, "probe", timeout=10)
            blocked = engine.eval("(reify (host:conversion ()))").to_python()[0]
            self.assertEqual(blocked[-1], Symbol("ReadOnlyEffect"))
            self.assertEqual(checker.invocations, 0)
            a = (Symbol("Compare"), 0, 4, Symbol("Nat"), Symbol("zero"), Symbol("zero"))
            result = checker.verify(engine, [a, "a string"]).to_python()[0]
            self.assertEqual(result[:2], (Symbol("Audited"), "probe"))
            self.assertEqual(result[2][0][2], Symbol("Unresolved"))
            self.assertEqual(result[2][1], Symbol("Outside"))
            checker.withdraw()
            self.assertEqual(checker.verify(engine, [a]).to_python(), [Symbol("Unavailable")])
            self.assertEqual(checker.invocations, 1)

    def test_eta_beneath_neutral_application(self):
        with Engine(language="relay") as engine:
            def check(endpoint):
                request = f"""(type:check
                    (fn f (Pi n Nat Nat) (fn P (Pi g (Pi n Nat Nat) (Sort 0))
                       (fn x (App P f) x)))
                    (Pi f (Pi n Nat Nat) (Pi P (Pi g (Pi n Nat Nat) (Sort 0))
                       (Pi x (App P f) (App P (fn y Nat (App f {endpoint})))))))"""
                return engine.eval(request).to_python()[0][0]
            self.assertEqual(check("y"), Symbol("Checked"))
            self.assertEqual(check("(succ y)"), Symbol("Rejected"))

    def test_admission_reuses_no_answers_or_fuel(self):
        def read(engine, budget):
            try:
                return engine.eval("(type:normal (Ref state))", fuel=budget).to_python()
            except EvaluationError as failure:
                self.assertEqual(failure.status, "fuel-exhausted")
                self.assertEqual(failure.answers.to_python(), [])
                return None

        decl = "(: state (Definition Nat zero))"
        changed = "(: state (Definition Nat (succ zero)))"
        with Engine(language="relay") as warm:
            warm.run(decl)
            expected = read(warm, -1)
            lo, hi = 0, 1
            while read(warm, hi) is None:
                lo, hi = hi, hi * 2
            while lo + 1 < hi:
                mid = (lo + hi) // 2
                if read(warm, mid) is None:
                    lo = mid
                else:
                    hi = mid
            for budget in range(hi+2):
                with Engine(language="relay") as cold:
                    cold.run(decl)
                    prior = read(cold, budget)
                    self.assertEqual(prior, expected if budget >= hi else None)
                    self.assertEqual(prior, read(warm, budget))
                    self.assertEqual(read(cold, -1), expected)
            warm.run(f"!(remove-atom &self (quote {decl}))")
            self.assertEqual(read(warm, -1)[0][:2], (Symbol("Residual"), Symbol("unknown-definition")))
            warm.run(changed)
            self.assertEqual(read(warm, -1)[0][2], (Symbol("succ"), Symbol("zero")))
            warm.run(f"!(remove-atom &self (quote {changed}))")
            warm.run(decl)
            self.assertEqual(read(warm, -1), expected)

    def test_bad_reply(self):
        for command in ["print('Established')", "print('Established\\nUnknown')",
                        "print('Established\\nEstablished'); exit(3)"]:
            with Engine(language="relay") as engine:
                checker = Conversion(engine, [sys.executable, "-c", command], "probe", timeout=10)
                result = checker.verify(engine, [Symbol("one"), Symbol("two")]).to_python()
                self.assertEqual(result, [Symbol("Unavailable")])

    def test_disagreeing_identity(self):
        with Engine(language="relay") as engine:
            engine.import_("relay_conversion")
            call = '(conv:audit (fn batch (Compared "other" ())) "probe" ())'
            self.assertEqual(engine.eval(call).to_python(),
                             [Symbol("WrongAuthority")])


if __name__ == "__main__":
    unittest.main()
