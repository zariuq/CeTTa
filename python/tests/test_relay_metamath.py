import unittest

from cetta import Callback, Engine, Symbol
from cetta.metamath import interpret_return


class MetamathServiceTests(unittest.TestCase):
    def test_return_classification(self):
        self.assertEqual(interpret_return(0, "verified, 19 objects\n", ""),
                         (Symbol("Verified"), 19))
        self.assertEqual(interpret_return(0, "accepted, 19 objects, 1 incomplete proof(s): x\n", ""),
                         (Symbol("Incomplete"), 19, 1))
        for code, text, err in [(-9, "", ""), (0, "verified", ""), (1, "at 7: error", ""),
                                (1, "at 3:2: [code #7] [tag includeLimit] limit", ""),
                                (0, "verified, 3 objects\n", "diagnostic")]:
            self.assertEqual(interpret_return(code, text, err), Symbol("Unavailable"))

    def test_wrong_document_and_wrong_authority(self):
        with Engine(language="relay") as engine:
            engine.import_("relay_metamath")

            def answer(key):
                return Symbol("CheckedBy"), "verifier", "other", (Symbol("Verified"), 10)

            handle = engine.register_callback("host:check", Callback(answer, 1))
            for name, key in [("verifier", "input"), ("unrelated", "other")]:
                self.assertEqual(engine.call("mm:verified", handle, name, key).to_python(),
                                 [(Symbol("Unresolved"), key, Symbol("WrongReceipt"))])


if __name__ == "__main__":
    unittest.main()
