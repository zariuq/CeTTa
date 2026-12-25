"""Direct and retained Relay calls use the same evaluator."""
import gc
import unittest

from cetta import Callback, Engine, Symbol


class RelayTests(unittest.TestCase):
    def test_document_names_follow_the_same_demand_rules_as_eval(self):
        with Engine(language="relay") as e:
            self.assertEqual(e.run("""
                !(bind! &v 1)
                !(quote &v)
                (= (observed) &v)
                !(observed)
                !(bind! &v 2)
                !(observed)
            """).to_python(), [(), Symbol("&v"), 1, (), 2])
            self.assertEqual(e.run("!(quote &v) !(bind! &v 3) !(observed)").to_python(),
                             [Symbol("&v"), (), 3])
            self.assertEqual(e.eval("(quote &v)").to_python(), [Symbol("&v")])
            self.assertEqual(e.eval("(observed)").to_python(), [3])

    def test_entered_provider_advances_and_closes_without_replay(self):
        events = []

        def replies():
            try:
                for n in (2, 3, 5):
                    events.append(n)
                    yield n
            finally:
                events.append("closed")

        with Engine(language="relay") as e:
            e.register_callback("host:replies", Callback(replies, 0, generator=True))
            with e.query("(host:replies)") as q:
                self.assertEqual(next(q).to_python(), 2)
                self.assertEqual(events, [2])
            self.assertEqual(events, [2, "closed"])
            self.assertEqual(sorted(e.eval("(host:replies)").to_python()), [2, 3, 5])
            self.assertEqual(events, [2, "closed", 2, 3, 5, "closed"])

    def test_host_calls_require_an_effectful_context(self):
        with Engine(language="relay") as e:
            events = []
            def observe(n):
                events.append(n)
                return n + 1

            e.register_callback("host:observe", Callback(observe, 1))
            refusal = e.eval("(reify (host:observe 3))").to_python()[0]
            self.assertEqual(refusal[-1], Symbol("ReadOnlyEffect"))
            self.assertEqual(events, [])
            result = e.eval("(let $h (work:live (host:observe 3)) (take $h 1))")
            self.assertEqual(result.to_python(), [(Symbol("Page"), (4,), Symbol("complete"))])
            self.assertEqual(events, [3])

    def test_journal_rechecks_dependent_replies_without_reentering_provider(self):
        requests = []

        def observe(n):
            requests.append(n)
            return (Symbol("Refl"), n)

        request = "(AskFor Nat (fn i Nat (Id Nat i i)) Nat (succ zero) " \
                  "(fn p (Return Nat (fn i Nat (Id Nat i i)) Nat zero)))"
        with Engine(language="relay") as e:
            e.import_("history")
            e.eval("(import! &self effects (AskFor Return))")
            h = e.register_callback("host:answer", Callback(observe, 1))
            p = e.parse(request)
            recording = e.call("history:record", h, p)[0].to_python()
            self.assertEqual(requests, [(Symbol("succ"), Symbol("zero"))])
            self.assertEqual(e.call("history:replay", p, recording).to_python(),
                             [(Symbol("Replayed"), (Symbol("Result"), Symbol("zero")))])
            self.assertEqual(len(requests), 1)
        with Engine(language="relay") as e:
            e.import_("history")
            e.eval("(import! &self effects (AskFor Return))")
            p = e.parse(request)
            self.assertEqual(e.call("history:replay", p, recording).to_python(),
                             [(Symbol("Replayed"), (Symbol("Result"), Symbol("zero")))])
            # A recorded expression is never a request to execute it.
            tag, ((saw, n, _),), answer = recording
            forged = (tag, ((saw, n, (Symbol("add-atom"), Symbol("&self"), Symbol("intrusion"))),), answer)
            self.assertEqual(e.call("history:replay", p, forged)[0].to_python()[0], Symbol("ChangedOutcome"))
            self.assertEqual(e.eval("(match &self intrusion seen)").to_python(), [])

    def test_failed_service_is_not_silence(self):
        def fail():
            raise RuntimeError("failed service")

        with Engine(language="relay") as e:
            e.register_callback("host:failure", Callback(fail, 0))
            with self.assertRaisesRegex(RuntimeError, "failed service"):
                e.eval("(host:failure)")
            self.assertEqual(e.eval("(+ 4 5)").to_python(), [9])

    def test_scoped_function_and_judgment(self):
        with Engine(language="relay") as e:
            self.assertEqual(e.eval("((fn x (* x x)) 5)").to_python(), [25])
            self.assertEqual(e.eval("(type:normal (App (fn x Nat x) zero))").to_python(),
                             [(Symbol("Normal"), Symbol("Nat"), Symbol("zero"))])
            self.assertEqual(e.eval("(type:infer (add-atom &self bad))")[0].to_python()[0],
                             Symbol("Residual"))
            self.assertEqual(e.eval("(match &self bad yes)").to_python(), [])

    def test_ready_operands_are_not_executed(self):
        with Engine(language="relay") as e:
            e.run("(= (identity $x) $x) (= (code) 9)")
            datum = e.expression(Symbol("code"))
            self.assertEqual(e.eval("(identity (code))").to_python(), [9])
            self.assertEqual(e.call("identity", datum).to_python(), [(Symbol("code"),)])
            with e.query_call("identity", datum) as q:
                self.assertEqual(q.to_python(), [(Symbol("code"),)])

    def test_fair_infinite_prefix(self):
        with Engine(language="relay") as e:
            e.run("(= (loop) (loop)) (= (ints $n) (amb $n (ints (+ $n 1))))")
            with e.query("(amb (loop) (ints 5))") as q:
                self.assertEqual(q.step(0).state, "paused")
                first = q.batch(4)
                self.assertEqual(q.batch(3).to_python(), [9, 10, 11])
        gc.collect()
        self.assertEqual(first.to_python(), [5, 6, 7, 8])

    def test_world_and_occurrences(self):
        with Engine(language="relay") as e:
            e.run("!(bind! &cell (world:new (quote (red red)))) "
                  "!(bind! &rule (world:grant &cell (quote (Rule (take red) blue)))) "
                  "!(bind! &p (propose &rule))")
            self.assertEqual(e.eval("(preview &p)").to_python(), [(Symbol("blue"),)])
            self.assertEqual(e.eval("(commit &rule &p)").to_python(),
                             [(Symbol("Committed"), (Symbol("blue"),))])
            self.assertEqual(e.eval("(commit &rule &p)").to_python(), [Symbol("spent")])
            self.assertEqual(e.eval("(world:facts &cell)").to_python(),
                             [(Symbol("red"), Symbol("blue"))])

    def test_prelude_import(self):
        with Engine(language="relay") as e:
            e.import_("relay")
            self.assertEqual(e.eval("(relay:map (fn x (+ 1 x)) (quote (1 2 3)))").to_python(),
                             [(2, 3, 4)])


if __name__ == "__main__":
    unittest.main()
