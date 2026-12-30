import gc
import unittest

from cetta import CettaError, Engine, Symbol


class PrologTests(unittest.TestCase):
    def test_hidden_obligations_and_private_witnesses(self):
        for language in ("he", "petta"):
            with self.subTest(language=language), Engine(language=language) as engine:
                api = engine.library("lib_prolog", "prolog")
                db = api.open(Symbol("swi")).one()

                def row(goal):
                    one, = api.answers(db, engine.parse(goal), Symbol("ok")).one().to_python()
                    return one

                plain = (Symbol("prolog:answer"), Symbol("ok"))
                self.assertEqual(row("(, (dif $x ban) (, (dif $x 1) garbage_collect))"), plain)
                self.assertEqual(row("(, (freeze $x true) (= $x 2))"), plain)
                unresolved = row("(, (dif $x ban) undefined)")
                self.assertEqual(unresolved[0], Symbol("prolog:conditional"))
                self.assertEqual(unresolved[2], ())
                self.assertEqual(unresolved[3], (Symbol(":"), Symbol("system"), Symbol("undefined")))
                combined = row("(, (dif $x ban) (, (freeze $x fail) garbage_collect))")
                self.assertEqual(combined[0], Symbol("prolog:conditional"))
                _, different, (_, frozen, _) = combined[2]
                self.assertEqual(different[0], Symbol("dif"))
                self.assertEqual(frozen[0], Symbol("freeze"))
                self.assertEqual(different[1], frozen[1])
                self.assertEqual(row("true"), plain)
                self.assertTrue(api.close(db).one().as_bool())

    def test_scoped_restriction_outlives_both_owners(self):
        for language in ("he", "petta"):
            with self.subTest(language=language), Engine(language=language) as engine:
                api = engine.library("lib_prolog", "prolog")
                db = api.open(Symbol("swi")).one()
                x = engine.variable("x")
                goal = (Symbol("dif"), x, Symbol("ban"))
                value = (Symbol("pair"), x, x)
                answer = api.answers(db, goal, value).one()
                # The same spelling from another scope is independent.
                other = engine.variable("x")
                plain, = api.answers(db, goal, other).one().to_python()
                self.assertEqual(plain[0], Symbol("prolog:answer"))
                self.assertTrue(api.close(db).one().as_bool())
            gc.collect()
            row, = answer.to_python()
            tag, pair, goals, condition = row
            self.assertEqual(tag, Symbol("prolog:conditional"))
            self.assertEqual(pair[0], Symbol("pair"))
            self.assertEqual(pair[1], pair[2])
            self.assertEqual(goals[1], (Symbol("dif"), pair[1], Symbol("ban")))
            self.assertEqual(condition, Symbol("true"))

    def test_cursor_order_and_duplicate_open_projection(self):
        with Engine() as engine:
            api = engine.library("lib_prolog", "prolog")
            db = api.open(Symbol("swi")).one()
            goal = engine.parse("(| true (| undefined undefined))")
            ok = Symbol("ok")
            success = (Symbol("prolog:answer"), ok)
            open_row = (Symbol("prolog:conditional"), ok, (),
                        (Symbol(":"), Symbol("system"), Symbol("undefined")))
            expected = (success, open_row, open_row)
            self.assertEqual(api.answers(db, goal, ok).one().to_python(), expected)
            self.assertEqual(api.query(db, goal, ok).one().to_python(),
                             (Symbol("prolog:conditional-answers"), expected))
            self.assertTrue(api.begin(db, goal, ok).one().as_bool())
            self.assertEqual(api.next(db, 0).one().to_python(), Symbol("prolog:pending"))
            for item in expected:
                self.assertEqual(api.next(db, 4096).one().to_python(), item)
            self.assertEqual(api.next(db, 4096).one().to_python(), Symbol("prolog:done"))
            self.assertTrue(api.close(db).one().as_bool())
            self.assertEqual(api.query(db, goal, ok).one().to_python(),
                             (Symbol("prolog:error"), Symbol("database")))

    def test_occurrences_and_session_isolation(self):
        with Engine() as left, Engine() as right:
            api = left.library("lib_prolog", "prolog")
            other = right.library("lib_prolog", "prolog")
            db = api.open().one()
            you = other.open().one()
            x = left.variable("x")
            fact = (Symbol("word"), Symbol("one"))
            first = api.assertz(db, fact).one()
            second = api.assertz(db, fact).one()
            snapshot = left.space_from_atom(api.clauses(db).one())
            self.assertNotEqual(first, second)
            with self.assertRaises(CettaError):
                other.erase(you, first)
            self.assertTrue(api.erase(db, first).one().as_bool())
            self.assertFalse(api.erase(db, first).one().as_bool())
            self.assertEqual(api.query(db, (Symbol("word"), x), x).to_python(),
                             [(Symbol("one"),)])
            self.assertTrue(api.close(db).one().as_bool())
            self.assertEqual(snapshot.get_atoms().to_python(),
                             [(Symbol(":-"), fact, Symbol("true"))] * 2)
