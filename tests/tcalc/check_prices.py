#!/usr/bin/env python3
"""Check prices on the ordinary module compiler's transforms.

Run with CETTA WORK. Every program is priced by gslt:prices in MeTTa.
Compare known answers, source firings and final funds independently.
"""

import argparse
from collections import Counter
import json
import operator
from pathlib import Path
import subprocess
import tempfile

from check_petta_definition import Writer, atoms_of
from guest_transform import run, verify
from transform_program import ROOT, check_program, trees


INFERENCES = '(inferences (purse 1)) (inferences (bill 1))'
REPLENISH = """
(transform replenish (take (voucher $id $credit)) (read (purse $id empty))
  (make (topup $id $credit)))"""


def show(term):
    return term if isinstance(term, str) else "(" + " ".join(map(show, term)) + ")"


def balance(stack):
    """Read the block ranks without performing the program's debit algorithm."""
    amount = 0
    while stack != "empty":
        binder, (apply, k, rank, stack) = stack
        assert apply == "@apply" and binder == k + "."
        weight = 1
        while True:
            z, (s, body) = rank
            if body == z[:-1]:
                break
            call, succ, rank = body
            assert call == "@apply" and s == succ + "."
            weight = 2 * weight + 1
        amount += weight
    return amount


def purse(outcome, name="q"):
    [stack] = [row[2] for row in outcome if row[:2] == ["purse", name]]
    return balance(stack)


def bills(outcome, name="q"):
    return Counter((json.loads(row[2]), int(row[3])) for row in outcome if row[:2] == ["bill", name])


def messages(outcome, name="q"):
    return [row[2] for row in outcome if row[:2] == ["account", name]]


def answers(outcomes, paid=True):
    return [(show(row[1]), out) for out in outcomes
            for row in (messages(out) if paid else out) if row[0] == "answer"]


class Checks:
    def __init__(self, cetta, directory):
        self.binary, self.directory = cetta, directory
        amounts = [*range(151), 255, 256, 511, 512, 10**9]
        self.metta(f'''!(let $words (map-atom {show(list(map(str, amounts)))} $n
           (gslt:format "{{}} {{}} {{}}" $n (gslt:fund $n) (gslt:topup $n)))
           (fs:write {self.path("funds")} (str:join "\\n" $words)))''')
        self.fund, self.credit = {}, {}
        for line in (directory / "funds").read_text().splitlines():
            n, seed, topup = trees(line)
            assert balance(seed) == int(n)
            self.fund[int(n)], self.credit[int(n)] = show(seed), show(topup)
        assert sorted(self.fund) == amounts and len(self.fund[10**9]) < 20000

    def path(self, file):
        return json.dumps(str(self.directory / file))

    def metta(self, code, host="petta"):
        imports = '!(import! &self "lib/tcalc_gslt_transform.metta")\n!(import! &self fs)\n'
        r = subprocess.run([self.binary, "--lang", host, "--profile", "extended",
                            "--no-results", "-e", imports + code],
                           text=True, capture_output=True, timeout=180, cwd=ROOT)
        assert r.returncode == 0 and not r.stderr, (r.returncode, r.stdout[-300:], r.stderr[-500:])
        return r.stdout

    def compile(self, page, entry, actions=INFERENCES):
        stem = Path(page).stem
        plain, priced = f"{stem}.plain", f"{stem}.priced"
        log = self.metta(f'''
!(let $p (gslt:compile-transform "{page}" "{entry}" LNil)
   (case $p
    (((Compiled $rules $frames $text)
      (let* (($identity (gslt:prices $p LNil))
             ($_ (if (== $identity $p) (fs:write {self.path(plain)} $text) (println! changed)))
             ($paid (gslt:prices $p (gslt:tuple-list ({actions})))))
       (case $paid
        (((Compiled $r $c $body) (fs:write {self.path(priced)} $body))
         ($bad (println! $bad))))))
     ($other (println! $other)))))''')
        assert not log, log[:500]
        before, after = [(self.directory / path).read_text() for path in (plain, priced)]
        check_program(before, page, entry)
        check_program(after, page, entry + ".prices")
        return before, after

    def prices(self, text, policy, host="petta"):
        log = self.metta(f'''
!(case (gslt:prices (Compiled 1 0 {json.dumps(text)}) (gslt:tuple-list ({policy})))
  (((Compiled $r $c $body) (fs:write {self.path("charged")} $body))
   ($bad (println! $bad))))''', host)
        assert not log, log[:500]
        return (self.directory / "charged").read_text()

    def run(self, program, state):
        source = self.directory / "run.tcalc"
        source.write_text(f"(budget 60000000)\n{program}\n{state}\n")
        result = subprocess.run([self.binary, "--lang", "tcalc", source],
                                text=True, capture_output=True, cwd=ROOT, timeout=75)
        assert not result.returncode and not result.stderr, (result.stderr[:500], state[:300])
        forms = trees(result.stdout)
        end = forms[-1]
        assert end[0] == "explored" and ["finished", "true"] in end and ["cycle", "false"] in end, end
        self.states = int(next(row[1] for row in end[1:] if row[0] == "states"))
        self.work = int(next(row[1] for row in end[1:] if row[0] == "work"))
        return [row[1:] for row in forms if row[0] == "outcome"]

    def ask(self, program, question, units, extra=""):
        outcomes = self.run(program, f"(account q {question}) (purse q {self.fund[units]}) {extra}")
        assert outcomes
        for out in outcomes:
            spent = sum(n * count for (_, n), count in bills(out).items())
            assert spent + purse(out) == units, (units, spent, out)
        return outcomes

    def compare(self, plain, paid, question, result, price, funds, occurrences=None):
        expected = [result]
        assert [x for x, _ in answers(self.run(plain, question), False)] == expected, question
        work = [self.work]
        if occurrences is not None:
            path = run(self.binary, plain, question, 60000000, record=True, limit=75)
            assert path.answer == result and not verify(self.binary, plain, question, path, 60000000, limit=75), path
            visited = Counter({k: n for k, n in path.used.items() if not k.startswith("search.") and k != "await"})
            assert visited == occurrences and sum(visited.values()) == price, (visited, occurrences)
        if price is None:
            price = self.states - 1
            funds = [price, *funds]
        for n in funds:
            good = answers(self.ask(paid, question, n))
            assert [x for x, _ in good] == expected, question
            assert n - purse(good[0][1]) == price, (price, bills(good[0][1]))
            if occurrences is not None:
                assert bills(good[0][1]) == Counter({(k, 1): v for k, v in occurrences.items()})
            work.append(self.work)
        assert not answers(self.ask(paid, question, price - 1)), question
        return work

    def visibility(self):
        invalid = ["(absent (purse $p $b))", "(any (right $p $r))", "(count 0 (bill $i $n $v))",
                   "(collect (x. x) $all)", "(query $x)", "(count 1 (x. (x 1)))",
                   "(any (x. (y. (x y))))", "(absent (@apply $f a))", "(absent (@ $x))",
                   "(absent ($h $x))", "(read $a)", "(take (coin $i))",
                   "(make (await (x. (clauses (collect (p. p) x)))))",
                   "(make (await (take (x)) (make (y))))", "(make (* (@ (whenever (take (x))))))"]
        commands = []
        for i, clause in enumerate(invalid):
            program = f"(step one) (transform work (take (job))) (transform leak{i} (take (go)) {clause})"
            commands.append(f'!(println! (gslt:prices (Compiled 2 0 {json.dumps(program)}) '
                            '(LCons ("work" (purse 1)) LNil)))')
        for action in ['none (bill 1)', '"unknown" (purse 1)', '"work" (purse -1)', '"work" (purse 1.5)',
                       '"work" (right 1)', '"work" (bill 0)']:
            commands.append('!(println! (gslt:prices (Compiled 1 0 "(step one) (transform work (take (job)))") '
                            f'(LCons ({action}) LNil)))')
        commands.extend(['!(println! (gslt:fund -1))', '!(println! (gslt:topup 0.1))'])
        for text in ["(transform work (take (job)))", "(step one) (transform work (take) (make (job)))",
                     "(step one) (space set) (transform work (take (job)))",
                     "(step one) (collection account bag) (transform work (take (job)))",
                     "(step one) (normal-carrier purse bag) (transform work (take (job)))"]:
            commands.append(f'!(println! (gslt:prices (Compiled 1 0 {json.dumps(text)}) '
                            '(LCons ("work" (bill 1)) LNil)))')
        diagnostics = trees(self.metta("\n".join(commands)))
        assert len(diagnostics) == len(commands) and all(f[0] == "gslt:invalid" for f in diagnostics), diagnostics
        assert all(f'"leak{i}"' in show(f) for i, f in enumerate(diagnostics[:len(invalid)])), diagnostics
        print(f"{len(diagnostics)} invalid pricing cases including every region observer and dynamic code")

    def resources(self):
        raw = '''(step one)
(transform "use" (take (start $price_id)) (any (x. (data x))) (count 2 (x. (data x)))
  (collect (v. (data v)) $rows) (make (result $price_id $rows)))'''
        policy = '("use" (purse 2)) ("use" (right "read")) ("use" (bill 3))'
        paid = self.prices(raw, policy)
        assert self.prices(raw, policy, "he") == paid
        state = '(account q (start 7)) (account q (data 1)) (account q (data 2)) (account other (data 3))'
        for right, n, more, ok in [(False, 2, 0, False), (True, 1, 0, False), (True, 1, 1, True),
                                    (True, 2, 0, True), (True, 10**9, 0, True)]:
            extra = (' (right q "read")' if right else '') + (f' (topup q {self.credit[more]})' if more else '')
            [out] = self.run(paid, f'{state} (purse q {self.fund[n]}) (right other "read"){extra}')
            assert purse(out) == n + more - 2 * ok and bills(out) == Counter({("use", 3): int(ok)}), out
            assert (["right", "q", '"read"'] in out) == right
            assert (["result", "7", ["bag", "1", "2"]] in messages(out)) == ok, out
        # The amount of a price and the balance are independent. Compare
        # quotients and remainders rather than another implementation of debit.
        step = "(step one) (transform tick (take (go)) (make (go)))"
        for fee in (1, 2, 3, 5, 9, 17, 100, 255):
            p = self.prices(step, f'("tick" (purse {fee})) ("tick" (bill {fee}))')
            assert len(p) < 2000
            for amount in (0, 1, 6, 11, 40, 150, 511):
                [out] = self.ask(p, "(go)", amount)
                assert (sum(bills(out).values()), purse(out)) == divmod(amount, fee), (fee, amount, out)
        # Resume a saved closed store by adding a single deposit.
        p = self.prices(step, '("tick" (purse 1)) ("tick" (purse 2)) ("tick" (bill 3))')
        [paused] = self.ask(p, "(go)", 5)
        [resumed] = self.run(p, " ".join(map(show, paused)) + f" (topup q {self.credit[4]})")
        assert purse(paused) == 2 and purse(resumed) == 0 and bills(resumed) == Counter({("tick", 3): 3})
        # A binder selected by take is part of the atom. The transform
        # name and the quoted result both contain punctuation.
        label = "Go(inside)$arg"
        raw = f'(step one) (transform "{label}" (take (x. (go x))) (make (went "(price:node)")))'
        paid = self.prices(raw, f'("{label}" (bill 2))')
        assert trees(paid)[1][1] == json.dumps(label)
        [out] = self.run(paid, "(account q (z. (go z)))")
        assert messages(out) == [["went", '"(price:node)"']] and bills(out) == Counter({(label, 2): 1})
        # Right and bill actions do not require a purse.
        p = self.prices("(step one) (transform x (take (a)) (make (b)))",
                        '("x" (bill 7)) ("x" (right "key"))')
        [out] = self.run(p, '(account q (a)) (right q "key")')
        assert messages(out) == [["b"]] and bills(out) == Counter({("x", 7): 1})
        print("Purses, rights, bills, scoped collection, 56 independent debit checks and a billion-unit purse")

    def negative(self):
        _, paid = self.compile("tests/tcalc/priced_questions.module", "Questions")
        for call, names, final in [
            ('other ("A")', "Other Attempt", "answer"),
            ('other ("B")', "Other Attempt Succeed", "failed"),
            ('outside ("A")', "Outside Through First Through Second Hit", "failed"),
            ('outside ("B")', "Outside Through", "answer"),
        ]:
            goal = f"(goal ({call}) (@ (answer yes)))"
            expected = Counter((s, 1) for s in names.split())
            [out] = self.ask(paid, goal, sum(expected.values()))
            assert bills(out) == expected and messages(out)[0][0] == final, out
            [short] = self.ask(paid, goal, sum(expected.values()) - 1)
            assert messages(short)[0][0] == "try" and purse(short) == 0, short
            [resumed] = self.run(paid + REPLENISH,
                 f"(account q {goal}) (purse q {self.fund[1]}) (voucher q {self.credit[sum(expected.values()) - 1]})")
            assert bills(resumed) == expected and messages(resumed)[0][0] == final, resumed
        query = '(goal (missing ("A")) (@ (answer wrong)))'
        [stopped] = self.ask(paid, query, 8)
        assert messages(stopped)[0][0] == "try" and bills(stopped) == Counter({("Missing", 1): 1, ("Loop", 1): 7})
        # Issue two genuinely fresh purses in a single firing. Both searches
        # can advance in either order. The looping one cannot spend the surplus.
        init = f'''(transform issue (take (begin)) (fresh $a) (fresh $b)
          (make (owner first $a) (owner second $b)
            (account $a (goal (other ("A")) (@ (answer yes)))) (purse $a {self.fund[5]})
            (account $b {query}) (purse $b {self.fund[3]})))'''
        [out] = self.run(paid + init, "(begin)")
        owners = {k: v for h, k, v, *_ in out if h == "owner"}
        a, b = owners["first"], owners["second"]
        assert a != b and purse(out, a) == 3 and purse(out, b) == 0
        assert messages(out, a) == [["answer", "yes"]] and messages(out, b)[0][0] == "try"
        assert bills(out, b) == Counter({("Missing", 1): 1, ("Loop", 1): 2})
        print("Negative calls, failed premises, replayed prefix, resumed obligations and two fresh purses")

    def arithmetic(self):
        plain, paid = self.compile("langdef/definitions/ho/BinArithText.module", "ArithText")
        cases = [(0, 5), (17, 25), (123, -45), (-7, 3), (12, 12)]
        # These deterministic calls have only source steps. Independently
        # count the plain path and check every projected answer numerically.
        for op, fn in [("zAdd", operator.add), ("zMul", operator.mul), ("zSub", operator.sub), ("zXor", operator.xor)]:
            for x, y in cases:
                goal = f'(goal ({op} {Writer.number(x)} {Writer.number(y)} $r) (@ (answer $r)))'
                self.compare(plain, paid, goal, Writer.number(fn(x, y)), None, [150])
        print("20 binary arithmetic calls agreed at exact and generous funding, each blocked one unit short")

    def lambdas(self):
        plain, paid = self.compile("tests/tcalc/modules/gslt/FullLambda.module", "FullLambda",
                                   '("Beta" (purse 1)) ("Beta" (bill 1))')

        def ask(term):
            return f'(focus "Term" (e. {term}) (r. (@ (answer (@apply r unit)))))'

        self.compare(plain, paid, ask('("App" ("Lam" (x. x)) ("Ok"))'), '("Ok")', 1, [1, 5])
        term = '("Lam" (x. ("App" ("Lam" (y. x)) ("Err"))))'
        [(_, out)] = answers(self.ask(paid, ask(term), 5))
        [[_, [_, [binder, result]]]] = messages(out)
        assert binder == result + "." and purse(out) == 4
        w = '("Lam" (x. ("App" x x)))'
        again = '(transform repeat (take (account $id (answer $x))) (make (account $id ' + ask("$x") + ')))'
        outcomes = self.ask(paid + again, ask(f'("App" {w} {w})'), 6)
        assert max(sum(bills(o).values()) for o in outcomes) == 6 and not answers(outcomes)
        print("Beta under binders, free focus movement and bounded self-application")

    def language(self, dialect, truth):
        plain, paid = self.compile(f"langdef/definitions/ho/{dialect}.module", "Language")
        word, end = f'("Basic" ("Place" ("Word" ("{truth}"))))', '("Void") ("Do" ("Done"))'
        inputs = [
            ('truth ("tt") $a', '$a', word, 1),
            (f'leaf {end} $r', '$r', '("End")', 1),
            (f'leaf ("Void") ("Choose" {word} ("End") ("Fail")) $r', '$r', '("End")', 2),
            (f'goes {end} $r', '$r', '("End")', 10),
            (f'runs {end} $w $r $s', '($w $r $s)', '(("Void") ("End") ("Fail"))', 11),
        ]
        for call, output, result, cost in inputs:
            goal = f'(goal ({call}) (@ (answer {output})))'
            expected = None
            if call.startswith(("goes ", "runs ")):
                # The indexed search visits Equalities twice, once apiece
                # for Splits and Binds. Its failed branch still costs money.
                expected = Counter(Goes=2, GoesOn=1, Finished=1, Stays=1, Equalities=2, Splits=1, Binds=1)
                expected["Reads" if dialect == "PeTTa" else "Forms"] = 1
                if call.startswith("runs "):
                    expected["Ends"] = 1
            work = self.compare(plain, paid, goal, result, cost, [cost, 40, 80], expected)
            print(f"{dialect} {call.split()[0]} paid {cost}, engine work (plain, exact, 40, 80) {work}", flush=True)
        if dialect == "PeTTa":
            source = self.directory / "spin.metta"
            source.write_text("(= (spin) (spin))\n!(spin)\n")
            forms = Writer({"="}).forms(atoms_of(self.binary, source))
            goal = f'(goal (runs ("Void") ("Do" {forms}) $w $r $s) (@ (answer $r)))'
            before = self.ask(paid, goal, 1)
            after = self.run(paid + REPLENISH,
                         f"(account q {goal}) (purse q {self.fund[1]}) (voucher q {self.credit[2]})")
            for n, rows in [(1, before), (3, after)]:
                assert rows and not answers(rows)
                assert all(purse(o) == 0 and sum(bills(o).values()) == n for o in rows)
            print("Recursive PeTTa input paused after one source firing and again after two more")
            self.dereference(plain, paid)

    def dereference(self, plain, paid):
        # Exercise an actual recursive premise in the compiled definition.
        # DerefBound follows a binding for this non-built atom. Changing
        # only its right side produces a direct cycle in that relation.
        nil = '("Basic" ("Nil"))'
        marked = f'("Value" {nil})'

        def lookup(rhs):
            return f'(goal (deref ("Pair" {marked} {rhs} ("NoPairs")) {marked} $r) (@ (answer $r)))'

        self.compare(plain, paid, lookup(nil), nil, 4, [4, 6])
        loop = lookup(marked)
        start = f"(account q {loop}) (purse q {self.fund[4]})"
        for count, rows in [(2, self.ask(paid, loop, 4)),
                            (3, self.run(paid + REPLENISH, start + f" (voucher q {self.credit[2]})"))]:
            assert not answers(rows)
            expected = Counter({("DerefBound", 1): count, ("BoundHere", 1): count})
            [out] = [o for o in rows if bills(o) == expected]
            assert purse(out) == 0 and messages(out)[0][0] == "try"
            assert "(deref " in show(messages(out)[0])
        print("A cyclic PeTTa dereference paused after two passes and resumed for exactly one more")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=args.work.resolve(), prefix="prices-") as work:
        checks = Checks(args.binary.resolve(strict=True), Path(work))
        checks.visibility()
        checks.resources()
        checks.lambdas()
        checks.negative()
        checks.arithmetic()
        checks.language("PeTTa", "true")
        checks.language("HE", "True")


if __name__ == "__main__":
    main()
