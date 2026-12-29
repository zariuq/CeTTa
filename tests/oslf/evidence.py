"""Check order proofs and quorum evidence at their public interfaces."""
import argparse
from copy import deepcopy
from itertools import combinations
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from order_model import programs, enumerate_graph, interactions


def run(cmd, *args, stdin=None, status=0):
    p = subprocess.run([*cmd, *args], input=stdin, text=True, capture_output=True, timeout=90)
    assert p.returncode == status, (cmd, args, p.returncode, p.stdout[:400], p.stderr[:400])
    return p


def states(p):
    return int(re.search(r"\(explored \(states (\d+)\)", p.stdout).group(1))


def outcomes(p):
    return [s for s in p.stdout.splitlines() if s.startswith("(outcome")]


def clocks(n):
    return ("(step one)\n(observe outcomes)\n"
            "(transform tick (take (clock $i)) (make (done $i)))\n"
            + "".join(f"(clock {i})\n" for i in range(n)))


class Check:
    def __init__(self, cmd, work, relay):
        self.cmd = cmd
        self.work = work
        self.program = work / "test.tcalc"
        self.proof = work / "order.json"
        self.relay = relay
        self.compiler = [cmd[0], "--quiet", "--lang", "tcalc"] if "--oslf" in cmd else None
        self.checked = 0
        self.kept = 0
        self.parallel_count = 0

    def plain(self, text):
        self.program.write_text(text)
        normal = run(self.cmd, "--run", self.program)
        if self.relay:
            direct = run([self.relay], "--quiet", "--lang", "tcalc", self.program)
            if normal.stdout != direct.stdout:
                # The default host can keep a scoped program in a native
                # space. A probe of that store has a different work cost.
                # For a completed search compare all other observations,
                # then check the full transcript using the core store too.
                if "(finished true)" in normal.stdout and "(finished true)" in direct.stdout:
                    def observations(p):
                        return re.sub(r"\(work \d+\)", "(work)", p.stdout)
                    assert observations(normal) == observations(direct), (text, normal, direct)
                core = run([self.relay], "--quiet", "--lang", "tcalc", "--num-threads", "2", self.program)
                assert normal.stdout == core.stdout, (text, normal, core)
        return normal

    def compare(self, text, fast, proof=None, want=None, groups=None, completed=None):
        normal = self.plain(text)
        facts = json.loads(run(self.cmd, "--ntt", self.program).stdout)
        automatic = self.compiler and (proof is None or proof == facts)
        if proof is None:
            assert (facts["order_proof"] is not None) == fast, (text, facts)
            proof = facts
        self.proof.write_text(proof if isinstance(proof, str) else json.dumps(proof, indent=1))
        actual = run(self.cmd, "--run", self.program, self.proof)
        if fast:
            assert "checked terminating" in actual.stderr, (text, actual)
            assert "(finished true)" in normal.stdout and "(finished true)" in actual.stdout
            assert ("(cycle true)" in normal.stdout) == ("(cycle true)" in actual.stdout)
            assert outcomes(normal) == outcomes(actual), (text, normal, actual)
            self.checked += 1
        else:
            assert "checked terminating" not in actual.stderr, (text, actual)
            assert normal.stdout == actual.stdout, (text, normal, actual)
            self.kept += 1
        if want is not None:
            assert sorted(outcomes(actual)) == sorted(want), (text, want, actual)
        # A checked parallel plan can finish within a budget that
        # interrupts ordinary search. Compare its full answer with
        # the same input explored to completion under a larger budget.
        reference = normal if completed is None else completed
        threaded = self.workers(facts, reference, actual, groups)
        if automatic:
            # One elaboration in the ordinary compiler. It must reach the
            # same judgment as independently supplied valid evidence. With
            # -j the fallback also uses the exact same Transform store.
            scheduled = run(self.compiler, "--oslf-schedule", "-j", "2", self.program)
            assert scheduled.stdout == threaded.stdout, (text, scheduled, threaded)
            assert ("checked terminating" in scheduled.stderr) == fast
            if fast:
                one = run(self.compiler, "--oslf-schedule", self.program)
                assert one.stdout == actual.stdout, (text, one, actual)
        return facts, normal, actual

    def workers(self, facts, normal, serial, groups):
        threaded = run(self.cmd, "--run", self.program, self.proof, "threads=2")
        match = re.search(r"\((\d+) independent groups, team (\d+)\)", threaded.stderr)
        if groups is not None and os.sysconf("SC_NPROCESSORS_ONLN") >= 2:
            assert match and int(match.group(1)) == groups, (facts, threaded)
        if not match:
            assert serial.stdout == threaded.stdout, (facts, serial, threaded)
            return threaded
        assert int(match.group(2)) == 2 and int(match.group(1)) >= 2, match
        assert "(finished true)" in threaded.stdout and "(finished true)" in normal.stdout
        assert ("(cycle true)" in normal.stdout) == ("(cycle true)" in threaded.stdout)
        assert outcomes(normal) == outcomes(threaded), (facts, normal, threaded)
        work = int(re.search(r"\(work (\d+)\)", threaded.stdout).group(1))
        assert work <= facts["budget"]
        # The grouping and its allocation of work are independent of
        # thread count. Include the order of presentation on stdout.
        other = run(self.cmd, "--run", self.program, "threads=4", self.proof)
        assert other.stdout == threaded.stdout, (facts, threaded, other)
        self.parallel_count += 1
        return threaded

    def compiler_modes(self):
        if not self.compiler:
            return
        host = self.compiler

        def ordinary(file, *options, status=0):
            normal = run(host, *options, file, status=status)
            attempt = run(host, "--oslf-schedule", *options, file, status=status)
            assert attempt.stdout == normal.stdout, (options, normal, attempt)
            assert "checked terminating" not in attempt.stderr, (options, attempt)
            if status:
                assert normal.stderr == attempt.stderr

        # A profile can enable as well as disable the certificate. No
        # external proof (or file next to the source) participates.
        self.program.write_text(clocks(14).replace("(step one)", "(step round)"))
        start = set(self.work.iterdir())
        normal = run(host, "--profile", "step=one", self.program)
        checked = run(host, "--oslf-schedule", "--profile", "step=one", self.program)
        assert states(normal) == 16384 and states(checked) == 15
        assert outcomes(checked) == outcomes(normal) and "checked terminating" in checked.stderr
        # A scheduling option cannot add support for an unknown language version.
        unknown = [*host[:-1], "tcalc@99"]
        assert run(unknown, "--oslf-schedule", self.program, status=2).stderr == \
            run(unknown, self.program, status=2).stderr
        assert start == set(self.work.iterdir())
        inputs = Path("examples/oslf/channels.tcalc")
        for n in (1, 2, 4):
            for settings in ("step=all", "step=unique", "observe=run;schedule=rotating",
                             "observe=run", "budget=2", "internal=equational"):
                ordinary(inputs, "--num-threads", str(n), "--profile", settings)
        # A failed wave can still leave enough for a checked serial
        # answer. If both attempts decline, the configured store must
        # see every original occurrence and its entire allowance.
        def work(process):
            return int(re.search(r"\(work (\d+)\)", process.stdout).group(1))

        complete = run(host, inputs)
        thresholds = [work(run(host, "--oslf-schedule", "-j", n, inputs)) for n in ("1", "2")]
        for cap in sorted({k + delta for k in thresholds for delta in (-1, 0, 1)}):
            for n in ("1", "2"):
                options = ("--profile", f"budget={cap}", "-j", n, inputs)
                attempt = run(host, "--oslf-schedule", *options)
                assert work(attempt) <= cap, attempt
                if "checked terminating" in attempt.stderr:
                    assert "(finished true)" in attempt.stdout and outcomes(attempt) == outcomes(complete)
                else:
                    assert attempt.stdout == run(host, *options).stdout
        for options in (("--space-engine", "native"), ("--check", "tcalc.shortcuts=reference"),
                        ("--check", "tcalc.shortcuts=checked"), ("--kernel-stats",),
                        ("--emit-runtime-stats",)):
            ordinary(inputs, *options)
        for file in ("all_proofs.tcalc", "command_sorts.tcalc", "rho_reply.rho", "chr_comm.chr"):
            for n in (1, 2):
                ordinary(Path("tests/tcalc") / file, "-j", str(n))
        ordinary(inputs, "--space-engine", "native", "-j", "2", status=2)
        ordinary(inputs, "--profile", "step=bogus", status=2)
        self.program.write_text("(step one)(transform broken (take (x))")
        ordinary(self.program, status=2)
        run([host[0]], "--lang", "petta", "--oslf-schedule", self.program, status=2)
        print("Transform requested checked schedules and preserved profile and command behavior.")

    def parallel(self):
        for f, n in {"parallel": 6, "channels": 3, "dispatch": 2, "counters": 2}.items():
            text = Path(f"examples/oslf/{f}.tcalc").read_text()
            _, ordinary, serial = self.compare(text, True, groups=n)
            one = run(self.cmd, "--run", self.program, self.proof, "threads=1")
            assert (one.stdout, one.stderr) == (serial.stdout, serial.stderr)
            missing = run(self.cmd, "--run", self.program, "threads=4")
            assert missing.stdout == ordinary.stdout and "independent groups" not in missing.stderr

        for invalid in ("", "0", "-1", "+1", "2x", "2 ", "4294967296", str(2**90)):
            run(self.cmd, "--run", self.program, self.proof, "threads=" + invalid, status=2)
        run(self.cmd, "--run", self.program, "threads=2", self.proof, "threads=4", status=2)

        # No field can serve as a key here. Each pair is a whole
        # connected component and a firing needs both of its inputs.
        joins = ("(step one)(transform left (take (a)(b)) (make (p)))"
                 "(transform right (take (c)(d)) (make (q))) (a)(b)(c)(d)")
        self.compare(joins, True, groups=2, want=["(outcome (p) (q))"])

        # A newly produced read must stay with its writer across the cut.
        live = ("(step one)(transform init (take ready) (make permit))"
                "(transform serve (take task)(read permit) (make ok))"
                "(transform aux (take token) (make seen)) ready task token")
        self.compare(live, True, groups=2, want=["(outcome ok permit seen)"])

        # Repeated occurrences are separate jobs only for independent
        # unary multiset actions. All three outputs must survive.
        repeated = "(step one)(transform consume (take (x $n)) (make (y))) (x a)(x b)(x a)"
        self.compare(repeated, True, groups=3, want=["(outcome (y) (y) (y))"])
        as_set = repeated.replace("(step one)", "(step one)(space set)")
        self.compare(as_set, True, want=["(outcome (y))"])
        single = run(self.cmd, "--run", self.program, self.proof, "threads=4")
        assert "independent groups" not in single.stderr

        # A set collision inside one component leaves an unrelated
        # component runnable. The join across such a collision is tested
        # separately in sets().
        collision = ("(step one)(space set)(transform a (take (a)) (make (b)))"
                     "(transform b (take (b)) (make (c)))(transform d (take (d)) (make (e)))(a)(b)(d)")
        self.compare(collision, True, groups=2, want=["(outcome (c) (e))"])

        # The carriers agree across ports, and local checks must see
        # both physical copies of a shared permission.
        guards = ("(step one)(transform go (take (t $v))(check (< $v 10))"
                  "(absent (stop $v)) (count 2 (key $v)) (make (y $v)))"
                  "(t 3)(t 5)(t 12)(key 3)(key 3)(key 5)(key 5)(stop 5)")
        self.compare(guards, True, groups=3,
                     want=["(outcome (key 3) (key 3) (key 5) (key 5) (stop 5) (t 12) (t 5) (y 3))"])

        # A rule which does not retain a key can still act additively
        # on independent higher-order multiset inputs.
        unary = ("(step one)(transform eval (take (x $n $k)) (make (reply (@apply $k unit))))"
                 "(x a (u. (z. (send u z)))) (x b (u. (w. (get u w))))")
        self.compare(unary, True, groups=2,
                     want=["(outcome (reply (w. (get unit w))) (reply (z. (send unit z))))"])
        aliases = unary.replace("(get u w)", "(send u w)")
        self.program.write_text(aliases)
        image = run(self.cmd, "--ntt", self.program).stdout
        self.compare(aliases, False, proof=image)

        # A successful serial proof may need less work than a partition
        # of tiny components. The caller still gets the checked answer.
        for cap in (5, 6, 8, 9):
            text = clocks(4) + f"(budget {cap})"
            self.program.write_text(text)
            self.proof.write_text(run(self.cmd, "--ntt", self.program).stdout)
            single = run(self.cmd, "--run", self.program, self.proof, "threads=1")
            many = run(self.cmd, "--run", self.program, self.proof, "threads=3")
            assert "(finished true)" in many.stdout and outcomes(many) == outcomes(single)
            assert int(re.search(r"\(work (\d+)\)", many.stdout).group(1)) <= cap
            if cap < 9:
                assert single.stdout == many.stdout and "independent groups" not in many.stderr
        print("Worker counts, closed components, shared tests, scoped transport and budgets passed.")



    def budget_sweep(self, last):
        """Compare every requested cap with the complete channel outcomes."""
        if last <= 0:
            return
        text = Path("examples/oslf/channels.tcalc").read_text()
        expected = outcomes(self.plain(text))
        assert len(expected) == 2
        accepted = extra = 0
        for cap in range(1, last + 1):
            self.program.write_text(text + f"\n(budget {cap})\n")
            self.proof.write_text(run(self.cmd, "--ntt", self.program).stdout)
            serial = run(self.cmd, "--run", self.program, self.proof)
            two, four = [run(self.cmd, "--run", self.program, self.proof, f"threads={n}") for n in (2, 4)]
            assert two.stdout == four.stdout, (cap, two, four)
            assert int(re.search(r"\(work (\d+)\)", two.stdout).group(1)) <= cap
            if "independent groups" in two.stderr:
                accepted += 1
                assert "(finished true)" in two.stdout and outcomes(two) == expected
                extra += "(finished false)" in serial.stdout
            else:
                assert two.stdout == serial.stdout
        print(f"Over {last} work allowances, {accepted} completed partitions and {extra} extra decisions.")

    def orders(self):
        image = json.loads(run(self.cmd, "--ntt", Path("tests/tcalc/modules/oslf/Coins.module")).stdout)
        effects = image["effects"]
        assert effects["scope"] == "contextual-roots"
        assert effects["rules"][0]["take"][0]["head"] == "Toss"
        assert effects["rules"][0]["make"][0]["head"] == "H"
        assert effects["rules"][0]["reconsider"] == "all"

        # Neither an unrecognized program nor an absent file can select a shortcut.
        proof, normal, fast = self.compare(clocks(8), True)
        assert states(normal) == 256 and states(fast) == 9
        assert proof["order_proof"]["at_most_one_firing"] is None
        missing = run(self.cmd, "--run", self.program, self.work / "absent.json")
        assert missing.stdout == normal.stdout
        self.compare(clocks(7), False, proof)
        self.compare(clocks(8).replace("clock", "other"), False, proof)
        for malformed in ("", "[]", json.dumps(proof)[:-3], json.dumps(proof) + "{}", "{\x00}"):
            self.compare(clocks(4), False, malformed)
        self.compare(clocks(8).replace("tick", "t").replace("clock", "tender").replace("done", "baked"), True)
        single, _, _ = self.compare(clocks(1), True, want=["(outcome (done 0))"])
        assert single["order_proof"]["at_most_one_firing"] is True

        # The source, observation, exact footprint, availability of evidence
        # and every ordinal annotation are checked even for otherwise safe code.
        for change in ("source", "observer", "effect", "driver", "level", "field", "omitted", "unique"):
            bad = deepcopy(proof)
            rows = bad["order_proof"]["drivers"]
            if change == "source":
                bad["source_sha256"] = "0" * 64
            elif change == "observer":
                bad["observation"] = "run"
            elif change == "effect":
                bad["effects"]["rules"][0]["make"] = []
            elif change == "driver":
                rows[0][0] = 1
            elif change == "level":
                rows[0][1] = 0
            elif change == "field":
                rows[0][2] = 2 ** 80
            elif change == "omitted":
                rows.clear()
            else:
                bad["order_proof"]["at_most_one_firing"] = True
            self.compare(clocks(8), False, bad)

        # The rank checker accepts other correct choices than the producer.
        separate = "(step one)(transform a (take (p)) (make (u)))(transform b (take (q)) (make (v)))(p)(q)"
        independent, _, _ = self.compare(separate, True)
        assert [r["reconsider"] for r in independent["effects"]["rules"]] == [[0], [1]]
        independent["order_proof"]["drivers"] = [[0, 1, 0], [0, 1, 0]]
        self.compare(separate, True, independent)

        # A scoped continuation, a shared read and two independently
        # inspectable driver levels. Interchanging those levels is invalid.
        dispatch = Path("examples/oslf/dispatch.tcalc").read_text()
        facts, normal, fast = self.compare(dispatch, True)
        assert states(normal) == 27 and states(fast) == 7
        assert "(inner. (pair pear inner))" in fast.stdout
        assert facts["effects"]["rules"][0]["take"][0]["scoped"] is True
        assert facts["effects"]["rules"][0]["read"][0]["head"] == "permit"
        assert facts["effects"]["rules"][0]["reconsider"] == [0, 1]
        facts["order_proof"]["drivers"].reverse()
        self.compare(dispatch, False, facts)
        self.compare(dispatch.replace("(x. (@apply $k x))", "(x. (@apply $k x x))"), False)

        counters = Path("examples/oslf/counters.tcalc").read_text()
        fact, _, _ = self.compare(counters, True,
                                  want=["(outcome (counter client (succ (succ zero))) (counter server (succ zero)))"])
        keys = fact["at_most_one_per_key"]
        assert {(k["head"], k["argument"]) for k in keys} == {("counter", 0)}
        bad = deepcopy(fact)
        bad["at_most_one_per_key"] = []
        self.compare(counters, False, bad)
        bad = deepcopy(fact)
        bad["order_proof"]["drivers"][0][0] = 1
        self.compare(counters, False, bad)
        duplicate = counters + "\n(counter client extra)"
        no_key, _, competing = self.compare(duplicate, True)
        assert not no_key["at_most_one_per_key"]
        assert no_key["order_proof"]["selected"] == [1] and len(outcomes(competing)) == 3
        self.compare(duplicate, False, proof=fact)
        for new in (counters.replace("(make (counter", "(make (counter $scope $n) (counter"),
                    counters.replace("(make (counter $scope", "(make (counter client")):
            no_key, _, _ = self.compare(new, False)
            assert not any(k["head"] == "counter" and k["argument"] == 0
                           for k in no_key["at_most_one_per_key"])

        # Strict structural descent, followed by a change that destroys it.
        descent = ("(step one)(transform pred (take (todo (s $x))) (make (todo $x)))"
                   "(todo (s (s zero)))(todo (s zero))")
        fact, _, _ = self.compare(descent, True, want=["(outcome (todo zero) (todo zero))"])
        assert fact["order_proof"]["drivers"] == [[0, 1, 1]]
        looping = descent.replace("(make (todo $x))", "(make (todo (s $x)))")
        no_rank, _, result = self.compare(looping, False)
        assert "(cycle true)" in result.stdout
        forged = dict(no_rank, order_proof=fact["order_proof"])
        forged.pop("reason")
        self.compare(looping, False, forged)

        # The same program under its run observer cannot discard states.
        visible = clocks(8).replace("(observe outcomes)", "(observe run)")
        observed, _, trace = self.compare(visible, False)
        assert trace.stdout.count("(state ") == 9
        self.compare(visible, False, proof)
        forged = dict(observed, order_proof=proof["order_proof"])
        forged.pop("reason")
        self.compare(visible, False, forged)
        # A caller cannot turn the first policy printed in an all-policies
        # request into an independent request by editing the source identity.
        one, _, _ = self.compare(clocks(2), True)
        every = clocks(2).replace("(step one)", "")
        many, _, original = self.compare(every, False)
        assert many["step"] == "all" and original.stdout.count("(interpretation ") > 1
        one["source_sha256"] = many["source_sha256"]
        self.compare(every, False, one)

        # Proof observations retain two derivations of one target.
        derivations = ("(step one)(result-sort A T)(result-sort B T)"
                       "(rewrite left (at T (A) ~> (B)))(rewrite right (at T (A) ~> (B)))"
                       "(derivations T (A))")
        fact, _, edges = self.compare(derivations, False)
        assert fact["observation"] == "query" and edges.stdout.count("(edge ") == 2, edges
        self.compare(derivations, False, proof)
        for guard in ("(absent (stop))", "(count 0 (stop))"):
            _, _, results = self.compare(
                f"(step one)(transform a (take (p)) {guard} (make (yes)))"
                "(transform b (take (q)) (make (stop)))(p)(q)", False)
            assert len(outcomes(results)) == 2
        for program in [
            "(step one)(transform a (take (p)) (read (q)) (make (yes)))(transform b (take (q)))(p)(q)",
            "(step one)(transform a (take (p)) (make (yes)))(transform b (take (p)) (make (no)))(p)",
            "(step one)(transform a (take (p)) (make (new $x)))(p)",
            "(step one)(transform same (take (p)) (make (p)))(p)",
            clocks(3) + "(halt (done 1))",
            clocks(3) + "(clock $unknown)",
            clocks(3).replace("(step one)", "(step maximal)"),
        ]:
            self.compare(program, False)
        bounded = clocks(4) + "(budget 2)"
        incomplete = self.plain(bounded)
        assert "(finished false)" in incomplete.stdout
        limited = run(self.cmd, "--ntt", self.program).stdout
        self.compare(bounded, False, limited)

        branch = Path("tests/oslf/branching.tcalc").read_text()
        facts, _, once = self.compare(branch, False)
        assert len(facts["effects"]["rules"]) == 13
        assert len(outcomes(once)) == 2 and "(answer heads)" in once.stdout and "(answer tails)" in once.stdout
        _, _, lists = self.compare(branch.replace("(one (call", "(all (call"), False)
        assert len(outcomes(lists)) == 2
        for xs in ("heads (cons tails nil)", "tails (cons heads nil)"):
            assert f"(answer (cons {xs}))" in lists.stdout, lists
        print(f"Order evidence selected {self.checked} reductions and kept {self.kept} original searches.")


    def mixed(self):
        combined = Path("examples/oslf/parallel.tcalc").read_text()
        facts, normal, fast = self.compare(combined, True)
        assert states(normal) == 192 and states(fast) == 9
        assert len(outcomes(fast)) == 2 and "(owner east)" in fast.stdout and "(owner west)" in fast.stdout
        assert facts["order_proof"]["drivers"][1] is None
        assert facts["order_proof"]["at_most_one_firing"] is None
        facts["order_proof"]["drivers"][1] = [1, 1, 0]
        self.compare(combined, False, facts)

        # A writer may supply an additional candidate to an order-sensitive
        # collector if the collector can never change or wake the writer.
        prepare = "(transform prepare (take (task $x)) (make (pending $x))) (task a)(task b)"
        collect = "(transform keep (take (pending $x)(acc $xs)) (make (acc (cons $x $xs))))(acc nil)"
        prefix = "(step one)" + prepare + collect
        facts, normal, result = self.compare(prefix, True)
        assert states(normal) == 10 and states(result) == 7
        assert outcomes(result) == ["(outcome (acc (cons a (cons b nil))))",
                                    "(outcome (acc (cons b (cons a nil))))"]
        assert facts["order_proof"]["drivers"][1] is None
        _, _, result = self.compare(prefix + "(pending c)", True)
        assert len(outcomes(result)) == 6
        _, _, result = self.compare("(step one)(transform submit "
                                    "(take (task $i (x. (@apply $k x)))) (make (pending (@apply $k $i))))"
                                    "(task a (x. (inner. (pair x inner))))"
                                    "(task b (y. (inner. (pair inner y))))" + collect, True)
        assert len(outcomes(result)) == 2 and "(inner. (pair a inner))" in result.stdout

        # A residual cycle may starve a runnable task. This test preserves
        # cycle existence and final outcomes, with no fairness requirement.
        clock_cycle = clocks(6) + "(transform go (take (up)) (make (down)))" \
                                  "(transform back (take (down)) (make (up))) (up)"
        _, normal, result = self.compare(clock_cycle, True)
        assert states(normal) == 128 and states(result) == 8
        assert "(cycle true)" in result.stdout and not outcomes(result)
        _, _, result = self.compare(clocks(4) + "(transform loop (take (up)) (make (up)))"
                                               "(transform end (take (up)) (make (stop))) (up)", True)
        assert "(cycle true)" in result.stdout and len(outcomes(result)) == 1

        # Prefixing may not remove a previously possible action.
        for test in ("(absent (pending b))", "(count 0 (pending b))"):
            neg = f"(transform inspect (take (signal)) {test} (make (closed))) (signal)"
            self.compare(prefix + neg, False)
        _, _, result = self.compare(prefix + "(transform inspect (take (signal)) (read (task b))"
                                             "(make (closed))) (signal)", False)
        assert any("(closed)" in state for state in outcomes(result))
        assert any("(signal)" in state for state in outcomes(result))

        # Nor may a residual writer re-enable a rule declared finished.
        cycle = "(step one)(transform first (take (choice)) (make (task a)))" \
                "(transform second (take (choice)) (make (task b))) (choice)" + prepare
        no_cut, _, _ = self.compare(cycle, False)
        no_cut.pop("reason")
        no_cut["order_proof"] = {"law": "independent-terminal/1",
                                 "drivers": [None, None, [0, 1, 0]], "at_most_one_firing": None}
        self.compare(cycle, False, no_cut)
        # A different valid projection cannot be abused to bypass a read.
        concurrent = clocks(3) + "(transform replace (take (job $s)) (read (flag $s)) (make (ready $s)))" \
                                 "(transform drop (take (flag $s))) (flag a) (job a)"
        facts, _, result = self.compare(concurrent, True)
        assert len(outcomes(result)) == 2
        assert facts["order_proof"]["drivers"][1:] == [None, None]

        # A shortage in the residual discards the entire partial report.
        limited = combined + "\n(budget 8)"
        self.plain(limited)
        proof = run(self.cmd, "--ntt", self.program).stdout
        self.compare(limited, False, proof)
        print("Mixed search retained choices, list orders, cycles and negative reads.")


    def channels(self):
        src = Path("examples/oslf/channels.tcalc").read_text()
        facts, normal, result = self.compare(src, True)
        plan = facts["order_proof"]
        assert plan["law"] == "preserved-key/1"
        assert plan["relations"] == [["send", 2], ["receive", 2], ["reply", 2]]
        assert plan["columns"] == [0, 1, 0]
        assert [plan["keys"][i] for i in plan["selected"]] == ["east", "west", "south"]
        assert states(normal) == 24 and states(result) == 6 and len(outcomes(result)) == 2
        assert "(send north b)" in result.stdout and "(send north another)" in result.stdout
        assert all(state.count("(allowed)") == 1 and "(inner. (pair c inner))" in state
                   for state in outcomes(result))
        other = deepcopy(facts)
        other["order_proof"]["selected"] = [0, 2]
        self.compare(src, True, other)
        for change in ("binder", "port", "row", "repeated", "racing", "lost", "rank", "empty"):
            bad = deepcopy(facts)
            proof = bad["order_proof"]
            if change == "binder":
                proof["columns"][1] = 0
            elif change == "port":
                proof["columns"][-1] = 2 ** 50
            elif change == "row":
                proof["keys"][0], proof["keys"][1] = proof["keys"][1], proof["keys"][0]
            elif change == "repeated":
                proof["selected"] = [0, 0, 2]
            elif change == "racing":
                proof["selected"] = [0, 1, 2]
                # Even the true key facts for this slice do not justify
                # treating the competing sends on north as independent.
                proof["substore"]["at_most_one_per_key"] = facts["at_most_one_per_key"]
            elif change == "lost":
                proof["substore"]["order_proof"]["drivers"][0] = None
            elif change == "rank":
                proof["substore"]["order_proof"]["drivers"][0][1] = 0
            else:
                proof["selected"] = []
            self.compare(src, False, bad)

        # A non-atomic key is still shared, and immutable reads reach the
        # residual with exactly their original multiplicity.
        nested = src.replace(" east ", " (slot east 7) ").replace(" east)", " (slot east 7))")
        self.compare(nested, True)
        _, _, reads = self.compare(src + "(allowed)", True)
        assert all(state.count("(allowed)") == 2 for state in outcomes(reads))
        _, _, copies = self.compare(src.replace("(send north another)", "(send north b)"), True)
        assert len(outcomes(copies)) == 1 and "(send north b)" in copies.stdout
        self.compare(src.replace("(send north another)", "(receive (extra. (deliver extra)) north)"), True)
        _, _, receivers = self.compare(src.replace("(send north another)",
                                                    "(receive (extra. (another extra)) north)"), True)
        assert len(outcomes(receivers)) == 2
        self.compare(src.replace("(send east a)", "(send $who a)"), False)
        self.compare(src.replace("(send east a)", "(send (@apply (x. x) east) a)"), False)
        self.compare(src.replace("(reply $c", "(reply $new"), False)
        cross = src.replace("(reply $c", "(reply (@apply (x. (@apply (y. north) x)) $c)")
        cross += "(transform consume (take (reply $route $v)) (make (saved $route $v)))"
        self.compare(cross, False)
        self.compare(src.replace("(read (allowed))", "(read (flag north))")
                     .replace("(make (reply", "(make (flag $c) (reply") + "(flag north)", False)
        for test in ("(absent (flag north))", "(count 0 (flag north))"):
            neg = src.replace("(read (allowed))", "(read (allowed)) " + test)
            neg += "(transform setflag (take (request $c)) (make (flag $c)))(request north)"
            _, _, visible = self.compare(neg, False)
            assert any("(reply" not in state for state in outcomes(visible))
            assert any(state.count("(reply") == 4 for state in outcomes(visible))

        self.compare(src.replace("(observe outcomes)", "(observe run)"), False, facts)
        # A stale certificate must be discarded even if the new
        # budget would suffice. A fresh one cannot pay for a prefix
        # when even one communicating pair exceeds the whole budget.
        self.compare(src + "(budget 100)", False, facts)
        checked_work = int(re.search(r"\(work (\d+)\)", result.stdout).group(1))
        limited = src + f"(budget {checked_work - 1})"
        self.program.write_text(limited)
        tiny = run(self.cmd, "--ntt", self.program).stdout
        _, bounded, _ = self.compare(limited, False, tiny, completed=normal)
        assert "(finished false)" in bounded.stdout
        # At a cut below even the checked plan, all workers must keep
        # the ordinary unfinished answer without publishing a prefix.
        tight = src + "(budget 1)"
        self.program.write_text(tight)
        tight_facts = run(self.cmd, "--ntt", self.program).stdout
        _, stopped, _ = self.compare(tight, False, tight_facts)
        assert "(finished false)" in stopped.stdout
        # Work caps qualify a particular search. An admitted reduction may
        # establish more under that cap, and must agree with the larger run.
        def work(p):
            return int(re.search(r"\(work (\d+)\)", p.stdout).group(1))
        cap = (work(result) + work(normal)) // 2
        limited = src + f"(budget {cap})"
        fallback = self.plain(limited)
        assert "(finished false)" in fallback.stdout
        self.proof.write_text(run(self.cmd, "--ntt", self.program).stdout)
        fast = run(self.cmd, "--run", self.program, self.proof)
        assert "(finished true)" in fast.stdout and outcomes(fast) == outcomes(normal), fast
        print("Keyed communication preserved all senders, observable races and repeated reads.")


    def spellings(self):
        # Alpha equality is weaker than returning the same authored spelling.
        # These functions have different bodies until the argument is supplied.
        jobs = ["(job a (outer. (guestA. (pack guestA outer))))",
                "(job b (unused. (guestB. (pack guestB unit))))"]
        make = "(transform run (take (job $id $k)) (make (reply (@apply $k unit))))"
        race = "(transform select (take (reply $k) (token)) (make (winner $k)))(token)"
        for store in ("set", "multiset"):
            for inputs in (jobs, list(reversed(jobs))):
                source = f"(step one)(space {store})" + make + "".join(inputs)
                if store == "multiset":
                    source += race
                self.program.write_text(source)
                # The order proof is valid at the level of semantic terms.
                # The final output has an additional display obligation.
                image = run(self.cmd, "--ntt", self.program).stdout
                assert json.loads(image)["order_proof"] is not None
                self.proof.write_text(image)
                ordinary = run(self.cmd, "--run", self.program)
                checked = run(self.cmd, "--run", self.program, self.proof)
                assert checked.stdout == ordinary.stdout, (ordinary, checked)
                assert "observable binder spellings" in checked.stderr, checked
                if self.relay:
                    # Independent stores can choose different members of one
                    # alpha class. The core store must preserve every byte.
                    direct = run([self.relay], "--quiet", "--lang", "tcalc", "--num-threads", "2", self.program)
                    assert checked.stdout == direct.stdout
                    native = run([self.relay], "--quiet", "--lang", "tcalc", self.program)
                    def named(p):
                        line, = outcomes(p)
                        labels = re.findall(r"\((guest[AB])\. \(pack \1 unit\)\)", line)
                        assert len(labels) == (1 if store == "set" else 2)
                        if store == "multiset":
                            assert set(labels) == {"guestA", "guestB"}
                        return re.sub("guest[AB]", "guest", line)
                    assert named(checked) == named(native)
            # Retaining the key keeps both identifying names observable.
            distinct = make.replace("(reply (@apply", "(reply $id (@apply")
            _, _, both = self.compare(f"(step one)(space {store})" + distinct + "".join(jobs), True)
            assert "(reply a (guestA. (pack guestA unit)))" in both.stdout
            assert "(reply b (guestB. (pack guestB unit)))" in both.stdout

        # A collision can occur in two different residual firings, long
        # after an independent prefix has finished. The native space and
        # core can choose different names for that one semantic state.
        prefix = clocks(2)
        claim = ("(transform miss (take (job $i $f)) (read done))"
                 "(transform hit (take (job $i $f) permit) (make (reply (@apply $f unit)) done))"
                 "permit")
        for inputs in (jobs, list(reversed(jobs))):
            source = prefix + claim + "".join(inputs)
            self.program.write_text(source)
            image = run(self.cmd, "--ntt", self.program).stdout
            assert json.loads(image)["order_proof"] is not None
            self.proof.write_text(image)
            normal = run(self.cmd, "--run", self.program)
            for n in (1, 2):
                actual = run(self.cmd, "--run", self.program, self.proof, f"threads={n}")
                assert actual.stdout == normal.stdout and "observable binder spellings" in actual.stderr
                if self.compiler:
                    ordinary = run(self.compiler, "-j", str(n), self.program)
                    checked = run(self.compiler, "-j", str(n), "--oslf-schedule", self.program)
                    assert checked.stdout == ordinary.stdout, (source, ordinary, checked)
                    assert "observable binder spellings" in checked.stderr

        # Keeping the winning identity preserves both labels and the
        # competing answers. The independent jobs may still run together.
        source = prefix + claim.replace("(reply (@apply", "(reply $i (@apply") + "".join(jobs)
        _, _, both = self.compare(source, True, groups=2)
        assert len(outcomes(both)) == 2 and "guestA." in both.stdout and "guestB." in both.stdout
        print("Spelling checks retained both authored binders and declined ambiguous presentations.")

    def sets(self):
        chain = "(step one)(space set)(transform seed (take (a)) (make (b)))" \
                "(transform move (take (b)) (make (c))) (a)(b)(b)"
        facts, _, _ = self.compare(chain, True, want=["(outcome (c))"])
        assert facts["order_proof"]["law"] == "unary-set-terminal/1"
        facts["order_proof"]["law"] = "independent-terminal/1"
        self.compare(chain, False, facts)
        race = chain.replace("(take (b))", "(take (b)(x))") + "(x)"
        # A before B merges two Bs. B before A spends X and leaves the new B.
        bad, _, _ = self.compare(race, False, want=["(outcome (b) (c))", "(outcome (c))"])
        bad.pop("reason")
        bad["order_proof"] = {"law": "unary-set-terminal/1", "drivers": [[0, 1, 0], None],
                              "at_most_one_firing": None}
        self.compare(race, False, bad)
        self.compare(race.replace("(space set)", "(space multiset)"), True,
                     want=["(outcome (b) (b) (c))"])
        disjoint = Path("examples/oslf/parallel.tcalc").read_text().replace("(space multiset)", "(space set)")
        _, _, result = self.compare(disjoint, True)
        assert len(outcomes(result)) == 2
        self.compare("(step one)(space set)(transform a (take (ready)) (make (seen)))"
                     "(transform b (take (permit)) (make (seen)))"
                     "(transform c (take (permit)) (make (missing)))(ready)(permit)", False)
        # When release removes x, update starts changing the set. This
        # dependency is observable even though their takes are disjoint.
        effects, _, _ = self.compare("(step one)(space set)"
                                    "(transform update (take (a)) (make (a) (x)))"
                                    "(transform release (take (x)) (make (done)))(a)(x)", False)
        assert 0 in effects["effects"]["rules"][1]["reconsider"]
        aliases = ("(step one)(space set)(transform run (take (job $x)) (make (reply $x)))"
                   "(job (guestA. (pack guestA)))(job (guestB. (pack guestB)))")
        self.program.write_text(aliases)
        image = run(self.cmd, "--ntt", self.program).stdout
        _, _, check = self.compare(aliases, False, image)
        assert "observable binder spellings" in check.stderr
        print("Set reduction kept observable collisions and the full join race.")

    def model(self, seed, cases, sets=False):
        reached = accepted = mixed = cyclic = 0
        for i, (text, rules, initial) in enumerate(programs(seed, cases, sets)):
            self.program.write_text(text)
            facts = json.loads(run(self.cmd, "--ntt", self.program).stdout)
            proof = facts["order_proof"]
            try:
                terminals, cycle, size = enumerate_graph(rules, initial, facts)
                _, normal, actual = self.compare(text, bool(proof), proof=facts, want=terminals)
                assert states(normal) == size and ("(cycle true)" in actual.stdout) == cycle
            except AssertionError as error:
                raise AssertionError((seed, i, text, facts)) from error
            reached += size
            accepted += bool(proof)
            mixed += bool(proof and ("selected" in proof or None in proof["drivers"]))
            cyclic += cycle
        if cases:
            store = "Set" if sets else "Multiset"
            print(f"{store} oracle agreed on {cases} programs, {reached} states, {cyclic} cyclic, "
                  f"{accepted} accepted schedules including {mixed} mixed.")

    def key_model(self, seed, count):
        reachable = visited = finals = 0
        for text, size, terminal in interactions(seed, count):
            facts, normal, result = self.compare(text, True, want=terminal)
            assert facts["order_proof"]["law"] == "preserved-key/1"
            assert states(normal) == size and states(result) <= size
            reachable += size
            visited += states(result)
            finals += len(terminal)
        if count:
            print(f"Higher-order pairing oracle agreed on {count} inputs, {finals} outcomes, "
                  f"{reachable} reachable states and {visited} visited with evidence.")

    def check_relay(self, module, faults, data, valid):
        proof = self.work / "votes.json"
        proof.write_text(json.dumps(data, indent=2))
        source = run(self.cmd, "--quorum-relay", module, proof, f"faults={faults}").stdout
        if self.relay:
            verdict = run([self.relay], "--quiet", "--lang", "relay", "/dev/stdin", stdin=source)
            assert verdict.stdout.strip() == ("[Checked]" if valid else "[Rejected]"), (data, verdict)
        return source

    def groups(self):
        source = Path("examples/oslf/Quorums.module")
        for f in (0, 1, 2):
            facts = json.loads(run(self.cmd, "--quorum", source, f"faults={f}").stdout)
            assert facts["minimum_intersection"] == 2
            assert facts["answer"] == ("established" if f < 2 else "refuted")
            decoded = self.check_relay(source, f, facts, f < 2)
            assert decoded == run(self.cmd, "--quorum-relay", source, f"faults={f}").stdout
            if self.relay and f == 1:
                # The induction needs both different membership proofs.
                mutation = decoded.replace("(App (App (App both v) left) right)",
                                           "(App (App (App both v) left) left)")
                assert mutation != decoded
                negative = run([self.relay], "--quiet", "--lang", "relay", "/dev/stdin", stdin=mutation)
                assert negative.stdout.strip() == "[InvalidSignature]", negative
        facts = json.loads(run(self.cmd, "--quorum", source, "faults=1").stdout)
        # East and North share Ben and Cid. An edge for another voter or
        # group, the same voter twice and a missing witness must all fail.
        for change in ("voter", "edge", "gap", "repeated", "short"):
            forged = deepcopy(facts)
            pair = forged["witnesses"][0][1]
            if change == "voter":
                pair[0][0] = 0
            elif change == "edge":
                pair[0][2] = 1
            elif change == "gap":
                pair[1][3] += 1
            elif change == "repeated":
                pair[1] = list(pair[0])
            else:
                pair.pop()
            self.check_relay(source, 1, forged, False)
        alternate = deepcopy(facts)
        alternate["witnesses"][0][0] = [[1, 1, 1, 1], [2, 2, 2, 0]]
        self.check_relay(source, 1, alternate, True)

        invalid = self.work / "invalid.json"
        for change in ("missing-row", "missing-cell", "edge", "faults", "trailing"):
            malformed = deepcopy(facts)
            if change == "missing-row":
                malformed["witnesses"].pop()
            elif change == "missing-cell":
                malformed["witnesses"][1].pop()
            elif change == "edge":
                malformed["witnesses"][0][0][0][1] = 10 ** 30
            elif change == "faults":
                malformed["faults"] = 0
            invalid.write_text(json.dumps(malformed) + ("[]" if change == "trailing" else ""))
            assert not run(self.cmd, "--quorum-relay", source, invalid, "faults=1", status=2).stdout
        run(self.cmd, "--quorum", "tests/tcalc/modules/oslf/Coins.module", status=2)
        run(self.cmd, "--quorum", source, "faults=-1", status=2)
        run(self.cmd, "--quorum", source, "faults=5", status=2)

        # Vary all pairs of distinct subsets, including empty and disjoint
        # groups. Repeated derivations do not increase the intersection.
        module = self.work / "Groups.module"
        seen = 0
        members = ["a", "b", "c"]
        for left, right in combinations(range(8), 2):
            x, y = [{v for i, v in enumerate(members) if mask & (1 << i)} for mask in (left, right)]
            rows = [(g, v) for g, items in (("x", x), ("y", y)) for v in sorted(items)]
            rows.append(rows[0])
            rules = "".join(f'R{i} : "{g}" ~> "{v}";' for i, (g, v) in enumerate(rows))
            module.write_text('Module Groups { Theory G() { Types { A; B; }'
                              ' Terms { "a" . |- : A; "b" . |- : A; "c" . |- : A;'
                              ' "x" . |- : B; "y" . |- : B; } Rewrites { '
                              + rules + ' } } theory G() }')
            f = seen % 2
            evidence = json.loads(run(self.cmd, "--quorum", module, f"faults={f}").stdout)
            expected = len(x & y)
            assert evidence["minimum_intersection"] == expected
            assert evidence["answer"] == ("established" if expected > f else "refuted"), evidence
            if (left, right) in ((0, 1), (1, 2), (1, 3), (3, 7)):
                self.check_relay(module, f, evidence, expected > f)
            seen += 1
        print(f"Quorum evidence checked {seen} different families and the fault boundary."
              + (" Relay checked the indexed witness matrices." if self.relay else ""))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--relay", type=Path)
    parser.add_argument("--host", action="store_true")
    parser.add_argument("--cases", type=int, default=32)
    parser.add_argument("--key-cases", type=int, default=8)
    parser.add_argument("--budget-sweep", type=int, default=0)
    parser.add_argument("--seed", type=int, default=8359)
    args = parser.parse_args()
    command = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    with TemporaryDirectory() as work:
        check = Check(command, Path(work), args.relay.resolve() if args.relay else None)
        check.compiler_modes()
        check.parallel()
        check.mixed()
        check.channels()
        check.spellings()
        check.budget_sweep(args.budget_sweep)
        check.sets()
        check.orders()
        check.groups()
        check.key_model(args.seed, args.key_cases)
        check.model(args.seed, args.cases)
        check.model(args.seed, args.cases, sets=True)
        print(f"Physically partitioned {check.parallel_count} cases with identical 2- and 4-thread output.")


if __name__ == "__main__":
    main()
