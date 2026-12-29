"""Check order proofs and work accounting at their public interfaces."""
import argparse
from copy import deepcopy
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from order_model import programs, enumerate_graph, interactions


def run(cmd, *args, stdin=None, status=0, env=None):
    p = subprocess.run([*cmd, *args], input=stdin, text=True, capture_output=True, timeout=90, env=env)
    assert p.returncode == status, (cmd, args, p.returncode, p.stdout[:400], p.stderr[:400])
    return p


def states(p):
    return int(re.search(r"\(explored \(states (\d+)\)", p.stdout).group(1))


def outcomes(p):
    return [s for s in p.stdout.splitlines() if s.startswith("(outcome")]


def work(p):
    return int(re.search(r"\(work (\d+)\)", p.stdout).group(1))


def receipt(p):
    match = re.search(r"^oslf: (planning=\d+ execution=\d+ parallel=\d+ prefix=\d+ "
                      r"residual=\d+ ordinary=\d+ discarded=\d+ indexed=\d+ skipped=\d+)$", p.stderr, re.M)
    if not match:
        return None
    counts = {k: int(v) for k, v in (pair.split("=") for pair in match[1].split())}
    assert counts["execution"] == work(p) == sum(counts[k] for k in ("parallel", "prefix", "residual", "ordinary")), p
    assert counts["planning"] > 0 and counts["discarded"] <= counts["execution"], p
    if "--lang" in p.args and "--oslf-schedule" in p.args:
        budget = int(re.search(r"\(budget (\d+)\)", p.stdout).group(1))
        limit = min(2**64 - 1, 96 * budget)
        assert counts["planning"] <= limit and counts["execution"] <= budget, p
        if "planning limit=" in p.stderr:
            assert f"planning limit={limit})" in p.stderr and "checked terminating" not in p.stderr, p
    return counts


def visible(p):
    return re.sub(r"\(work \d+\)", "(work)", p.stdout)


def fallback(normal, checked):
    charges = receipt(checked)
    if not charges or not charges["discarded"]:
        # Refused proof, stale digest or unavailable helper, before a step.
        assert normal.stdout == checked.stdout, (normal, checked)
    elif "(finished true)" in checked.stdout:
        assert visible(normal) == visible(checked), (normal, checked)
        assert charges["ordinary"] == work(normal) and charges["execution"] == work(normal) + charges["discarded"]
    else:
        assert not outcomes(checked) and "(finished false)" in checked.stdout, checked


def clocks(n):
    return ("(step one)\n(observe outcomes)\n"
            "(transform tick (take (clock $i)) (make (done $i)))\n"
            + "".join(f"(clock {i})\n" for i in range(n)))


def check_unreachable(rules, initial, excluded):
    """Independently saturate concrete positive ground instances."""
    offered = set(initial)
    remaining = set(range(len(rules)))
    assert excluded == sorted(set(excluded)) and set(excluded) <= remaining
    while True:
        before = len(offered)
        for i, rule in enumerate(rules):
            for take, read, _, make in rule.instances():
                if set(take) <= offered and set(read) <= offered:
                    remaining.discard(i)
                    offered.update(make)
        if len(offered) == before:
            break
    assert set(excluded) <= remaining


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
            direct = run([self.relay], "--quiet", "--lang", "tcalc", "--no-oslf-schedule", self.program)
            if normal.stdout != direct.stdout:
                # The default host can keep a scoped program in a native
                # space. A probe of that store has a different work cost.
                # For a completed search compare all other observations,
                # then check the full transcript using the core store too.
                if "(finished true)" in normal.stdout and "(finished true)" in direct.stdout:
                    def observations(p):
                        return re.sub(r"\(work \d+\)", "(work)", p.stdout)
                    assert observations(normal) == observations(direct), (text, normal, direct)
                core = run([self.relay], "--quiet", "--lang", "tcalc", "--no-oslf-schedule", "--num-threads", "2", self.program)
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
            fallback(normal, actual)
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
            default = run(self.compiler, "-j", "2", self.program)
            assert default.stdout == scheduled.stdout and "oslf:" not in default.stderr, (text, default, scheduled)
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
            if serial.stdout != threaded.stdout:
                counters = receipt(threaded)
                assert counters and counters["discarded"] and counters["execution"] <= facts["budget"]
                if "(finished true)" in threaded.stdout:
                    assert visible(serial) == visible(threaded)
                else:
                    assert not outcomes(threaded)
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
            normal = run(host, "--no-oslf-schedule", *options, file, status=status)
            attempt = run(host, "--oslf-schedule", *options, file, status=status)
            assert attempt.stdout == normal.stdout, (options, normal, attempt)
            assert run(host, *options, file, status=status).stdout == normal.stdout
            assert "checked terminating" not in attempt.stderr, (options, attempt)
            if status:
                assert normal.stderr == attempt.stderr

        # A profile can enable as well as disable the certificate. No
        # external proof (or file next to the source) participates.
        self.program.write_text(clocks(14).replace("(step one)", "(step round)"))
        start = set(self.work.iterdir())
        normal = run(host, "--no-oslf-schedule", "--profile", "step=one", self.program)
        checked = run(host, "--oslf-schedule", "--profile", "step=one", self.program)
        assert states(normal) == 16384 and states(checked) == 15
        assert outcomes(checked) == outcomes(normal) and "checked terminating" in checked.stderr
        assert run(host, "--profile", "step=one", self.program).stdout == checked.stdout
        assert run(host, "--profile", "step=one,oslf=reference", self.program).stdout == normal.stdout
        assert run(host, "--oslf-schedule", "--profile", "step=one,oslf=reference", self.program).stdout == normal.stdout
        assert receipt(checked)["prefix"] == 15
        run(host, "--oslf-schedule", "--no-oslf-schedule", self.program, status=2)
        for axis in ("oslf=unknown", "oslf=auto,oslf=reference"):
            run(host, "--profile", axis, self.program, status=2)
        # A scheduling option cannot add support for an unknown language version.
        unknown = [*host[:-1], "tcalc@99"]
        assert run(unknown, "--oslf-schedule", self.program, status=2).stderr == \
            run(unknown, self.program, status=2).stderr
        assert start == set(self.work.iterdir())
        deliveries = Path("examples/oslf/parallel.tcalc")
        winners = outcomes(run(host, "--no-oslf-schedule", deliveries))
        assert len(winners) == 2
        for cap in (9, 10):
            self.program.write_text(deliveries.read_text() + f"\n(budget {cap})")
            for n in ("1", "2", "4"):
                settings = ("-j", n, "--profile", f"budget={cap}")
                implicit = run(host, *settings, deliveries)
                explicit = run(host, "--oslf-schedule", *settings, deliveries)
                assert implicit.stdout == explicit.stdout == run(host, "-j", n, self.program).stdout
                assert not implicit.stderr and "(finished false)" in run(host, "--no-oslf-schedule", *settings, deliveries).stdout
                charges = receipt(explicit)
                assert charges["prefix"] == 7 and charges["residual"] == cap - 7 and work(explicit) == cap
                assert charges["discarded"] == (9 if cap == 9 else 0)
                assert outcomes(implicit) == (winners if cap == 10 else [])
                assert f"(finished {'true' if cap == 10 else 'false'})" in implicit.stdout
        # These fixtures compare the exact reference state graph in the
        # Transform suite. Check its observable answers under scheduling.
        for name in ("independent_cycle", "independent_set_store", "petri_buffer", "turing_increment"):
            source = Path("tests/tcalc") / (name + ".tcalc")
            profile = re.match(r"; profile: (.*)", source.read_text())
            mode = ["--profile", profile[1]] if profile else []
            normal = run(host, "--no-oslf-schedule", *mode, source)
            assert normal.stdout == source.with_suffix(".expected").read_text()
            scheduled = run(host, *mode, source)
            assert "(finished true)" in scheduled.stdout and outcomes(normal) == outcomes(scheduled)
            assert ("(cycle true)" in normal.stdout) == ("(cycle true)" in scheduled.stdout)
            assert states(scheduled) <= states(normal)
        inputs = Path("examples/oslf/channels.tcalc")
        for n in (1, 2, 4):
            for settings in ("step=all", "step=unique", "observe=run;schedule=rotating",
                             "observe=run", "internal=equational"):
                ordinary(inputs, "--num-threads", str(n), "--profile", settings)
        # A failed wave can still leave enough for a checked serial
        # answer. If both attempts decline, the configured store must
        # see every original occurrence and only its remaining allowance.
        complete = run(host, inputs)
        thresholds = [work(run(host, "--oslf-schedule", "-j", n, inputs)) for n in ("1", "2")]
        for cap in sorted({k + delta for k in thresholds for delta in (-1, 0, 1)}):
            for n in ("1", "2"):
                options = ("--profile", f"budget={cap}", "-j", n, inputs)
                attempt = run(host, "--oslf-schedule", *options)
                assert receipt(attempt)["execution"] <= cap, attempt
                assert attempt.stdout == run(host, *options).stdout
                if "checked terminating" in attempt.stderr:
                    assert "(finished true)" in attempt.stdout and outcomes(attempt) == outcomes(complete)
                else:
                    assert "(finished false)" in attempt.stdout and not outcomes(attempt), attempt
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

    def planning_limits(self):
        if not self.compiler:
            return
        # An action may be unreachable, the only move in a long chain,
        # or one of hundreds competing on the very same occurrence.
        n = 640
        shapes = [
            "(lane east 0)" + "".join(
                f"(transform idle{i} (take (other{i} $k)) (make (done $k)))" for i in range(n)),
            "(lane east 0)" + "".join(
                f"(transform go{i} (take (lane $k {i})) (absent (stop $k)) (make (lane $k {i+1})))"
                for i in reversed(range(n))),
            "(lane east 0)" + "".join(
                f"(transform race{i} (take (lane $k 0)) (make (won $k {i})))" for i in range(n)),
            "(stop)(transform race (take (job $k $x) (slot $k)) (absent (stop)) (make (done $k $x)))" +
            "".join(f"(job k{i} a)(job k{i} b)(slot k{i})" for i in range(n)),
            # A large payload can exhaust planning during private transfer
            # even if the signature has only one shallow rule.
            "(transform go (take (lane $x)) (make (result $x)))(lane (" + "x " * 4096 + "))",
        ]
        for i, shape in enumerate(shapes):
            self.program.write_text("(step one)" + shape)
            for cap in (1, 8, 24):
                counts = []
                for nworkers in ("1", "4"):
                    settings = ("--profile", f"budget={cap}", "-j", nworkers, self.program)
                    reference = run(self.compiler, "--no-oslf-schedule", *settings)
                    scheduled = run(self.compiler, "--oslf-schedule", *settings)
                    paid = receipt(scheduled)
                    counts.append(paid["planning"])
                    assert "planning limit=" in scheduled.stderr, (i, cap, scheduled.stderr)
                    assert not paid["discarded"] and paid["ordinary"] == work(reference)
                    assert reference.stdout == scheduled.stdout
                assert counts[0] == counts[1], (i, cap, counts)

        # A checked join on a preserved key has a higher setup cost per
        # firing than independent deliveries. One worker can finish at
        # four units. Worker requests must also keep that boundary when
        # there is too little work to launch separate searches.
        counters = Path("examples/oslf/counters.tcalc")
        expected = outcomes(run(self.compiler, "--no-oslf-schedule", counters))
        for cap, nworkers in product(range(3, 10), ("1", "2", "4")):
            p = run(self.compiler, "--oslf-schedule", "-j", nworkers,
                    "--profile", f"budget={cap}", counters)
            paid = receipt(p)
            assert ("(finished true)" in p.stdout) == (cap >= 4), p
            assert outcomes(p) == (expected if cap >= 4 else [])
            if cap >= 4:
                assert paid["indexed"] and not paid["ordinary"] and not paid["discarded"], p

        # A family whose active rules all consume the same token has
        # no checked prefix. Several copies of one representative are
        # a different case. A separate productive component is eligible
        # even beside a race.
        conflict = "(transform win{} (take (lane $k 0)) (make (won $k {})))"
        seed = "(step one)(lane east 0)"
        for size in (32, 64):
            source = seed + "".join(conflict.format(i, i) for i in range(size))
            self.program.write_text(source)
            actual = run(self.compiler, "--oslf-schedule", self.program)
            assert actual.stdout == run(self.compiler, "--no-oslf-schedule", self.program).stdout
            assert len(outcomes(actual)) == size and "checked terminating" not in actual.stderr
            assert "planning limit=" not in actual.stderr and receipt(actual)["planning"] < 64*size
        self.program.write_text(seed + "".join(conflict.format(i, 0) for i in range(24)))
        repeated = run(self.compiler, "--oslf-schedule", self.program)
        assert "checked terminating" in repeated.stderr and outcomes(repeated) == ["(outcome (won east 0))"]
        self.program.write_text(source + "(start)(transform next (take (start)) (make (done)))")
        mixed = run(self.compiler, "--oslf-schedule", self.program)
        assert "checked terminating" in mixed.stderr
        assert outcomes(mixed) == outcomes(run(self.compiler, "--no-oslf-schedule", self.program))

        # Refuse the merge *after* a wave has run. Work already consumed
        # remains spent when the ordinary search resumes. Some budgets
        # suffice to finish that search and some yield no complete answer.
        def wide(k):
            products = "".join(f"(done{i} $i)" for i in range(k))
            return f"(step one)(transform tick (take (clock $i)) (make {products}))(clock 0)(clock 1)"

        self.program.write_text(wide(6))
        generous = run(self.compiler, "--oslf-schedule", "-j", "2", "--profile",
                       f"budget={2**64-1}", self.program)
        assert receipt(generous) and len(outcomes(generous)) == 1
        if "independent groups" in generous.stderr:
            late = set()
            for width in range(2, 13):
                self.program.write_text(wide(width))
                for cap in range(5, 14):
                    settings = ("--profile", f"budget={cap}", "-j", "2", self.program)
                    actual = run(self.compiler, "--oslf-schedule", *settings)
                    paid = receipt(actual)
                    if "planning limit=" not in actual.stderr or not paid["parallel"]:
                        continue
                    assert paid["discarded"] == paid["parallel"] == 4 and paid["ordinary"] <= cap - 4
                    fallback(run(self.compiler, "--no-oslf-schedule", *settings), actual)
                    late.add("(finished true)" in actual.stdout)
                if len(late) == 2:
                    break
            assert late == {False, True}, late
        print("Automatic planning stayed proportional across sparse, dense, keyed and late refusals.")

    def branch_facts(self):
        if not self.compiler:
            return
        # Warm a positive fact in both evaluators, add an equal clause,
        # add a distinct clause, then introduce an observable effect.
        source = self.work / "branches.metta"
        source.write_text("""
(= (branch-route red) 10)
(= (branch-route blue) 20)
!(branch-route red)
!(branch-route blue)
!(let 10 (branch-route red) match-ok)
!(let 20 (branch-route red) wrong)
!(let $x (branch-route red) (+ $x 1))
!(collapse (branch-route $which))
(= (branch-route red) 10)
!(collapse (branch-route red))
!(collapse (let 10 (branch-route red) same))
(= (branch-route red) 30)
!(collapse (branch-route red))
!(collapse (let $x (branch-route red) (+ $x 1)))
(= (branch-route red) (let $_ (println! touched) 40))
!(collapse (branch-route red))
""")
        for lane in ("he", "petta"):
            command = [self.compiler[0], "--lang", lane]
            actual = run(command, source)
            reference = run(command, source, env=dict(os.environ,
                CETTA_PREPARED_PURE_REFERENCE="1", CETTA_OPEN_EQUATIONS_REFERENCE="1"))
            assert actual.stdout == reference.stdout and not actual.stderr, (lane, actual, reference)
            assert [line.strip("[]") for line in actual.stdout.splitlines()] == [
                "touched", "10", "20", "match-ok", "11", "(10 20)", "(10 10)", "(same same)",
                "(10 10 30)", "(11 11 31)", "(10 10 30 40)"]
        # The exact destination enters via a borrowed query in PeTTa.
        # A case over an open result exercises HE's shared producer.
        source.write_text("""
(= (branch-route red) 10)
(= (branch-route blue) 20)
(= (judge $x) (case (branch-route red) ((10 $x) ($z no))))
!(judge $input)
!(let 10 (branch-route red) (println! valid))
!(let 10 (branch-route green) (println! missed))
!(let 10 (branch-route blue) (println! wrong))
!(collapse (branch-route green))
(= (branch-route red) 10)
!(judge $input)
!(let 10 (branch-route red) (println! valid))
!(collapse (let 20 (branch-route blue) independent))
(= (branch-route red) 30)
!(judge $input)
!(let 10 (branch-route red) (println! valid))
(= (branch-pair (Pair $x $x)) $x)
(= (branch-pair (Pair $x red)) red)
!(collapse (let red (branch-pair (Pair red red)) same))
!(collapse (let red (branch-pair (Pair blue red)) yes))
!(collapse (let red (branch-pair (Pair blue blue)) wrong))
!(collapse (let red (branch-pair (Pair blue green)) wrong))
""")
        for lane in ("he", "petta"):
            command = [self.compiler[0], "--lang", lane]
            actual = run(command, source)
            reference = run(command, source, env=dict(os.environ,
                CETTA_PREPARED_PURE_REFERENCE="1", CETTA_OPEN_EQUATIONS_REFERENCE="1"))
            assert actual.stdout == reference.stdout and not actual.stderr, (lane, actual, reference)
            answers = [line.strip("[]") for line in actual.stdout.splitlines()]
            assert answers[:5] == ["valid"] * 5 and not {"missed", "wrong"}.intersection(answers)
            assert ("((branch-route green))" in answers) == (lane == "he")
            assert "(independent)" in answers and answers[-4:] == ["(same same)", "(yes)", "()", "()"]
        # A floating input can match two integer patterns in he-compat,
        # even though the integers are distinct. PeTTa keeps number kinds.
        source.write_text("""
(= (branch-number 1) i)
(= (branch-number 1.0) f)
(= (branch-large 9007199254740992) a)
(= (branch-large 9007199254740993) b)
!(collapse (branch-number 1))
!(collapse (branch-number 1.0))
!(collapse (branch-large 9007199254740992.0))
""")
        for lane, profile, expected in (
                ("he", "he", ["(i f)", "(i f)", "(a)"]),
                ("he", "he-dtt", ["(i f)", "(i f)", "(a)"]),
                ("he", "he-compat", ["(i f)", "(i f)", "(a b)"]),
                ("petta", "extended", ["(i)", "(f)", "()"])):
            command = [self.compiler[0], "--lang", lane, "--profile", profile]
            actual = run(command, source)
            reference = run(command, source, env=dict(os.environ,
                CETTA_PREPARED_PURE_REFERENCE="1", CETTA_OPEN_EQUATIONS_REFERENCE="1"))
            assert actual.stdout == reference.stdout and not actual.stderr, (lane, actual, reference)
            assert [line.strip("[]") for line in actual.stdout.splitlines()] == expected
        print("HE and PeTTa retained cold misses, ordered duplicates, destination checks, updates and effects.")

    def parallel(self):
        for f, n in {"parallel": 6, "channels": 3, "dispatch": 2, "counters": 2}.items():
            text = Path(f"examples/oslf/{f}.tcalc").read_text()
            _, ordinary, serial = self.compare(text, True, groups=n)
            if f in ("counters", "channels", "dispatch"):
                assert receipt(serial)["indexed"] > 0
                assert receipt(run(self.cmd, "--run", self.program, self.proof, "threads=4"))["indexed"] > 0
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

    def positive_inputs(self):
        resting = "(step one)(transform spin (take (loop $x)) (make (loop $x))) (idle)"
        proof, _, state = self.compare(resting, True, want=["(outcome (idle))"])
        assert proof["unreachable_rules"] == [0] and proof["order_proof"]["drivers"] == [None]
        assert work(state) == 1 and states(state) == 1 and "(cycle false)" in state.stdout
        running = resting + "(loop live)"
        self.compare(running, False, proof)
        _, _, loop = self.compare(running, False)
        assert "(cycle true)" in loop.stdout
        # A cycle of offered heads needs its first positive occurrence.
        # An absent input excludes the first writer even if it competes
        # with an enabled take. Keep the original declaration numbers.
        source = ("(step one)"
                  "(transform divert (take (queued $i)) (read (permit)) (make (lost $i)))"
                  "(transform unlock (take (lock)) (make (permit)))"
                  "(transform lock (take (permit)) (make (lock)))"
                  "(transform deliver (take (queued $i)) (make (confirmed $i)))"
                  "(queued a)(queued b)")
        proof, _, serial = self.compare(source, True, groups=2,
                                        want=["(outcome (confirmed a) (confirmed b))"])
        assert proof["unreachable_rules"] == [0, 1, 2] and proof["order_proof"]["drivers"][:3] == [None] * 3
        assert "positive inputs reach 1 of 4" in serial.stderr
        for mutate in ("absent", "invent", "rank"):
            bad = deepcopy(proof)
            if mutate == "absent":
                del bad["unreachable_rules"]
            elif mutate == "invent":
                bad["unreachable_rules"].append(3)
            else:
                bad["order_proof"]["drivers"][0] = [0, 1, 0]
            self.compare(source, False, bad)
        activated = source + "(lock)"
        actual, _, full = self.compare(activated, False)
        assert "unreachable_rules" not in actual and "(cycle true)" in full.stdout
        self.compare(activated, False, proof)
        # A matching outer carrier alone is insufficient. Leave its
        # incompatible ports waiting for later products, even across a
        # cycle, and treat a dynamic product field conservatively.
        same = ("(step one)"
                "(transform select (take (job $x)) (make (reply $x)))"
                "(transform override (take (job cold)) (make (hidden)))"
                "(job hot)(job warm)")
        blocked, _, _ = self.compare(same, True, groups=2)
        assert blocked["unreachable_rules"] == [1]
        for transition in ("(transform send (take (gate)) (make (job cold))) (gate)",
                           "(transform send (take (gate $k)) (make (job (@apply $k unit)))) (gate (z. cold))"):
            wakes, _, result = self.compare(same + transition, True)
            assert "unreachable_rules" not in wakes and len(outcomes(result)) == 2
            assert any("(hidden)" in x for x in outcomes(result))
        # An active higher-order output can wake a later rule. One
        # inert copy of a different width does not supply the missing input.
        pipeline = ("(step one)"
                    "(transform sink (take (pending $id $v)) (make (out $id $v)))"
                    "(transform blocked (take (wait $x)) (make (pending $x ignored)))"
                    "(transform open (take (go $id $k)) (make (pending $id (@apply $k unit))))"
                    "(go a (x. (inner. (pair x inner)))) (go b (v. (box v))) (wait)")
        facts, _, checked = self.compare(pipeline, True, groups=2)
        assert facts["unreachable_rules"] == [1] and "(out a (inner. (pair unit inner)))" in checked.stdout
        assert "(out b (box unit))" in checked.stdout and "(wait)" in checked.stdout
        if self.compiler:
            # A large number of unrelated declarations should incur
            # only linear planning work when the active fragment is fixed.
            costs = []
            for n in (100, 200, 400):
                inactive = "".join(f"(transform r{i} (take (block{i} $x)) (make (ghost{i} $x)))" for i in range(n))
                self.program.write_text(pipeline + inactive)
                result = run(self.compiler, "--oslf-schedule", self.program)
                assert result.stdout == checked.stdout and f"positive inputs reach 2 of {n+3}" in result.stderr
                costs.append(receipt(result)["planning"])
            assert 0 < costs[1]-costs[0] and costs[2]-costs[1] == 2 * (costs[1]-costs[0])
        print("Positive inputs woke only supported declarations and retained binder spellings and live races.")

    def slots(self):
        source = ("(step one)"
                  "(transform unused (take (stale $i)) (make (cell $i idle)))"
                  "(transform serve (take (job $i $value) (cell $i $k)) (make (reply $i (@apply $k $value))))"
                  "(job east alpha)(job west beta)"
                  "(cell east (x. (inner. (pair x inner)))) (cell west (v. (box v)))")
        proof, _, fast = self.compare(source, True, groups=2,
            want=["(outcome (reply east (inner. (pair alpha inner))) (reply west (box beta)))"])
        assert proof["unreachable_rules"] == [0] and receipt(fast)["indexed"] > 0
        assert any(k["head"] == "cell" and k["argument"] == 0 for k in proof["at_most_one_per_key"])
        # A second cell invalidates the slot in the whole program. Its
        # alternatives must remain visible alongside the independent key.
        conflict = source + "(cell west (w. (other w)))"
        facts, ordinary, checked = self.compare(conflict, True)
        assert len(outcomes(checked)) == 2 and outcomes(checked) == outcomes(ordinary)
        assert not any(k["head"] == "cell" and k["argument"] == 0 for k in facts["at_most_one_per_key"])
        bad = deepcopy(facts)
        bad["at_most_one_per_key"] = proof["at_most_one_per_key"]
        self.compare(conflict, False, bad)
        self.compare(conflict, False, proof)
        # An application can produce a different key. The residual must
        # see all rows and perform ordinary scoped matching in that case.
        changed = source.replace("(reply $i", "(reply (@apply (z. west) $i)")
        changed += "(transform consume (take (reply $i $arg) (token $i)) (make (seen $arg))) (token west)"
        _, _, both = self.compare(changed, True)
        assert len(outcomes(both)) == 2
        print("Checked singleton probes retained scoped arguments and both outcomes of a key collision.")

    def wakeups(self):
        # Every stage is reachable but only one is ready at a time.
        # Cross both boundaries at which adjacent declarations share
        # conservative activation bits.
        for n in (3, 63, 64, 65, 128, 129):
            source = "(step one)(p0)" + "".join(
                f"(transform r{i} (take (p{i})) (absent (stop)) (make (p{i+1})))" for i in range(n))
            proof, _, fast = self.compare(source, True, want=[f"(outcome (p{n}))"])
            counts = receipt(fast)
            assert states(fast) == n + 1 and counts["skipped"] >= n-1, (n, counts)
            assert "unreachable_rules" not in proof
            assert proof["effects"]["rules"][0]["reconsider"] == [0, 1]
            if n == 65:
                # Deleting a wake edge must invalidate the whole image.
                proof["effects"]["rules"][0]["reconsider"] = [0]
                self.compare(source, False, proof)
        # Every local chain uses its own masks over its own key. Both
        # ordered answers and the names of the supplied continuations survive.
        staged = ("(step one)"
                  "(transform start (take (job $i $k)) (make (pending $i $k)))"
                  "(transform relay (take (pending $i $k)) (make (ready $i $k)))"
                  "(transform send (take (ready $i $k)) (make (sent $i (@apply $k unit))))"
                  "(job east (x. (inner. (pair x inner)))) (job west (y. (box y)))")
        _, _, checked = self.compare(staged, True, groups=2,
            want=["(outcome (sent east (inner. (pair unit inner))) (sent west (box unit)))"])
        assert receipt(checked)["skipped"] > 0
        parallel = run(self.cmd, "--run", self.program, self.proof, "threads=2")
        assert receipt(parallel)["skipped"] > 0
        # A counted abstraction observes only its rigid carrier. Count
        # physical duplicates and preserve every authored binder.
        counted = ("(step one)"
                   "(transform submit (take (job $s $k)) (count 2 (v. (vote $s v))) (make (pending $s $k)))"
                   "(transform send (take (pending $s $k)) (absent (stop $s)) (make (sent $s (@apply $k unit))))"
                   "(job east (x. (inner. (pair x inner)))) (job west (y. (box y)))"
                   "(vote east ann) (vote east ann) (vote west bob) (vote west clara)")
        facts, _, checked = self.compare(counted, True, groups=2,
            want=["(outcome (sent east (inner. (pair unit inner))) (sent west (box unit))"
                  " (vote east ann) (vote east ann) (vote west bob) (vote west clara))"])
        assert facts["effects"]["rules"][1]["reconsider"] == [1] and receipt(checked)["skipped"]
        _, _, blocked = self.compare(counted + "(stop east)", True, groups=2)
        assert "(pending east (x. (inner. (pair x inner))))" in outcomes(blocked)[0]
        _, _, merged = self.compare("(space set)" + counted, True, groups=2)
        assert "(job east (x. (inner. (pair x inner))))" in outcomes(merged)[0]
        # Both indexed reads below are tests. The single candidate of
        # a negative read still has to match its remaining payload.
        single = (counted.replace("(count 2 ", "(count 1 ")
                  .replace("(stop $s)", "(stop $s bad)")
                  .replace("(vote east ann) (vote east ann)", "(vote east ann)")
                  .replace("(vote west clara)", "(stop east good) (stop west bad)"))
        proof, _, fast = self.compare(single, True, groups=2,
            want=["(outcome (pending west (y. (box y))) (sent east (inner. (pair unit inner)))"
                  " (stop east good) (stop west bad) (vote east ann) (vote west bob))"])
        assert receipt(fast)["indexed"] and receipt(run(
            self.cmd, "--run", self.program, self.proof, "threads=2"))["indexed"]
        duplicate = single + "(vote east ann)"
        facts, _, observed = self.compare(duplicate, True, groups=2)
        assert "(job east (x. (inner. (pair x inner))))" in outcomes(observed)[0]
        assert all(k["head"] != "vote" for k in facts["at_most_one_per_key"])
        facts["at_most_one_per_key"] = proof["at_most_one_per_key"]
        self.compare(duplicate, False, facts)
        # A conflicting insert or removal can invalidate the count.
        # The bound index can match any value in its position.
        for update in ("(take (signal)) (make (vote east bob))",
                       "(take (signal) (vote east ann))"):
            hazard = ("(step one)(transform count (take (job)) (count 2 (v. (vote east v))) (make (ok)))"
                      f"(transform edit {update}) (vote east ann) (vote east ann) (signal) (job)")
            conflicts, _, result = self.compare(hazard, False)
            assert 0 in conflicts["effects"]["rules"][1]["reconsider"] and len(outcomes(result)) == 2
        # A writer can preserve every count in a field even while
        # replacing the data stored in that field.
        counters = Path("examples/oslf/counters.tcalc").read_text().replace(
            "(make (counter", "(count 1 (v. (counter $scope v))) (make (counter")
        proof, _, fast = self.compare(counters, True, groups=2,
            want=["(outcome (counter client (succ (succ zero))) (counter server (succ zero)))"])
        assert proof["at_most_one_per_key"] and receipt(fast)["indexed"] > 0
        self.compare(counters.replace("(make (counter $scope", "(make (counter client"), False)
        absence = ("(step one)(transform check (take (job)) (absent (stop east)) (make (accepted)))"
                   "(transform tick (take (signal) (stop east)) (make (stop east) (ready)))"
                   "(job) (signal) (stop east)")
        facts, _, _ = self.compare(absence, True, want=["(outcome (job) (ready) (stop east))"])
        assert facts["effects"]["rules"][1]["reconsider"] == [1]
        changed = absence.replace("(make (stop east)", "(make (stop west)")
        facts, _, _ = self.compare(changed, False)
        assert facts["effects"]["rules"][1]["reconsider"] == [0, 1]
        # Test each premise of the count argument, including occurrences
        # merged by a set and a value transported across the observed key.
        for pattern, before, made, unique, independent in (
                ("east v", "east east", "(vote east west)", False, True),
                ("east v", "east east", "(vote east (f. (inside f)))", False, True),
                ("v v", "east east", "(vote east west)", False, False),
                ("east (wrap v)", "east (wrap east)", "(vote east west)", False, False),
                ("east v", "east east", "(vote (@apply (x. west) east) west)", False, False),
                ("east v", "east east", "(vote east west) (vote east north)", False, False),
                ("east v", "east east", "(vote east west)", True, False)):
            store, extra, n = ("set", "(vote east west)", 2) if unique else ("multiset", "", 1)
            program = (f"(step one)(space {store})"
                       f"(transform examine (take (go)) (count {n} (v. (vote {pattern}))) (make (ok)))"
                       f"(transform change (take (vote {before})) (make {made}))"
                       f"(go) (vote {before}) {extra}")
            facts, _, observed = self.compare(program, independent)
            assert (0 not in facts["effects"]["rules"][1]["reconsider"]) == independent
            assert len(outcomes(observed)) == (1 if independent else 2)
        # A dynamically supplied operator can change the observation
        # itself. A bare index there never proves a fixed projection.
        for port in ("($h v)", "(@apply $h v)"):
            dynamic = ("(step one)"
                       f"(transform check (take (go $h)) (count 1 (v. {port})) (make (accepted)))"
                       "(transform change (take (row a)) (make (row b))) (go row) (row a)")
            image, _, _ = self.compare(dynamic, False)
            assert 0 in image["effects"]["rules"][1]["reconsider"]
        print("Activation rechecked affected rules at each step across independent guarded and scoped paths.")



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
            for result in (serial, two, four):
                counts = receipt(result)
                assert counts["execution"] <= cap
                if "(finished false)" in result.stdout:
                    assert not outcomes(result) and counts["discarded"] == counts["execution"]
                else:
                    assert outcomes(result) == expected
            assert ("(finished true)" in two.stdout) == ("(finished true)" in four.stdout)
            if "independent groups" in two.stderr:
                accepted += 1
                assert "(finished true)" in two.stdout and outcomes(two) == expected
                extra += "(finished false)" in serial.stdout
                assert two.stdout == four.stdout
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
        # A packed numeral can materialize more terms when read.
        # Its table therefore stays with the ordinary explorer.
        digits = ("(binary-digits zero even odd) (step one)"
                  "(transform fire (take (job $n)) (make (reply $n)))"
                  "(job (even (odd zero))) (job (odd zero))")
        image, _, _ = self.compare(digits, False,
            want=["(outcome (reply (even (odd zero))) (reply (odd zero)))"])
        assert image["effects"]["dependency_scope"] == "all" and not image["order_proof"]
        # Collections and sort judgments inspect more than a positive
        # port. Their images must remain readable and conservative.
        for kind, source in (
                ("collect", "(step one)(transform gather (take (go)) (collect (x. (a x)) $rows)"
                            " (make (list $rows))) (go) (a 7)"),
                ("formed", "(step one)(transform well (take (job $x)) (check (formed $x Nat))"
                           " (make (ok $x))) (job 4)")):
            facts, _, _ = self.compare(source, False)
            assert facts["effects"]["dependency_scope"] == "all"
            assert facts["effects"]["rules"][0]["checks"][0]["kind"] == kind
        for program in [
            "(step one)(transform a (take (p)) (read (q)) (make (yes)))(transform b (take (q)))(p)(q)",
            "(step one)(transform a (take (p)) (make (yes)))(transform b (take (p)) (make (no)))(p)",
            "(step one)(transform a (take (p)) (make (new $x)))(p)",
            "(step one)(transform same (take (p)) (make (p)))(p)",
            clocks(3) + "(halt (done 1))",
            clocks(3) + "(clock $unknown)",
            clocks(3).replace("(step one)", "(step maximal)"),
            clocks(2) + "(await (take (clock 0)) (make (stolen)))",
            clocks(2) + "(whenever (take (clock 1)) (make (stolen)))",
            clocks(2) + '(@scope "T" (x. (watch x)))',
            clocks(2) + "(transform deploy (take (token)) (make (await (take (clock 0)) (make (stolen))))) (token)",
        ]:
            declined, _, _ = self.compare(program, False)
            if any(word in program for word in ("(await ", "(whenever ", "(@scope ")):
                assert declined["effects"]["dependency_scope"] == "all"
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
                fallback(ordinary, checked)
                assert "observable binder spellings" in checked.stderr, checked
                if self.relay:
                    # Independent stores can choose different members of one
                    # alpha class. The core store must preserve every byte.
                    direct = run([self.relay], "--quiet", "--lang", "tcalc", "--no-oslf-schedule", "--num-threads", "2", self.program)
                    fallback(direct, checked)
                    native = run([self.relay], "--quiet", "--lang", "tcalc", "--no-oslf-schedule", self.program)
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
                fallback(normal, actual)
                assert "observable binder spellings" in actual.stderr
                if self.compiler:
                    ordinary = run(self.compiler, "--no-oslf-schedule", "-j", str(n), self.program)
                    checked = run(self.compiler, "-j", str(n), "--oslf-schedule", self.program)
                    fallback(ordinary, checked)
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
                excluded = facts.get("unreachable_rules", [])
                if excluded:
                    check_unreachable(rules, initial, excluded)
                terminals, cycle, size = enumerate_graph(rules, initial, facts)
                _, normal, actual = self.compare(text, bool(proof), proof=facts, want=terminals)
                assert states(normal) == size and ("(cycle true)" in actual.stdout) == cycle
            except AssertionError as error:
                raise AssertionError((seed, i, text, facts)) from error
            reached += size
            accepted += bool(proof)
            mixed += bool(proof and ("selected" in proof or any(
                d is None and j not in excluded for j, d in enumerate(proof["drivers"]))))
            cyclic += cycle
        if cases:
            store = "Set" if sets else "Multiset"
            print(f"{store} oracle agreed on {cases} programs, {reached} states, {cyclic} cyclic, "
                  f"{accepted} accepted schedules including {mixed} mixed.")

    def dependency_index(self):
        # A declaration with a constant field and a declaration with
        # a constant head describe the same chain. Reverse the source
        # order to check that readiness still chooses the same ranks.
        for fields, reverse in product((False, True), repeat=2):
            previous = parallel = None
            for n in (32, 64):
                def row(i):
                    return f"(stage east {i})" if fields else f"(stage{i} east)"

                order = list(reversed(range(n))) if reverse else list(range(n))
                position = {i: k for k, i in enumerate(order)}
                text = "(step one)" + row(0) + "".join(
                    f"(transform advance{i} (take {row(i)}) (absent (stop)) (make {row(i+1)}))"
                    for i in order)
                facts, _, checked = self.compare(text, True, want=[f"(outcome {row(n)})"])
                assert facts["order_proof"]["drivers"] == [[0, n-i, 0] for i in order]
                for i, effect in zip(order, facts["effects"]["rules"]):
                    targets = [position[i]] + ([position[i+1]] if i+1 < n else [])
                    assert effect["reconsider"] == sorted(targets)
                current = receipt(checked)["planning"]
                if previous is not None:
                    assert current < 3 * previous, (fields, reverse, previous, current)
                previous = current
                # Expose two actual keys under either encoding. A scan
                # of the full mutable-carrier list per rule or per trial
                # would cost four times as much on the second chain.
                body = text[text.index("(transform"):].replace("east", "$key")
                source = "(step one)" + row(0) + row(0).replace("east", "west") + body
                self.program.write_text(source)
                self.proof.write_text(run(self.cmd, "--ntt", self.program).stdout)
                both = run(self.cmd, "--run", self.program, self.proof, "threads=2")
                assert states(both) == 2*n + 1 and outcomes(both) == [
                    f"(outcome {row(n)} {row(n).replace('east', 'west')})"], both
                assert os.cpu_count() == 1 or "2 independent groups" in both.stderr
                current = receipt(both)["planning"]
                if parallel is not None:
                    assert current < 3 * parallel, (fields, reverse, parallel, current)
                parallel = current
        # Each component has two mutable keys. All read one permission
        # and a separate race keeps both outcomes. This graph has over
        # 2**32 interleavings, so check the resulting multisets directly.
        n = 17
        source = ("(step one)(budget 10000)(permit)(free)(request east)(request west)"
                  "(transform claim (take (free) (request $k)) (make (owner $k)))" +
                  "".join(f"(transform r{i} (take (task{i} $k)) (read (permit)) (make (done{i} $k)))"
                          f"(task{i} east)(task{i} west)" for i in reversed(range(n))))
        self.program.write_text(source)
        self.proof.write_text(run(self.cmd, "--ntt", self.program).stdout)
        results = [run(self.cmd, "--run", self.program, self.proof, f"threads={w}") for w in (1, 2, 4)]
        for i, result in enumerate(results):
            assert states(result) == 2*n + 3 and len(outcomes(result)) == 2
            if i and os.cpu_count() != 1:
                assert f"{2*n} independent groups" in result.stderr
            assert outcomes(result) == outcomes(results[0])
            assert all(result.stdout.count(f"(owner {k})") == result.stdout.count(f"(request {k})") == 1
                       for k in ("east", "west"))
            for terminal in outcomes(result):
                assert terminal.count("(permit)") == 1 and terminal.count("(done") == 2*n
                assert all(terminal.count(f"(done{j} {k})") == 1
                           for j in range(n) for k in ("east", "west"))
        print("Sparse dependencies and rank choices agreed across reordered heads and literal fields.")

    def count_model(self):
        """One edit, one counted reader, all small two-column stores."""
        rows = list(product(("east", "west"), repeat=2))
        patterns = [("east v", lambda a, b: a == "east"),
                    ("v east", lambda a, b: b == "east"),
                    ("v v", lambda a, b: a == b)]
        checked = scheduled = races = 0

        def atom(row):
            return f"(row {row[0]} {row[1]})"

        def elements(bag, store):
            return sorted(set(bag) if store == "set" else bag)

        edits = [(old, new, extra) for old, new in product(rows, repeat=2)
                 for extra in dict.fromkeys((old, new))]
        for store, (pattern, sees), (old, new, extra), n in product(
                ("set", "multiset"), patterns, edits, range(3)):
            before = elements([old, extra], store)
            after = before.copy()
            after.remove(old)
            after = elements(after + [new], store)
            first = sum(sees(*row) for row in before)
            last = sum(sees(*row) for row in after)
            # The edit must run at some point. An enabled reader can
            # precede it. A reader still enabled at the end must run.
            markers = ["(ok)"] if n in (first, last) else []
            if n != last:
                markers.append("(go)")
            final = " ".join(map(atom, after))
            want = [f"(outcome {marker} {final})" for marker in markers]
            source = (f"(step one)(space {store})"
                      f"(transform reader (take (go)) (count {n} (v. (row {pattern}))) (make (ok)))"
                      f"(transform writer (take (edit) {atom(old)}) (make {atom(new)}))"
                      f"(go) (edit) {atom(old)} {atom(extra)}")
            self.program.write_text(source)
            facts = json.loads(run(self.cmd, "--ntt", self.program).stdout)
            fast = facts["order_proof"] is not None
            if first != last:
                assert 0 in facts["effects"]["rules"][1]["reconsider"], (source, facts)
            self.compare(source, fast, proof=facts, want=want)
            checked += 1
            scheduled += fast
            races += len(markers) > 1
        assert checked == 504 and scheduled and races
        print(f"Counted reads agreed on {checked} edits, {scheduled} schedules and {races} races.")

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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--relay", type=Path)
    parser.add_argument("--host", action="store_true")
    parser.add_argument("--cases", type=int, default=32)
    parser.add_argument("--key-cases", type=int, default=8)
    parser.add_argument("--count-model", action="store_true")
    parser.add_argument("--budget-sweep", type=int, default=0)
    parser.add_argument("--seed", type=int, default=8359)
    args = parser.parse_args()
    command = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    with TemporaryDirectory() as work:
        check = Check(command, Path(work), args.relay.resolve() if args.relay else None)
        check.compiler_modes()
        check.planning_limits()
        check.branch_facts()
        check.parallel()
        check.positive_inputs()
        check.slots()
        check.wakeups()
        check.mixed()
        check.channels()
        check.spellings()
        check.budget_sweep(args.budget_sweep)
        check.sets()
        check.orders()
        check.dependency_index()
        if args.count_model:
            check.count_model()
        check.key_model(args.seed, args.key_cases)
        check.model(args.seed, args.cases)
        check.model(args.seed, args.cases, sets=True)
        print(f"Physically partitioned {check.parallel_count} cases with identical 2- and 4-thread output.")


if __name__ == "__main__":
    main()
