#!/usr/bin/env python3
"""Transforms have legal outcomes, on the cursor route and the materializing one."""

import itertools
import os
from pathlib import Path
import random
import re
import resource
import signal
import subprocess
import sys
import tempfile

from check_transform_differential import canonical, statements

ROOT = Path(__file__).resolve().parents[2]
# Each process of this check has its programs to itself.
OWNED = tempfile.TemporaryDirectory(prefix="transform-stream-", dir=ROOT / "runtime")
WORK = Path(OWNED.name)
REFERENCE = "CETTA_TRANSFORM_CURSOR_REFERENCE"


def source(lines):
    return "\n".join(lines) + "\n"


def run(binary, text, name, reference=False, timeout=120, extra_env=None):
    path = WORK / f"{name}.metta"
    path.write_text(text)
    env = dict(os.environ)
    if extra_env:
        env.update(extra_env)
    if reference:
        env[REFERENCE] = "1"
    else:
        env.pop(REFERENCE, None)
    command = [binary, "--lang", "petta", "--profile", "extended", str(path)]
    return subprocess.run(command, cwd=ROOT, env=env, capture_output=True,
                          text=True, timeout=timeout)


def observed(proc, program):
    """What PROGRAM prints after its setup: each import and each added atom it
    starts with prints true, a bound name nothing, and the run ends well."""
    setup = [form[0] for form in itertools.takewhile(
        lambda form: form[0] in ("import!", "bind!", "add-atom"), statements(program))]
    done = ["true"] * (len(setup) - setup.count("bind!"))
    lines = proc.stdout.splitlines()
    if proc.returncode or lines[:len(done)] != done:
        raise AssertionError(f"exit {proc.returncode}, setup {lines[:len(done)]}, "
                             f"stderr {proc.stderr!r}; {program}")
    return lines[len(done):]


def exchanged(text):
    """TEXT with the symbols a and b exchanged."""
    return re.sub(r"(?<![$\w])[ab](?!\w)", lambda symbol: "ba"["ab".index(symbol[0])], text)


def require(proc, program, legal, where):
    """After its setup PROC prints one of the outcomes LEGAL of PROGRAM and
    nothing else.  A space promises no order of its answers, so a program that
    reads the same with a and b exchanged may choose either: such outcomes
    are legal too."""
    if sorted(exchanged(program).splitlines()) == sorted(program.splitlines()):
        legal = [*legal, *([exchanged(line) for line in lines] for lines in legal)]
    got = observed(proc, program)
    if canonical("\n".join(got), program) not in [
            canonical("\n".join(lines), program) for lines in legal]:
        raise AssertionError(f"{where}: got {got}, legal {legal[:4]}, stderr {proc.stderr!r}")


def cost(binary, text, expected, machine="1"):
    """(processor seconds, peak KiB) of a run that prints EXPECTED last."""
    path = WORK / "cost.metta"
    path.write_text(text)
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    proc = subprocess.Popen(
        [sys.executable, str(ROOT / "tests/support/peak_rss.py"), binary,
         "--lang", "petta", "--profile", "extended", str(path)], cwd=ROOT,
        env=dict(os.environ, CETTA_PETTA_SEARCH_MACHINE=machine),
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        output, errors = proc.communicate(timeout=60)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)  # the engine too, not its parent alone
        proc.communicate()
        raise AssertionError(f"ran past 60 s: {text[-300:]}") from None
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    answer, peak = ["", "", *output.splitlines()][-2:]
    if proc.returncode or answer != expected:
        raise AssertionError(f"exit {proc.returncode}, {answer!r}, expected {expected!r}; "
                             f"{errors!r}; {text[-300:]}")
    return (after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime,
            int(peak.split()[1]))


def grows_linearly(binary, program, n, expected, machine="1"):
    """Eight times the input may cost sixteen times the time, plus 50 ms for
    noise: linear work costs eight times as much, quadratic sixty-four."""
    small, large = (min(cost(binary, program(size), expected(size), machine)[0]
                        for _ in range(3)) for size in (n, 8 * n))
    if large > 16 * small + 0.05:
        raise AssertionError(f"{small:.2f} s at {n}, {large:.2f} s at {8 * n}: "
                             f"{program(1)}")


def join_program(n, mode="take", template="claimed"):
    lines = ["!(bind! &join (new-space))"]
    lines += [f"!(add-atom &join (left {i}))" for i in range(n)]
    lines += [f"!(add-atom &join (right {i}))" for i in range(n)]
    lines += [f"!(once (transform &join (, ({mode} (left $x)) ({mode} (right $y))) "
              f"({template} $x $y)))"]
    return source(lines)


def acceptance(binary):
    n = 12
    atoms = [f"({side} {i})" for side in ("left", "right") for i in range(n)]
    program = join_program(n) + "!(kept (collapse (match &join $x $x)))\n"
    require(run(binary, program, "once_over_product"), program,
            [[f"(claimed {left[6:-1]} {right[7:-1]})",
              f"(kept ({' '.join(atom for atom in atoms if atom not in (left, right))}))"]
             for left, right in itertools.product(atoms[:n], atoms[n:])], "once over a product")
    print(f"PASS: a once over {n * n} pairs takes one pair and leaves every other atom")

    n = 100
    lines = ["!(bind! &s (new-space))"]
    lines += [f"!(add-atom &s (item {i}))" for i in range(n)]
    lines += ["!(answers (collapse (once (transform &s (, (read (item $x)) (take (item $x)))"
              " (got $x)))))",
              "!(remaining (sort-atom (collapse (match &s (item $x) $x))))"]
    require(run(binary, source(lines), "long_rejected_prefix"), source(lines),
            [["(answers ())", f"(remaining ({' '.join(map(str, range(n)))}))"]],
            "a long rejected prefix")
    print(f"PASS: {n} rejected candidates are fully observed without changing the store")

    lines = ["!(bind! &s (new-space))"]
    lines += [f"!(add-atom &s (left {i}))" for i in range(200)]
    lines += [f"!(add-atom &s (right {i}))" for i in range(200, 400)]
    lines += ["!(answers (collapse (once (transform &s (, (read (left $x)) (read (right $x)))"
              " (claimed $x)))))"]
    require(run(binary, source(lines), "disjoint_join"), source(lines), [["(answers ())"]],
            "a join without a shared key")

    effectful_resume = """!(bind! &s (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
!(select 1 (transform &s (take (item $x))
  (let $_ (add-atom &s (item c)) (empty))))
!(remaining (collapse (match &s $x $x)))
"""
    require(run(binary, effectful_resume, "effectful_resume_gate"), effectful_resume,
            [["(remaining ((item c) (item c)))"]], "inserts during a call")
    print("PASS: later inserts stay outside the captured two-candidate view through exhaustion")

    small_full_drain = """!(bind! &s (new-space))
!(add-atom &s (p a))
!(add-atom &s (p b))
!(add-atom &s (q 1))
!(add-atom &s (q 2))
!(all (collapse (transform &s (, (take (p $x)) (take (q $y))) (pair $x $y))))
!(remaining (size-atom (collapse (match &s $x $x))))
"""
    proc = run(binary, small_full_drain, "small_full_drain_policy")
    require(proc, small_full_drain, [["(all ((pair a 1) (pair b 2)))", "(remaining 0)"]],
            "small full drain")

    lines = ["!(bind! &s (new-space))"]
    lines += [f"!(add-atom &s (p {i}))" for i in range(8)]
    lines += [f"!(add-atom &s (q {i}))" for i in range(8)]
    lines += ["!(all (collapse (transform &s (, (take (p $x)) (take (q $y))) (pair $x $y))))",
              "!(remaining (size-atom (collapse (match &s $x $x))))"]
    drained, *rest = observed(run(binary, source(lines), "full_drain"), source(lines))
    pairs = re.fullmatch(r"\(all \(((?:\(pair \d \d\) ?){8})\)\)", drained)
    if rest != ["(remaining 0)"] or not pairs or [
            sorted(side) for side in zip(*re.findall(r"(\d) (\d)", pairs[1]))
            ] != [list("01234567")] * 2:
        raise AssertionError(f"full drain did not pair each atom once: {drained!r}, {rest!r}")
    print("PASS: full drains of 2 by 2 and 8 by 8 takes pair every atom")

    lines = ["!(bind! &s (new-space))"]
    lines += [f"!(add-atom &s (item {i}))" for i in range(100)]
    lines += ["!(once (transform &s (take (item $x)) (item c) &s))",
              "!(remaining (size-atom (collapse (match &s $x $x))))",
              "!(copies (size-atom (collapse (match &s (item c) $x))))"]
    require(run(binary, source(lines), "destination_is_source"), source(lines),
            [["1", "(remaining 100)", "(copies 1)"]], "a once into its own source")
    print("PASS: a once into its own source takes one atom and makes one")


def first_firing_demand(binary):
    start = """!(bind! &s (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
"""
    take = "(transform &s (take (item $x)) (empty))"
    claim = "(= (claim $space) (transform $space (take (item $x)) (empty)))\n"
    first_take = ["(result ())", "(remaining ((item b)))"]
    other_take = ["(result ())", "(remaining ((item a)))"]
    cases = {
        "empty_once_template": (
            "!(result (collapse (once (transform &s (take (item $x)) (empty)))))",
            ["(result ())", "(remaining ((item b)))"]),
        "once_forwarded_let": (
            f"!(result (collapse (once (let $r {take} $r))))", first_take),
        "once_forwarded_chain": (
            f"!(result (collapse (once (chain {take} $r $r))))", first_take),
        "once_returned_call": (
            claim + "!(result (collapse (once (claim &s))))", first_take),
        "once_forwarded_call": (
            claim + "(= (wrap $space) (let $r (claim $space) $r))\n"
            "!(result (collapse (once (wrap &s))))", first_take),
        "once_returned_if_branch": (
            claim + "!(result (collapse (once (if True (claim &s) other))))",
            first_take),
        "once_forwarded_let_star": (
            f"!(result (collapse (once (let* (($a 1) ($r {take})) $r))))", first_take),
        "once_forwarded_unify_branch": (
            f"!(result (collapse (once (unify a a {take} other))))", first_take, other_take),
        "once_forwarded_unify_else_branch": (
            f"!(result (collapse (once (unify a b other {take}))))", first_take, other_take),
        "once_does_not_limit_an_earlier_let_star_binding": (
            "(= (reply a) (empty)) (= (reply b) later)\n"
            "!(result (collapse (once (let* (($r (transform &s (take (item $x)) "
            "(reply $x))) ($a 1)) $r))))",
            ["(result (later))", "(remaining ())"],
            ["(result (later))", "(remaining ((item a)))"]),
        "once_returned_runtime_dispatch": (
            "!(import! &self (library lib_transform))\n"
            "(= (claim $space $op) ($op $space (take (item $x)) (empty)))\n"
            "!(result (collapse (once (claim &s transform))))", first_take),
        "once_returned_call_in_equation": (
            claim + "(= (wrap $space) (once (claim $space)))\n"
            "!(result (collapse (wrap &s)))", first_take),
        "once_tries_later_alternatives_after_answerless_firing": (
            claim + "(= (claim $space) (transform $space (take (item $x)) (got $x)))\n"
            "!(result (collapse (once (claim &s))))",
            ["(result ((got b)))", "(remaining ())"]),
        "once_retries_rejected_firing": (
            "(= (claim $space) (transform $space (take (missing $x)) (empty)))\n"
            + claim + "!(result (collapse (once (claim &s))))", first_take),
        "once_does_not_limit_earlier_work": (
            "(= (reply a) (empty)) (= (reply b) later)\n"
            "!(result (collapse (once (let $r (transform &s (take (item $x)) (reply $x)) "
            "(Box $r)))))",
            ["(result ((Box later)))", "(remaining ())"],
            ["(result ((Box later)))", "(remaining ((item a)))"]),
        "select_keeps_answer_demand": (
            claim + "!(result (collapse (select 1 (claim &s))))",
            ["(result ())", "(remaining ())"]),
        "empty_once_packet": (
            "!(result (collapse (once (transform &s (take (item $x)) (,)))))",
            ["(result ())", "(remaining ((item b)))"]),
        "empty_all_extension": (
            "!(result (collapse (once (transform &s "
            "(, (take (item $x)) (all (missing $y))) (got $x)))))",
            ["(result ())", "(remaining ((item b)))"]),
        "first_valid_firing": (
            "!(add-atom &s (item b))\n"
            "!(result (collapse (once (transform &s "
            "(, (take (item $x)) (take (item $x))) (empty)))))",
            ["(result ())", "(remaining ((item a)))"]),
        "later_answer_after_take": (
            "(= (reply a) (empty)) (= (reply b) later)\n"
            "!(result (collapse (once (transform &s (take (item $x)) (reply $x)))))",
            ["(result ())", "(remaining ((item b)))"],
            ["(result (later))", "(remaining ((item a)))"]),
        "later_answer_in_same_firing": (
            "!(result (collapse (once (transform &s (take (item $x)) (, (empty) (got $x))))))",
            ["(result ((got a)))", "(remaining ((item b)))"]),
        "once_in_compiled_equation": (
            "(= (claim $space) (once (transform $space (take (item $x)) (empty))))\n"
            "!(result (collapse (claim &s)))",
            ["(result ())", "(remaining ((item b)))"]),
        "once_in_transaction": (
            "!(result (transaction (collapse (once (transform &s (take (item $x)) (empty))))))",
            ["(result ())", "(remaining ((item b)))"]),
        "once_forwarded_in_transaction": (
            f"!(result (transaction (collapse (once (let $r {take} $r)))))",
            first_take),
        # Compiled proposals run in each choice's working image. Only
        # taking b can leave the witness a required by the continuation.
        "compiled_proposal_in_transaction": (
            "!(import! &self (library lib_tcalc_control))\n"
            "!(result (collapse (tcalc:commit-first "
            "((take &s (item $x)) (read &s (item a))) $x)))",
            ["(result (b))", "(remaining ((item a)))"]),
        "compiled_proposal_failed_continuation": (
            "!(import! &self (library lib_tcalc_control))\n"
            "!(result (collapse (tcalc:commit-first "
            "((take &s (item $x)) (make &s (tentative $x)) (fail)) $x)))",
            ["(result ())", "(remaining ((item a) (item b)))"]),
        "answerless_transaction_rolls_back": (
            "!(result (collapse (transaction (once (transform &s (take (item $x)) (empty))))))",
            ["(result ())", "(remaining ((item a) (item b)))"]),
        "read_once_keeps_answer_demand": (
            "(= (reply a) (empty)) (= (reply b) later)\n"
            "!(result (collapse (once (transform &s (item $x) (reply $x)))))",
            ["(result (later))", "(remaining ((item a) (item b)))"]),
        "returned_read_keeps_answer_demand": (
            "(= (reply a) (empty)) (= (reply b) later)\n"
            "(= (look $space) (transform $space (item $x) (reply $x)))\n"
            "!(result (collapse (once (look &s))))",
            ["(result (later))", "(remaining ((item a) (item b)))"]),
    }
    for name, (body, *legal) in cases.items():
        program = start + body + "\n!(remaining (collapse (match &s $x $x)))\n"
        for machine in ("0", "1"):
            for reference in (False, True):
                proc = run(binary, program, name, reference=reference,
                           extra_env={"CETTA_PETTA_SEARCH_MACHINE": machine})
                require(proc, program, legal,
                        f"{name}, PeTTa machine={machine}, reference cursor={reference}")
    print(f"PASS: {len(cases)} first-firing cases cover returned calls, answerless takes "
          "and ordinary answer demand")

    authored = ("!(import! &self (library lib_transform_specs))\n" + start +
                "(= (claim $space) (tfs:run-first $space (take (item $x)) (empty) tfs:caller))\n"
                "!(result (collapse (let $r (claim &s) $r)))\n"
                "!(remaining (collapse (match &s $x $x)))\n")
    proc = run(binary, authored, "authored_first_packet")
    require(proc, authored, [first_take], "authored first packet")


def first_firing_reference(binary):
    """Native first-firing demand answers, and leaves the store, as the
    authored reference does. The reference writes tfs:run-first for each
    transform whose result returns to a once, and tfs:run for every other."""
    start = """!(bind! &s (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
"""
    native = (lambda space, sources, template:
              f"(transform {space} {sources} {template})",) * 2
    authored = (lambda space, sources, template:
                f"(tfs:run-first {space} {sources} {template} tfs:caller)",
                lambda space, sources, template:
                f"(tfs:run {space} {sources} {template} tfs:caller)")
    take = "(take (item $x))"
    cases = {
        "direct": (lambda F, S:
            f"!(result (collapse (once {F('&s', take, '(empty)')})))",
            ["(result ())", "(remaining ((item b)))"]),
        "direct_answer": (lambda F, S:
            f"!(result (collapse (once {F('&s', take, '(got $x)')})))",
            ["(result ((got a)))", "(remaining ((item b)))"]),
        "let_wrapped": (lambda F, S:
            f"!(result (collapse (once (let $r {F('&s', take, '(empty)')} $r))))",
            ["(result ())", "(remaining ((item b)))"]),
        "function_wrapped": (lambda F, S:
            f"(= (claim $sp) {F('$sp', take, '(empty)')})\n"
            "!(result (collapse (once (claim &s))))",
            ["(result ())", "(remaining ((item b)))"]),
        "source_once": (lambda F, S:
            f"!(result (collapse {S('&s', '(once (take (item $x)))', '(empty)')}))",
            ["(result ())", "(remaining ((item b)))"]),
        "if_branch": (lambda F, S:
            f"(= (pick $c $sp) (if $c {F('$sp', take, '(empty)')} nothing))\n"
            "!(result (collapse (once (pick True &s))))",
            ["(result ())", "(remaining ((item b)))"]),
        "nested_function": (lambda F, S:
            f"(= (inner $sp) {F('$sp', take, '(empty)')})\n"
            "(= (outer $sp) (inner $sp))\n"
            "!(result (collapse (once (outer &s))))",
            ["(result ())", "(remaining ((item b)))"]),
        "chain": (lambda F, S:
            f"!(result (collapse (once (chain {F('&s', take, '(empty)')} $r $r))))",
            ["(result ())", "(remaining ((item b)))"]),
        "let_star_identity": (lambda F, S:
            f"!(result (collapse (once (let* (($a 1) ($r {F('&s', take, '(empty)')})) $r))))",
            ["(result ())", "(remaining ((item b)))"]),
        "unify_branch": (lambda F, S:
            f"!(result (collapse (once (unify a a {F('&s', take, '(empty)')} other))))",
            ["(result ())", "(remaining ((item b)))"], ["(result ())", "(remaining ((item a)))"]),
        "let_star_earlier_binding": (lambda F, S:
            f"!(result (collapse (once (let* (($r {S('&s', take, '(empty)')}) ($a 1)) $r))))",
            ["(result ())", "(remaining ())"]),
        "superpose_then_value": (lambda F, S:
            f"!(result (collapse (once (superpose ({F('&s', take, '(empty)')} done)))))",
            ["(result (done))", "(remaining ((item b)))"]),
        "two_transforms_then_value": (lambda F, S:
            "!(result (collapse (once (superpose ("
            f"{F('&s', '(take (item a))', '(empty)')} "
            f"{F('&s', '(take (item b))', '(empty)')} done)))))",
            ["(result (done))", "(remaining ())"]),
        "answerless_equation_then_fallback": (lambda F, S:
            f"(= (act $sp) {F('$sp', take, '(empty)')})\n"
            "(= (act $sp) fallback)\n"
            "!(result (collapse (once (act &s))))",
            ["(result (fallback))", "(remaining ((item b)))"]),
        "fallback_equation_first": (lambda F, S:
            "(= (act $sp) fallback)\n"
            f"(= (act $sp) {F('$sp', take, '(empty)')})\n"
            "!(result (collapse (once (act &s))))",
            ["(result (fallback))", "(remaining ((item a) (item b)))"]),
        "later_equation_answers": (lambda F, S:
            f"(= (claim $sp) {F('$sp', take, '(empty)')})\n"
            f"(= (claim $sp) {F('$sp', take, '(got $x)')})\n"
            "!(result (collapse (once (claim &s))))",
            ["(result ((got b)))", "(remaining ())"]),
        "let_uses_result": (lambda F, S:
            f"!(result (collapse (once (let $r {S('&s', take, '(empty)')} (seen $r)))))",
            ["(result ())", "(remaining ())"]),
        "collapse_inside": (lambda F, S:
            f"!(result (collapse (once (let $all (collapse {S('&s', take, '(got $x)')}) $all))))",
            ["(result (((got a) (got b))))", "(remaining ())"]),
        "select_one": (lambda F, S:
            f"!(result (collapse (select 1 {S('&s', take, '(empty)')})))",
            ["(result ())", "(remaining ())"]),
        "read_only_once": (lambda F, S:
            f"!(result (collapse (once {S('&s', '(item $x)', '(saw $x)')})))",
            ["(result ((saw a)))", "(remaining ((item a) (item b)))"]),
    }
    tail = "\n!(remaining (collapse (match &s $x $x)))\n"
    for name, (body, *legal) in cases.items():
        native_program = start + body(*native) + tail
        authored_program = ("!(import! &self (library lib_transform_specs))\n" +
                            start + body(*authored) + tail)
        for machine in ("0", "1"):
            for reference in (False, True):
                where = f"{name}, PeTTa machine={machine}, reference cursor={reference}"
                env = {"CETTA_PETTA_SEARCH_MACHINE": machine}
                ours = run(binary, native_program, "ffr_" + name,
                           reference=reference, extra_env=env)
                theirs = run(binary, authored_program, "ffr_authored_" + name,
                             reference=reference, extra_env=env)
                require(theirs, authored_program, legal, f"{where}, authored reference")
                require(ours, native_program, legal, f"{where}, native")
    print(f"PASS: {len(cases)} once forms answer and leave the store as the authored "
          "reference on both evaluator routes and both cursor modes")


def compiled_once_demand(binary):
    """A once that a compiled equation runs carries first-firing demand on the
    continuation that receives a transform's result unchanged, as the search
    machine's once does: through a returning equation, an identity let or
    chain, a let* whose body is its last binding, a selected if or case or
    unify branch, a sequence's or a constructor's last element, and the
    alternatives of a literal superpose, also when a program change sends a
    builtin entry's occurrence to the host. A let that computes another
    result, a let whose pattern is a structure, a let*'s earlier binding and
    an earlier constructor argument leave the transform under its own demand.
    Both routes and both cursor modes give the same answers and leave the
    same atoms."""
    items = """!(bind! &s (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
(= (pick a) (empty))
(= (pick b) (A b))
(= (id $x) $x)
(= (claim $sp) (transform $sp (take (item $x)) (pick $x)))
"""
    take = "(transform $sp (take (item $x)) (pick $x))"
    took_b = ["(result ((A b)))", "(remaining ((item a)))"]
    first = [["(result ())", "(remaining ((item b)))"], took_b]
    own = [["(result ((A b)))", "(remaining ())"], took_b]
    bodies = {
        "returned_call": ("(claim $sp)", first),
        "direct": (take, first),
        "identity_let": (f"(let $r {take} $r)", first),
        "identity_chain": (f"(chain {take} $r $r)", first),
        "if_branch": (f"(if True {take} other)", first),
        "case_arm": (f"(case 1 ((1 {take}) ($_ other)))", first),
        "sequence_last": (f"(progn (+ 1 1) {take})", first),
        "superpose_then_value": (f"(superpose ({take} done))",
                                 [["(result (done))", "(remaining ((item b)))"], took_b]),
        "constructor_last": (f"(Box {take})",
                             [first[0], ["(result ((Box (A b))))", "(remaining ((item a)))"]]),
        "nested_identity_let": (f"(let $a 1 (let $r {take} $r))", first),
        "let_star_identity": (f"(let* (($a 1) ($r {take})) $r)", first),
        "let_star_one_binding": (f"(let* (($r {take})) $r)", first),
        "unify_then_branch": (f"(unify a a {take} other)", first),
        "unify_else_branch": (f"(unify a b other {take})", first),
        "unify_branch_with_bindings": (f"(unify (pair $p $q) (pair 1 2) {take} other)", first),
        "let_computes_another_result": (f"(let $r {take} (id $r))", own),
        "let_with_structured_pattern": (f"(let (A $y) {take} (A $y))", own),
        "let_star_earlier_binding": (f"(let* (($r {take}) ($a 1)) $r)", own),
        "let_star_computes_another_result": (f"(let* (($a 1) ($r {take})) (id $r))", own),
        "earlier_constructor_argument": (f"(Pair {take} x)",
                                         [["(result ((Pair (A b) x)))", "(remaining ())"],
                                          ["(result ((Pair (A b) x)))", "(remaining ((item a)))"]]),
    }
    programs = {name: (items + f"(= (go $sp) (once {body}))\n", expected)
                for name, (body, expected) in bodies.items()}
    programs["two_bids_spend_one"] = (
        "!(bind! &s (new-space))\n!(add-atom &s (bid ann 5))\n!(add-atom &s (bid bob 7))\n"
        "(= (spend $sp) (transform $sp (take (bid $w $a)) (empty)))\n"
        "(= (go $sp) (once (spend $sp)))\n",
        [["(result ())", "(remaining ((bid bob 7)))"],
         ["(result ())", "(remaining ((bid ann 5)))"]])
    # A program change while the region runs sends a builtin entry's whole
    # occurrence to the host, which keeps the demand its result meets.
    changed = "(let $u (add-atom &self (= (late-fn) 2)) "
    programs["builtin_entry_after_program_change"] = (
        items + f"(= (go $sp) (once {changed}(superpose ({take} done)))))\n",
        [["(result (done))", "(remaining ((item b)))"], took_b])
    programs["builtin_entry_in_constructor_after_program_change"] = (
        items + f"(= (go $sp) (once {changed}(Box (superpose ({take} done))))))\n",
        [["(result ((Box done)))", "(remaining ((item b)))"],
         ["(result ((Box (A b))))", "(remaining ((item a)))"]])
    programs["answerless_take_leaves_second_atom"] = (
        items + "(= (go $sp) (once (transform $sp (take (item $x)) (empty))))\n",
        [first[0], ["(result ())", "(remaining ((item a)))"]])
    tail = "!(result (collapse (go &s)))\n!(remaining (collapse (match &s $x $x)))\n"
    for name, (program, expected) in programs.items():
        text = program + tail
        for machine in ("0", "1"):
            for reference in (False, True):
                where = f"{name}, PeTTa machine={machine}, reference cursor={reference}"
                proc = run(binary, text, "cod_" + name, reference=reference,
                           extra_env={"CETTA_PETTA_SEARCH_MACHINE": machine})
                require(proc, text, expected, where)
    print(f"PASS: {len(programs)} onces in compiled equations carry first-firing demand "
          "through returned results exactly as the search machine does, on both routes "
          "and both cursor modes")


def once_in_loops(binary):
    """Loops of a once over a call with several equations, whose later
    alternatives it does not need, and over one large argument."""
    def answer(text, name, machine):
        return observed(run(binary, text, name, extra_env={
            "CETTA_PETTA_SEARCH_MACHINE": machine}), text)

    def alternatives(later, n):
        lines = ["(= (alt $x) $x)"]
        for index in range(later):
            lines.append(f"(= (alt $x) (later{index} $x 64))")
            lines.append(f"(= (later{index} $x $k) (if (== $k 0) $x (later{index} $x (- $k 1))))")
        lines.append("(= (loop $n $s) (if (== $n 0) $s (loop (- $n 1) (+ $s (once (alt $n))))))")
        lines.append(f"!(loop {n} 0)")
        return source(lines)

    for machine in ("0", "1"):
        few_out = answer(alternatives(1, 100), "once_later_1", machine)
        many_out = answer(alternatives(15, 100), "once_later_15", machine)
        if few_out != ["5050"] or many_out != ["5050"]:
            raise AssertionError(f"once over alternatives, machine={machine}: "
                                 f"{few_out!r}, {many_out!r}")

    def loop(n, guard):
        return source([
            "!(bind! &s (new-space))",
            "(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (cons $n $acc))))",
            "(= (len $l) (if (== $l ()) 0 (let (cons $h $t) $l (+ 1 (len $t)))))",
            "(= (pick (cons $h $t)) $h)",
            "(= (pick $l) (len $l))",
            "(= (loop $n $big $s) (if (== $n 0) $s "
            f"(loop (- $n 1) $big (+ $s (once {guard})))))",
            f"!(let $big (build {n} ()) (loop {n} $big 0))",
        ])

    # A body that may write but runs no transform has no firing to limit, nor
    # has one whose untaken branch runs one.
    shapes = {"pure": "(pick $big)",
              "writes": "(if (== $n -1) (add-atom &self (never)) (pick $big))",
              "may_fire": "(if (== $n -1) (transform &s (take (item $x)) 0) (pick $big))"}
    for guard in shapes.values():
        for machine in ("0", "1"):
            grows_linearly(binary, lambda n: loop(n, guard), 500, str, machine)
    print("PASS: loops of onces over several equations give their sums, and over one "
          "large argument they are linear in the loop")


def named_fixtures(binary):
    fixtures = {
        "rejected_prefix": """!(bind! &s (new-space))
!(add-atom &s (item a))
!(add-atom &s (item a))
!(once (transform &s (, (read (item $x)) (take (item $x))) (got $x)))
!(remaining (collapse (match &s $x $x)))
""",
        "empty_producer": """!(bind! &s (new-space))
!(once (transform &s (take (missing $x)) (got $x)))
""",
        "empty_first_public_proposal": """!(bind! &e (new-space))
!(bind! &s (new-space))
!(add-atom &s (q a))
!(tf:propose &e ((take (p $x)) (take &s (q $y))) (pair $x $y))
""",
        "duplicates": """!(bind! &s (new-space))
!(add-atom &s (item a))
!(add-atom &s (item a))
!(once (transform &s (take (item $x)) (got $x)))
!(remaining (size-atom (collapse (match &s $x $x))))
""",
        "captured_binding": """!(bind! &s (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
!(let $who a (once (transform &s (take (item $who)) (got $who))))
!(remaining (collapse (match &s $x $x)))
""",
        "destination": """!(bind! &s (new-space))
!(bind! &d (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
!(once (transform &s (take (item $x)) (done $x) &d))
!(source-left (collapse (match &s $x $x)))
!(destination (collapse (match &d $x $x)))
""",
        "read_join": """!(bind! &s (new-space))
!(add-atom &s (p a))
!(add-atom &s (p b))
!(add-atom &s (q 1))
!(add-atom &s (q 2))
!(once (transform &s (, (read (p $x)) (read (q $y))) (pair $x $y)))
!(remaining (size-atom (collapse (match &s $x $x))))
""",
        "full_drain": """!(bind! &s (new-space))
!(add-atom &s (p a))
!(add-atom &s (p b))
!(add-atom &s (q 1))
!(add-atom &s (q 2))
!(all (collapse (transform &s (, (take (p $x)) (take (q $y))) (pair $x $y))))
!(remaining (size-atom (collapse (match &s $x $x))))
""",
        "open_atoms": """!(bind! &s (new-space))
!(add-atom &s (item $stored))
!(add-atom &s (item a))
!(once (transform &s (take (item $x)) (got $x)))
!(remaining (collapse (match &s $x $x)))
""",
        "generation_let_barrier": """!(bind! &s (new-space))
!(add-atom &s (item a))
(= (choose) a)
!(once (transform &s (, (let $x (choose)) (take (item $x))) (got $x)))
!(remaining (collapse (match &s $x $x)))
""",
        "answerless_nested_firings": """!(bind! &s (new-space))
!(bind! &d (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
!(add-atom &d (job x))
!(add-atom &d (job y))
!(once (transform &s (take (item $x))
  (let $_ (once (transform &d (take (job $j)) (done $j))) (empty))))
!(source-left (collapse (match &s $x $x)))
!(nested-left (collapse (match &d $x $x)))
""",
        "later_insert": """!(bind! &s (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
!(once (transform &s (take (item $x))
  (let $_ (add-atom &s (item c)) (empty))))
!(remaining (collapse (match &s $x $x)))
""",
        "later_delete": """!(bind! &s (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
!(once (transform &s (take (item $x))
  (let $_ (remove-atom &s (item b)) (empty))))
!(remaining (collapse (match &s $x $x)))
""",
        "later_reinsert": """!(bind! &s (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
!(once (transform &s (take (item $x))
  (let $_ (remove-atom &s (item b))
    (let $_ (add-atom &s (item b)) (empty)))))
!(remaining (collapse (match &s $x $x)))
""",
        "irrelevant_write": """!(bind! &s (new-space))
!(bind! &d (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
!(once (transform &s (take (item $x))
  (let $_ (add-atom &d (unrelated $x)) (empty))))
!(source-left (collapse (match &s $x $x)))
!(other (collapse (match &d $x $x)))
""",
        "function_destination": """!(bind! &s (new-space))
!(add-atom &s (item a))
(= (sink $x) (done $x))
!(answer (collapse (once (transform &s (take (item $x)) (routed $x) sink))))
!(remaining (collapse (match &s $x $x)))
""",
        "invalid_destination_after_take": """!(bind! &s (new-space))
!(add-atom &s (item a))
!(answer (collapse (once (transform &s (take (item $x)) (done $x) 42))))
!(remaining (collapse (match &s $x $x)))
""",
        "dynamic_source_barrier": """!(bind! &s (new-space))
!(add-atom &s (item a))
!(once (transform &s (, (let $space &s) (take $space (item $x))) (got $x)))
!(remaining (collapse (match &s $x $x)))
""",
        "source_once_barrier": """!(bind! &s (new-space))
!(add-atom &s (item a))
!(add-atom &s (item b))
!(once (transform &s (once (take (item $x))) (got $x)))
!(remaining (collapse (match &s $x $x)))
""",
    }
    legal = {
        "rejected_prefix": [["(got a)", "(remaining ((item a)))"]],
        "empty_producer": [[]],
        "empty_first_public_proposal": [["()"]],
        "duplicates": [["(got a)", "(remaining 1)"]],
        "captured_binding": [["(got a)", "(remaining ((item b)))"]],
        "destination": [["1", "(source-left ((item b)))", "(destination ((done a)))"]],
        "read_join": [["(pair a 1)", "(remaining 4)"], ["(pair a 2)", "(remaining 4)"]],
        "full_drain": [["(all ((pair a 1) (pair b 2)))", "(remaining 0)"]],
        "open_atoms": [["(got $stored)", "(remaining ((item a)))"],
                       ["(got a)", "(remaining ((item $stored)))"]],
        "generation_let_barrier": [["(got a)", "(remaining ())"]],
        "answerless_nested_firings": [["(source-left ((item b)))", "(nested-left ((job x)))"],
                                      ["(source-left ((item b)))", "(nested-left ((job y)))"]],
        "later_insert": [["(remaining ((item b) (item c)))"]],
        "later_delete": [["(remaining ())"], ["(remaining ((item a)))"]],
        "later_reinsert": [["(remaining ((item b)))"], ["(remaining ((item a) (item b)))"]],
        "irrelevant_write": [["(source-left ((item b)))", "(other ((unrelated a)))"]],
        "function_destination": [["(answer ((done (routed a))))", "(remaining ())"]],
        "invalid_destination_after_take": [["(answer ((42 (done a))))", "(remaining ())"]],
        "dynamic_source_barrier": [["(got a)", "(remaining ())"]],
        "source_once_barrier": [["(got a)", "(remaining ((item b)))"]],
    }
    for name, text in fixtures.items():
        for reference in (False, True):
            require(run(binary, text, name, reference=reference), text, legal[name],
                    f"{name}, reference cursor={reference}")
    print(f"PASS: {len(fixtures)} named first-answer/effect/barrier fixtures have a legal "
          "outcome on both cursor modes")


def legal_outcomes(stored, legs, template, routed):
    """(ANSWER, LEFT, WRITTEN) of a once over the transform, for each way to
    give every leg (MODE, PREDICATE, VARIABLE) a stored (PREDICATE, VALUE), a
    stored variable having a name of its own."""
    written, answer = {"wrapped-effect": ("wrapped", None),
                       "wrapped-value": ("seen", "wrapped-result")}.get(template, (None, template))
    if routed:
        written, answer = template, None
    firings = []
    for picks in itertools.product(*([atom for atom in stored if atom[0] == predicate]
                                     for _, predicate, _ in legs)):
        keys = {value for (_, _, variable), (_, value) in zip(legs, picks)
                if variable == "$x" and not value.startswith("$")}
        if len(keys) < 2:
            x, left = "".join(keys) or f"$x{len(firings)}", list(stored)
            for (mode, _, _), atom in zip(legs, picks):
                if mode == "take":
                    left.remove(atom)
            firings.append((f"({answer} {x})" if answer else "1" if routed else "", left,
                            [f"({written} {x})"] if written else []))
    if firings and not routed and not answer and all(mode == "read" for mode, _, _ in legs):
        # Plain reads have no firing to limit: every match is tried for an answer.
        return [("", stored, [atom for _, _, made in firings for atom in made])]
    return firings or [("", stored, [])]


def generated_corpus(binary, count):
    rng = random.Random(20261110)
    values = ["a", "b", "0", "1"]
    for case in range(count):
        lines = ["!(bind! &s (new-space))", "!(bind! &d (new-space))",
                 "(= (wrapped-effect $v) (let $_ (add-atom &d (wrapped $v)) (empty)))",
                 "(= (wrapped-value $v) (let $_ (add-atom &d (seen $v)) (wrapped-result $v)))"]
        stored, picked, predicates = [], [], ["p", "q", "r"]
        for predicate in predicates:
            for _ in range(rng.randrange(0, 5)):
                value = rng.choice(values + ["$stored"])
                for _ in range(2 if rng.randrange(5) == 0 else 1):
                    own = len(stored) if value == "$stored" else ""
                    stored.append((predicate, f"{value}{own}"))
        lines += [f"!(add-atom &s ({predicate} {value}))" for predicate, value in stored]
        conjuncts = []
        legs = rng.randrange(1, 4)
        for leg in range(legs):
            predicate = predicates[leg]
            mode = rng.choice(["read", "take"])
            variable = ["$x", "$y", "$z"][leg]
            if leg and rng.randrange(4) == 0:
                variable = "$x"
            picked.append((mode, predicate, variable))
            conjuncts.append(f"({mode} ({predicate} {variable}))")
        query = conjuncts[0] if len(conjuncts) == 1 else "(, " + " ".join(conjuncts) + ")"
        template = rng.choice(["got", "pair", "unknown-result",
                               "wrapped-effect", "wrapped-value"])
        destination = " &d" if rng.randrange(4) == 0 else ""
        consumer = rng.choice(["once", "once", "once", "collapse-once"])
        expression = f"(once (transform &s {query} ({template} $x){destination}))"
        if consumer == "collapse-once":
            expression = f"(answer (collapse {expression}))"
        lines.append(f"!{expression}")
        lines.append("!(remaining (collapse (match &s $x $x)))")
        lines.append("!(written (collapse (match &d $x $x)))")
        legal = [[*([f"(answer ({answer}))"] if consumer == "collapse-once" else [answer] * bool(answer)),
                  f"(remaining ({' '.join(f'({predicate} {value})' for predicate, value in left)}))",
                  f"(written ({' '.join(made)}))"]
                 for answer, left, made in legal_outcomes(stored, picked, template, destination)]
        for reference in (False, True):
            require(run(binary, source(lines), "generated", reference=reference), source(lines),
                    legal, f"program {case}, reference cursor={reference}\n{source(lines)}")
    print(f"PASS: {count} seeded programs have a legal outcome on both cursor modes")


def early_stops(binary):
    """A first answer from a product costs its store and not its pairs, and
    searches closed after one answer leave nothing behind."""
    def product(n):
        return join_program(n).replace("!(once ", "!(size-atom (collapse (once ")[:-2] + ")))\n"

    few, many = (cost(binary, product(n), "1")[1] for n in (100, 400))
    if many > few + 8 * 1024:
        raise AssertionError(f"a first answer from 160000 pairs held {many - few} KiB more "
                             "than one from 10000")
    grows_linearly(binary, product, 400, lambda n: "1")

    def closes(n):
        return join_program(200, mode="read").rsplit("!(once ", 1)[0] + source([
            "(= (again $n $sum) (if (== $n 0) $sum (again (- $n 1) (+ $sum "
            "(once (transform &join (, (read (left $x)) (read (right $y))) 1))))))",
            f"!(again {n} 0)"])

    for machine in ("0", "1"):
        few, many = (cost(binary, closes(n), str(n), machine)[1] for n in (8000, 32000))
        if many > few + 4 * 1024:
            raise AssertionError(f"PeTTa machine={machine}: 24000 more closed searches "
                                 f"kept {many - few} KiB")
    print("PASS: a first answer costs its store and not its pairs, and closed searches "
          "keep nothing")


def refused_scan(binary):
    """The fault executable refuses the K-th scan of a space the run opens or
    resumes, for K = 1, 2, ... until a run needs fewer and completes.  Two
    answerless firings each print the atom they met.  A refused run meets
    both atoms all the same, or says that it is incomplete: it gives no answer
    and exits 1.  Neither meets an atom twice.  With clutter the space is past
    the size it reads without an index."""
    for clutter, consumer in itertools.product((0, 40), ("(once {})", "{}")):
        call = consumer.format("(transform &self (, (read (p $x $k)) (read (q $k))) "
                               "(let $_ (println! (seen $x)) (empty)))")
        text = source(["(p a 1)", "(p b 1)", "(q 1)"] + [f"(q far{i})" for i in range(clutter)] +
                      [f"!(catch (collapse {call}))"])
        between = 0
        for refused in itertools.count(1):
            proc = run(binary, text, "refused_scan", extra_env={
                "CETTA_TEST_SPACE_SCAN_REFUSE_AT": str(refused)})
            was_refused = f"space-scan-test-refusal {refused}" in proc.stderr
            lines = proc.stdout.splitlines()
            complete = proc.returncode == 0 and lines[2:] == ["()"] and \
                sorted(lines[:2]) == ["(seen a)", "(seen b)"]
            incomplete = proc.returncode == 1 and len(set(lines)) == len(lines) and \
                set(lines) <= {"(seen a)", "(seen b)"}
            if not complete and not (was_refused and incomplete):
                raise AssertionError(f"scan {refused}, refused {was_refused}: exit "
                                     f"{proc.returncode}, {lines}; {proc.stderr!r}; {text}")
            if not was_refused:
                break
            between += len(lines) == 1
        print(f"{'PASS' if between else 'SKIP'}: {refused - 1} scans refused in turn, {between} "
              f"of them between two firings, each done another way or reported: {clutter} atoms "
              f"of clutter, {call}")


def main():
    answers_only = "--answers-only" in sys.argv
    if answers_only:
        sys.argv.remove("--answers-only")
    if len(sys.argv) not in (2, 3, 4):
        sys.exit("usage: check_transform_stream_control.py CETTA_BINARY [PROGRAMS] "
                 "[FAULT_BINARY] [--answers-only]")
    binary = os.path.abspath(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) >= 3 else 24
    acceptance(binary)
    first_firing_demand(binary)
    first_firing_reference(binary)
    compiled_once_demand(binary)
    named_fixtures(binary)
    generated_corpus(binary, count)
    if not answers_only:
        once_in_loops(binary)
        early_stops(binary)
    if len(sys.argv) == 4:
        refused_scan(os.path.abspath(sys.argv[3]))


if __name__ == "__main__":
    main()
