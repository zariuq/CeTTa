#!/usr/bin/env python3
"""Direct source-judgment tests for public `closed` and `faulty` judgments in HE.module.

    check_he_judgments.py CETTA [WORK]

Compiles langdef/definitions/ho/HE.module and queries its public `faulty(Entries)` and
`closed(World, Atom)` judgments directly through `cetta --lang tcalc`, including mixed
answer lists, negative cases, derivation replay, and clause-deletion sensitivity for
`FaultyLater` and `ClosedOperation`.  These are source-judgment checks of HE.module
itself, distinct from end-to-end comparisons with an HE reference executable.
"""

import argparse
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/tcalc"))
import check_petta_definition as check

PAGE = ROOT / "langdef/definitions/ho/HE.module"
PRELUDE = PAGE.with_name("HE.prelude.metta")


def require(cond, detail):
    if not cond:
        raise AssertionError(detail)


def compile_he(cetta, work):
    saved_page, saved_lang = check.PAGE, check.LANG
    try:
        check.PAGE, check.LANG = PAGE, "he"
        return check.compiled(cetta, work)
    finally:
        check.PAGE, check.LANG = saved_page, saved_lang


def parse_he_atoms(cetta, path):
    saved_lang = check.LANG
    try:
        check.LANG = "he"
        return check.atoms_of(cetta, path)
    finally:
        check.LANG = saved_lang


def build_world(writer, trees):
    world = '("Void")'
    for tree in trees:
        world = f'("Holds" {world} ("Word" ("&prelude")) {writer.entry(tree)})'
    return world


def entries_term(items):
    term = '("None")'
    for item in reversed(items):
        term = f'("Then" {item} {term})'
    return term


def atom_from_sexp(writer, sexp, names):
    """Build an HE Atom term from a parsed s-expression (without invoking cetta --print-syntax)."""
    if isinstance(sexp, list):
        term = '("Basic" ("Nil"))'
        for part in reversed(sexp):
            term = f'("Cons" {atom_from_sexp(writer, part, names)} {term})'
        return term
    if sexp.startswith('"') and sexp.endswith('"'):
        return f'("Basic" ("Text" {writer.name("text " + sexp[1:-1])}))'
    if sexp.startswith("$"):
        return names.setdefault(sexp, f"v{len(names)}")
    if re.fullmatch(r"-?[0-9]+", sexp):
        return f'("Basic" ("Numeral" {writer.number(int(sexp))}))'
    return f'("Basic" ("Place" ("Word" {writer.name(sexp)})))'


def entry_from_sexp(writer, text):
    parsed = check.trees(text)
    require(len(parsed) == 1, f"expected 1 atom in {text!r}")
    names = {}
    term = f'("One" {atom_from_sexp(writer, parsed[0], names)})'
    for name in reversed(list(names.values())):
        term = f'("Any" ({name}. {term}))'
    return term


def ground_atom(writer, text):
    parsed = check.trees(text)
    require(len(parsed) == 1, f"expected 1 atom in {text!r}")
    names = {}
    term = atom_from_sexp(writer, parsed[0], names)
    require(not names, f"expected ground atom in {text!r}")
    return term


def drop_clause(program, clause):
    lines = program.splitlines()
    kept = [line for line in lines if not (line.startswith("(infer ") and line.split()[1] == clause)]
    require(len(kept) == len(lines) - 1, f"expected exactly 1 clause named {clause}")
    return "\n".join(kept) + "\n"


def replay_judgment(cetta, text, asked, expected_kind, budget, replay_budget):
    """Derive a direct judgment query and replay its proof via read-judgment."""
    ran = check.call(
        [cetta, "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"],
        120,
        input=f"{text}(derive {asked} (shared))\n",
    )
    require(ran.returncode == 0, f"derive failed for {asked}: {ran.stderr[-200:]}")
    out = ran.stdout
    require(f"(queried {expected_kind} answered)" in out, f"expected answered for {asked}, got {out[-200:]}")
    start = out.find("(derivation ")
    end = out.find("\n", start)
    require(start >= 0 and end > start, f"no derivation in output for {asked}")
    derivation = out[start:end]
    checked = check.call(
        [cetta, "--lang", "tcalc", "--profile", f"budget={replay_budget}", "/dev/stdin"],
        120,
        input=f"{text}(read-judgment {derivation})\n",
    )
    require(
        checked.returncode == 0 and checked.stdout.count("(judgment-proof checked ") == 1,
        f"read-judgment rejected {asked}: {checked.stdout[-200:]} {checked.stderr[-200:]}",
    )


def run_case(cetta, program, asked, kind, expected_answered, budget, replay_budget, label,
             expect_clause=None, do_replay=True):
    found, used, last = check.answered(cetta, program, asked, budget, limit=120)
    if expected_answered:
        require(found and last == f"(queried {kind} answered)", (label, found, last))
        if expect_clause is not None:
            require(expect_clause in used, (label, expect_clause, dict(used)))
        if do_replay:
            replay_judgment(cetta, program, asked, kind, budget, replay_budget)
    else:
        require(not found and last == f"(queried {kind} refused)", (label, found, last))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", nargs="?", type=Path)
    parser.add_argument("--budget", type=int, default=2_000_000)
    parser.add_argument("--replay-budget", type=int, default=20_000_000)
    args = parser.parse_args()

    cetta = str(args.cetta.resolve())
    temp = None
    if args.work is None:
        temp = tempfile.TemporaryDirectory()
        work = Path(temp.name)
    else:
        work = args.work.resolve()
        work.mkdir(parents=True, exist_ok=True)

    try:
        base_program = compile_he(cetta, work)
        prelude_trees = parse_he_atoms(cetta, PRELUDE)

        known = set(re.findall(r'\(result-sort "([^"]+)" "Name"\)', base_program))
        writer = check.Writer(known)
        prelude_world = build_world(writer, prelude_trees)

        # Build faulty(Entries) query terms.
        e_one = entry_from_sexp(writer, "1")
        e_two = entry_from_sexp(writer, "2")
        e_ok_str = entry_from_sexp(writer, '"ok"')
        e_err = entry_from_sexp(writer, "(Error a b)")
        e_err_var = entry_from_sexp(writer, "(Error $x bad)")
        e_nested_err = entry_from_sexp(writer, "(ok (Error a b))")
        e_ok_var = entry_from_sexp(writer, "(ok $x)")

        q_mixed_later = f"faulty {entries_term([e_one, e_err])}"
        q_mixed_var_later = f"faulty {entries_term([e_one, e_err_var])}"
        q_err_first = f"faulty {entries_term([e_err, e_one])}"
        q_empty = f"faulty {entries_term([])}"
        q_all_ok = f"faulty {entries_term([e_one, e_ok_str, e_two])}"
        q_nested_err = f"faulty {entries_term([e_nested_err])}"
        q_ok_var = f"faulty {entries_term([e_one, e_ok_var])}"

        # Build closed(World, Atom) query terms.
        a_eval_call = ground_atom(writer, "(eval (g 1))")
        a_fn_call = ground_atom(writer, "(function (return 42))")
        a_unstated_call = ground_atom(writer, "(remove-atom &self (a 1))")
        a_user_call = ground_atom(writer, "(foo 1)")
        a_bare_eval = ground_atom(writer, "eval")

        q_closed_eval = f"closed {prelude_world} {a_eval_call}"
        q_closed_fn = f"closed {prelude_world} {a_fn_call}"
        q_closed_unstated = f"closed {prelude_world} {a_unstated_call}"
        q_closed_user = f"closed {prelude_world} {a_user_call}"
        q_closed_bare = f"closed {prelude_world} {a_bare_eval}"
        q_closed_void = f'closed ("Void") {a_eval_call}'

        extra_names = "".join(f'(result-sort "{name}" "Name")\n' for name in sorted(writer.new))
        full_prog = extra_names + base_program + "\n"
        no_faulty_later = extra_names + drop_clause(base_program, "FaultyLater")
        no_closed_op = extra_names + drop_clause(base_program, "ClosedOperation")

        # 1. Direct faulty(Entries) positive + negative checks (with replay on positives).
        faulty_cases = [
            ("faulty-mixed-later", q_mixed_later, True, "FaultyLater"),
            ("faulty-mixed-var-later", q_mixed_var_later, True, "FaultyLater"),
            ("faulty-error-first", q_err_first, True, "FaultyFirst"),
            ("faulty-empty", q_empty, False, None),
            ("faulty-all-ok", q_all_ok, False, None),
            ("faulty-nested-error-data", q_nested_err, False, None),
            ("faulty-var-non-error", q_ok_var, False, None),
        ]
        for label, query, want, clause in faulty_cases:
            run_case(cetta, full_prog, query, "faulty", want, args.budget, args.replay_budget, label,
                     expect_clause=clause)

        # 2. Direct closed(World, Atom) positive + negative checks (with replay on positives).
        closed_cases = [
            ("closed-operation-eval", q_closed_eval, True, "ClosedOperation"),
            ("closed-operation-function", q_closed_fn, True, "ClosedOperation"),
            ("closed-unstated-remove-atom", q_closed_unstated, True, "ClosedUnstated"),
            ("closed-user-call", q_closed_user, False, None),
            ("closed-bare-operation-symbol", q_closed_bare, False, None),
            ("closed-empty-world", q_closed_void, False, None),
        ]
        for label, query, want, clause in closed_cases:
            run_case(cetta, full_prog, query, "closed", want, args.budget, args.replay_budget, label,
                     expect_clause=clause)

        # 3. Clause-deletion sensitivity for FaultyLater (plus FaultyFirst control).
        run_case(cetta, no_faulty_later, q_mixed_later, "faulty", False,
                 args.budget, args.replay_budget, "without-FaultyLater-mixed")
        run_case(cetta, no_faulty_later, q_mixed_var_later, "faulty", False,
                 args.budget, args.replay_budget, "without-FaultyLater-mixed-var")
        run_case(cetta, no_faulty_later, q_err_first, "faulty", True,
                 args.budget, args.replay_budget, "without-FaultyLater-first-control",
                 expect_clause="FaultyFirst", do_replay=False)

        # 4. Clause-deletion sensitivity for ClosedOperation (plus ClosedUnstated control).
        run_case(cetta, no_closed_op, q_closed_eval, "closed", False,
                 args.budget, args.replay_budget, "without-ClosedOperation-eval")
        run_case(cetta, no_closed_op, q_closed_fn, "closed", False,
                 args.budget, args.replay_budget, "without-ClosedOperation-function")
        run_case(cetta, no_closed_op, q_closed_unstated, "closed", True,
                 args.budget, args.replay_budget, "without-ClosedOperation-unstated-control",
                 expect_clause="ClosedUnstated", do_replay=False)

        print(
            "PASS: HE direct source judgments checked "
            f"({len(faulty_cases)} faulty, {len(closed_cases)} closed, "
            "6 replayed, 6 clause-deletion sensitivity/control checks for FaultyLater and ClosedOperation).",
            flush=True,
        )
    finally:
        if temp is not None:
            temp.cleanup()


if __name__ == "__main__":
    main()
