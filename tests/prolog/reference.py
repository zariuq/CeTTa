"""Run the shared LP fixtures and compare the ISO fragment of the SWI control oracle."""
from pathlib import Path
import argparse
import re
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("cetta", type=Path)
parser.add_argument("lean_package", type=Path)
parser.add_argument("--swipl", default="swipl")
args = parser.parse_args()
scripts = args.lean_package / "scripts" / "prolog"
exe = args.cetta.resolve()


def checked(cmd):
    run = subprocess.run(cmd, capture_output=True, timeout=30, text=True)
    if run.returncode:
        raise AssertionError((cmd, run.returncode, run.stdout[-200:], run.stderr[-300:]))
    return run.stdout


def native(file, goal, profile):
    return checked([exe, "--lang", "prolog", "--profile", profile,
                    "--fuel", "1000000", "--query", goal, file])


def fixtures(file):
    # The original module declaration selects a SWI name space. Keep the
    # actual fixture clauses, including templates and expected exceptions.
    src = (scripts / "swi_fixture_cases.pl").read_text()
    ids = re.findall(r"^fixture_case\(\w+,\s*(\w+),", src, re.M)
    file.write_text(re.sub(r"^:- module\(.*?\)\.", "", src, count=1) + r"""
check(Id) :-
    fixture_case(_,Id,T,G,Expected),
    catch((findall(T,G,L), Got=solutions(L)), E, Got=error(E)),
    ( Expected=error(Pattern) -> Got=error(Error), subsumes_term(Pattern,Error)
    ; Expected==Got ).
""")
    for profile in ("iso", "iso-strict"):
        text = native(file, "findall(I,(check(I),write(I),nl),_),halt.", profile)
        if not ids or text.splitlines() != ids:
            raise AssertionError((profile, "fixture disagreement", sorted(set(ids) ^ set(text.splitlines()))))
    print(f"PASS: {len(ids)} reference fixtures")


def controls(file):
    src = (scripts / "runtime_control_oracle.pl").read_text()
    common = src[src.index("choose(a)"):src.index("dcg_pair(X)")]
    file.write_text(common)
    # Use the same input clauses and goal terms in independent processes.
    # Skip SWI library calls, soft cuts, transaction control and clause/3.
    labels = set("""
        source_order restore_before_right cut_prunes_right callee_cut_retains_caller
        if_first_success if_then_failure if_false_else if_condition_cut_else
        if_then_cut_outer once_first once_failure once_cut_caller once_then_cut_outer
        once_restore_caller meta_dynamic_disj meta_cut_retains_caller call_three
        heap_built_callable neg_restores_trial_bindings neg_cut_retains_caller
        not_unify_restores_trial_bindings integer_addition integer_nested
        integer_subtraction integer_mod_negative_dividend integer_mod_negative_divisor
        integer_comparison_caller integer_meta_addition catch_ground catch_guard_cut_caller
        catch_recovery_cut_caller catch_guard_answers db_assertz_then_call
        db_failed_branch_persists db_asserta_assertz_order db_retract_source_order
        db_retract_cut_prunes_later db_retract_fact_skips_rule db_retract_failed_branch_persists
        db_retract_snapshot_retains_erased db_snapshot_later_call compare_atoms
        compare_equal_compounds compare_compound_arity
        atom_codes_reverse atom_codes_binds_element atom_chars_reverse atom_chars_binds_element
        number_codes_reverse_integer number_codes_reverse_negative number_codes_meta_reverse
        identity_failure_no_bind findall_order_multiplicity findall_binding_isolation
        findall_empty findall_cut_retains_caller findall_exception_discards_partial
        neg_rejects_success neg_accepts_failure not_unify_distinct_atoms not_unify_variable_atom
        meta_nonvar_bound meta_nonvar_variable term_atom_accepts_atom term_atom_rejects_integer
        term_atomic_rejects_compound term_compound_accepts_pair term_compound_rejects_atom
        term_number_accepts_integer term_number_accepts_float term_number_rejects_atom
        term_meta_atom_accepts_atom ground_nested_compound ground_unbound_variable
        ground_nested_free_leaf ground_rational_cycle ground_rational_free_leaf atom_codes_forward
        atom_codes_mismatch atom_chars_forward atom_chars_mismatch number_codes_forward_integer
        number_codes_reverse_float number_codes_reverse_negative_float number_codes_mismatch
        identity_same_variable identity_distinct_variables nonidentity_distinct_variables
        identity_separate_compounds identity_different_compounds identity_variable_sharing
        identity_equal_rational_cycles identity_different_rational_cycles identity_meta_same_variable
        identity_numeric_types nonidentity_different_compounds univ_decompose_compound
        univ_construct_compound univ_decompose_atom univ_construct_atom univ_decompose_integer
        univ_construct_sharing univ_decompose_sharing univ_meta_construct
        copy_term_preserves_sharing copy_term_separates_source copy_term_successive_separate
        copy_term_current_instantiation copy_term_meta term_variables_order_identity
        term_variables_deduplicates term_variables_ground_empty term_variables_rational_leaf
        term_variables_output_mismatch term_variables_meta functor_decompose_compound
        functor_decompose_atomic functor_construct_compound functor_construct_distinct
        functor_construct_atomic functor_rational_root functor_output_mismatch functor_meta
        integer_is_mismatch integer_comparisons current_predicate_known current_predicate_missing
        current_predicate_after_assert catch_copy_separates_caller catch_copy_preserves_sharing
        catch_copy_preserves_separation findall_copy_fresh_shared findall_copy_separation
        db_retract_snapshot_no_drift db_snapshot_no_drift compare_prebound_mismatch
        compare_invalid_order_atom compare_invalid_order_integer compare_invalid_order_compound
    """.split())
    # Continuation lines in the oracle are indented under their emitter.
    # A count trace compares a list of one marker per proof.
    cases = []
    for kind, label, args_text in re.findall(
            r"^    (emit|emit_bags|emit_count|emit_compare_error)\((\w+),([^\n]*(?:\n {8}[^\n]*)*)\),[ \t]*$", src, re.M):
        if label not in labels:
            continue
        if kind == "emit_count":
            goal, template = args_text, "ok"
        elif kind == "emit_compare_error":
            goal = f"catch((({args_text}),fail),error(Formal0,_),true)"
            template = "Formal0"
        else:
            goal, template = args_text.rsplit(",", 1)
        cases.append((label, goal.strip(), template.strip()))
    count = 0
    for label, goal, template in cases:
        query = f"findall({template},({goal}),Answers0),write(Answers0),nl,halt"
        expected = checked([args.swipl, "-q", "-f", "none", "-s", file, "-g", query, "-t", "halt"])
        for profile in ("iso", "iso-strict"):
            actual = native(file, query + ".", profile)
            if expected != actual:
                raise AssertionError((profile, label, expected, actual))
        labels.remove(label)
        count += 1
    if labels:
        raise AssertionError(("missing controls", sorted(labels)))
    print(f"PASS: {count} ordered SWI control traces in both profiles")

    # ISO 7.8.10.1 unwinds before matching a catcher. SWI can reject that
    # catcher while the protected goal's bindings are still visible.
    outcomes = {
        "catch_throw_time_reject": ("completed", "raised(ball)"),
        "catch_nested_throw_time_reject": ("completed", "raised(ball)"),
        "catch_recovery_rethrow": ("raised(b)", "raised(b)"),
    }
    for label, goal in re.findall(
            r"^    emit_raised\((\w+),\s*([^\n]+)\),[ \t]*$", src, re.M):
        if label not in outcomes:
            continue
        iso, swi = outcomes.pop(label)
        query = f"catch((({goal}),R=completed),E,R=raised(E)),write(R),nl,halt"
        oracle = checked([args.swipl, "-q", "-f", "none", "-s", file, "-g", query, "-t", "halt"])
        if oracle.strip() != swi:
            raise AssertionError(("SWI", label, swi, oracle))
        for profile in ("iso", "iso-strict"):
            actual = native(file, query + ".", profile)
            if actual.strip() != iso:
                raise AssertionError((profile, label, iso, actual))
    if outcomes:
        raise AssertionError(("missing exception controls", sorted(outcomes)))
    print("PASS: three exception traces with independent ISO and SWI expectations")


with tempfile.TemporaryDirectory() as work:
    fixtures(Path(work) / "fixtures.pl")
    controls(Path(work) / "control.pl")
