#!/usr/bin/env python3
"""PeTTa's shortcuts against its plain evaluation.

Usage: check_petta_evaluation_routes.py CETTA_BINARY

The machine for open equations, prepared programs, native code, counted
bindings and the other shortcuts are ways to the same answers, and each of
them can be switched off.  A route is a set of switches: the program as it is
shipped, with everything off, with one of the two compiled machines off, and
with what otherwise waits for large programs switched on at once.

Each fixture gives its expected answers, line by line, on every route.
"""
import os
import subprocess
import sys

LIMIT = 120

# Every switch with the value that turns its shortcut off.
PLAIN = dict(word.split("=") for word in """
CETTA_OPEN_EQUATIONS_REFERENCE=1
CETTA_PREPARED_PURE_REFERENCE=1
CETTA_OPEN_QUERY_BODIES=0
CETTA_PETTA_LET_COUNT_FUSION=0
CETTA_PETTA_MATCH_EXISTENCE_FUSION=0
CETTA_PETTA_VERSIONS_REFERENCE=1
CETTA_PETTA_EQUATION_BODY_ACTIVATION_REFERENCE=1
CETTA_PETTA_EQUATION_SLOT_FRAME_REFERENCE=1
CETTA_PETTA_EQUATION_TEMPLATE_C0_REFERENCE=1
CETTA_PETTA_OPEN_PATTERN_PLAN_REFERENCE=1
CETTA_PETTA_MATCH_CHECKPOINT_REGION_REFERENCE=1
CETTA_PETTA_EQUATION_GUARD_REFERENCE=1
CETTA_PETTA_SPACE_QUERY_EXECUTABLE_REFERENCE=1
CETTA_PETTA_CASE_RIGID_VIEWS_REFERENCE=1
CETTA_PETTA_READY_ARGUMENT_VIEWS=0
CETTA_PETTA_RELATIONAL_EQUATION_VIEW_REFERENCE=1
CETTA_PETTA_ACTIVATION_SCALAR_IF_REFERENCE=1
CETTA_PETTA_MATCH_REGION_HOLE_REFERENCE=1
CETTA_PETTA_BINDING_REGION_HOLE_REFERENCE=1
CETTA_PETTA_ACTIVATION_ANONYMOUS_HOLE_REFERENCE=1
CETTA_PETTA_ACTIVATION_TAIL_SEGMENT_REFERENCE=1
CETTA_PETTA_IF_RESUME_SEGMENT_REFERENCE=1
CETTA_PETTA_BODY_RESUME_SEGMENT_REFERENCE=1
CETTA_PETTA_ACTIVATION_SCALAR_ARGUMENT_SEGMENT_REFERENCE=1
CETTA_PETTA_DETERMINISTIC_REGION_PROGRAM_REFERENCE=1
CETTA_PETTA_ACTIVATION_PURE_DATA_SEGMENT_REFERENCE=1
CETTA_PETTA_ACTIVATION_ADMISSION_CACHE_REFERENCE=1
CETTA_PETTA_NAMED_ARITY_SOURCE_CACHE_REFERENCE=1
CETTA_PETTA_ACTIVATION_STRUCTURAL_READER_REFERENCE=1
CETTA_PETTA_MATCH_DECISION=0
CETTA_PETTA_MATCH_DECISION_TREE_REPOSITORY_REFERENCE=1
CETTA_PETTA_MATCH_DECISION_SHAPE_RECEIPT_REFERENCE=1
CETTA_PETTA_MATCH_RETIRE_REFERENCE=1
CETTA_PETTA_RESULT_TEMPLATE_REFERENCE=1
CETTA_PETTA_ROOT_EQUALITY_REFERENCE=1
CETTA_PETTA_SPECIALIZER_FINGERPRINT_REFERENCE=1
CETTA_PETTA_SPECIALIZER_ROUTE_CACHE=0
CETTA_PETTA_SPECIALIZER_RELEVANCE_FILTER=0
CETTA_PETTA_SPECIALIZER_RELATION_PREFILTER_REFERENCE=1
CETTA_PETTA_SPECIALIZER_SEMANTIC_CACHE_LEGACY_INDEX=1
CETTA_PETTA_STORED_SHAPE=0
CETTA_PETTA_TYPE_FACTS_REFERENCE=1
CETTA_PETTA_DISPATCH_MEMO=off
CETTA_COLLECTION_INGRESS_REFERENCE=1
CETTA_CONJUNCTION_COUNT_REFERENCE=1
CETTA_DENSE_RELATION_REFERENCE=1
CETTA_SPACE_DENSE=off
CETTA_EQUATION_PREPARATION_REFERENCE=1
CETTA_EXEC_SATURATION_REFERENCE=1
CETTA_FLATTEN_FOLD_REFERENCE=1
CETTA_FOLD_ARITH_REFERENCE=1
CETTA_GROUP_SUM_REFERENCE=1
CETTA_KEY_ENCODING_REFERENCE=1
CETTA_MATCH_COUNT_REFERENCE=1
CETTA_RELATIONAL_COUNT_REFERENCE=1
CETTA_NATIVE_QUERY_REFERENCE=1
CETTA_NESTED_LEAD_REFERENCE=1
CETTA_OEM_STORED_REFERENCE=1
CETTA_OPEN_QUERY_KEYS_REFERENCE=1
CETTA_RIGID_PATH_REFERENCE=1
CETTA_SPACE_CONTAINMENT_REFERENCE=1
CETTA_SPACE_READERS_REFERENCE=1
CETTA_SUPPORT_REFERENCE=1
CETTA_MATCH_CLOSED_EXPRESSION_DECISION_REFERENCE=1
CETTA_MATCH_SHARED_GROUND_REFLEXIVITY_REFERENCE=1
CETTA_MATCH_DECISION_PREFIX_OBSERVATION_REFERENCE=1
CETTA_MATCH_DECISION_EQUALITY_OBSERVATION_REFERENCE=1
CETTA_PREPARED_PURE_NATIVE=0
CETTA_PREPARED_PURE_CODE_REFERENCE=1
CETTA_PREPARED_PURE_SCALAR_GUARD_REFERENCE=1
CETTA_PREPARED_PURE_SCALAR_TREE_REFERENCE=1
CETTA_TRANSFORM_NATIVE=0
""".split())

ROUTES = {
    "as shipped": {},
    "everything off": PLAIN,
    "open equation machine off": {"CETTA_OPEN_EQUATIONS_REFERENCE": "1"},
    "prepared programs off": {"CETTA_PREPARED_PURE_REFERENCE": "1"},
    "everything at once": {
        "CETTA_PREPARED_PURE_NATIVE": "eager",
        "CETTA_SPACE_DENSE": "eager",
        "CETTA_OEM_COLLECT_STRESS": "1",
        "CETTA_PETTA_COLLECT_STRESS": "1",
        "CETTA_PETTA_WHOLE_CONSTANTS": "eager",
    },
}

FIXTURES = [
    "function_arguments", "function_answers", "partial_values",
    "partial_argument_values", "specialized_partial_values",
    "dispatch_error_scope", "pattern_functions", "operation_truth_values",
    "cons_lists_compared", "callable_value_observers",
    "collection_cardinality_observers", "removed_equations",
    "observed_equality", "open_lists", "unfinished_lists", "related_lists",
    "values_spell_calls", "live_reading", "hyperpose_answers",
    "search_machine_filter_atom", "collected_match_reads",
    "binder_patterns", "values_counted", "directive_roots", "given_values",
    "import_inside_call", "equations_for_switch",
    "equations_beside_an_operation", "expressions_run_as_bodies",
    "values_stay_in_operations", "import_error_value", "branch_variables",
    "held_bodies", "operand_counts", "operand_counts_defined",
    "bindings_meet_first", "live_reading_patterns",
    "errors_of_called_functions", "returned_values",
    "shared_values_in_equations",
    "changed_during_a_call", "first_defined_in_a_transaction",
]

HERE = os.path.dirname(os.path.abspath(__file__))
TREE = os.path.dirname(os.path.dirname(HERE))
CLEAN = {name: value for name, value in os.environ.items()
         if name not in PLAIN and name not in ROUTES["everything at once"]}


def run(cetta, path, switches):
    """The exit code and the lines of output, or None after the time limit."""
    try:
        done = subprocess.run(
            [cetta, "--lang", "petta", path], cwd=TREE,
            env={**CLEAN, **switches}, capture_output=True, text=True,
            errors="replace", timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return None
    return done.returncode, (done.stdout + done.stderr).splitlines()


def switches_are_known(cetta):
    """A switch that the binary does not read would leave its shortcut on."""
    with open(cetta, "rb") as binary:
        image = binary.read()
    unknown = [name for route in ROUTES.values() for name in route
               if name.encode() not in image]
    if unknown:
        print("FAIL: the binary reads no switch of this name: "
              + ", ".join(unknown))
    return not unknown


def fixtures_hold(cetta):
    wrong = 0
    for fixture in FIXTURES:
        path = os.path.join("tests", "petta", fixture)
        with open(os.path.join(TREE, path + ".expected")) as expected:
            right = expected.read().splitlines()
        for route, switches in ROUTES.items():
            done = run(cetta, path + ".metta", switches)
            if done == (0, right):
                continue
            wrong += 1
            print(f"FAIL: {fixture}, {route}: "
                  + ("no end" if done is None else f"exit {done[0]}"))
            lines = done[1] if done else []
            for number, line in enumerate(right):
                given = lines[number] if number < len(lines) else "nothing"
                if given != line:
                    print(f"  answer {number + 1}: {given}, right {line}")
                    break
    return wrong == 0


def main():
    cetta = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "./cetta")
    if not switches_are_known(cetta) or not fixtures_hold(cetta):
        return 1
    print(f"PASS: {len(FIXTURES)} fixtures give the same right answers as "
          f"shipped and with PeTTa's shortcuts off, {len(ROUTES)} routes")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
