#!/usr/bin/env python3
"""Exercise the direct higher-order compiler on authored modules and CeTTa fixtures."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import csv
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from threading import Lock
import time

from direct_cases import CASES, GAPS, REFUSALS, TYPED_ENTRIES, Case, composed_numeral


FIXTURES = Path(__file__).resolve().parent
COMPILER = FIXTURES.parents[1] / "lib/tcalc_gslt_transform.metta"
APPLY = ('((definition "Apply" ("f" "x") "?f[x]") '
         '(definition "Apply3" ("f" "x" "y" "z") "?f[x,y,z]"))')


@dataclass
class Reading:
    source: str
    theory: str
    result: str
    rewrites: int = 0
    rules: int = 0
    frames: int = 0
    context_rules: int = 0
    mixed_rules: int = 0
    positions: int = 0
    equations: int = 0
    explicit_equations: int = 0
    inferences: int = 0
    emitted_rewrites: int = 0
    emitted_inferences: int = 0
    emitted_equations: int = 0
    observation: str = ""
    checked_cases: int = 0
    other_reading: str = ""
    detail: str = ""
    interpreted_in: str = ""


def directories(paths):
    result = "LNil"
    for path in reversed(paths):
        result = f"(LCons {json.dumps(str(path))} {result})"
    return result


def entry_point(root, name, source, theory):
    """Some source fragments take their signatures from a surrounding application."""
    if name == "module/MeTTaToMegalodon.module" and theory == "ComposeOver":
        return root / "examples/MeTTaMegalodonComposition.module", "Translation", "()"
    if name in ("module/IndexedNatVecAppend.module", "fixtures/modules/gslt/IndexedNatVecAppend.module"):
        return FIXTURES / "indexed_append.module", "Converted", "()"
    if name in ("module/IndexedSearchTreeFold.module", "fixtures/indexed_folds.module"):
        return FIXTURES / "indexed_folds.module", "Search", APPLY
    if name == "module/IndexedVectorTreeFold.module":
        return FIXTURES / "indexed_folds.module", "VectorTree", APPLY
    return source, theory, "()"


def compiler_input(source, theory, library, notation, inputs, destination):
    quoted = json.dumps
    return f'''!(import! &self {quoted(str(COMPILER))})
!(import! &self {quoted(str(FIXTURES / "direct_probes.metta"))})
!(corpus:compile {quoted(str(source))} {quoted(theory)} {library} {notation} {inputs} {quoted(str(destination))})
'''


def execute(binary, arguments, timeout):
    result = subprocess.run([binary, *arguments], capture_output=True, text=True, timeout=timeout)
    if result.returncode:
        raise ValueError(f"exit {result.returncode} " + (result.stderr or result.stdout)[-500:])
    return result.stdout.splitlines()


def selected_case(reading, probe):
    if reading.source == "module/MeTTaToMegalodon.module" and reading.theory == "ComposeOver":
        return composed_numeral()
    authored = CASES.get(reading.source.removesuffix(".module"))
    if authored or probe == "none":
        return authored
    # A built-in constructor such as Vec is a symbol, an authored name a string.
    name, goal = re.fullmatch(r'\(Probe ("(?:[^"\\]|\\.)*"|\S+) (".*")\)', probe).groups()
    return Case(json.loads(name) if name.startswith('"') else name, json.loads(goal))


def observe(options, program, reading, probe):
    declarations = program.read_text()
    reading.emitted_rewrites = len(re.findall(r"^\(rewrite ", declarations, re.M))
    reading.emitted_inferences = len(re.findall(r"^\(infer ", declarations, re.M))
    reading.emitted_equations = len(re.findall(r"^\(equation ", declarations, re.M))
    if reading.emitted_rewrites + reading.context_rules != reading.rewrites:
        raise ValueError("each rewrite must give one contraction or only context positions")
    if reading.mixed_rules > reading.emitted_rewrites or reading.context_rules + reading.mixed_rules > reading.frames:
        raise ValueError("a declaration was counted without an associated contraction or context")
    if reading.frames != reading.positions:
        raise ValueError("a context schema lost or duplicated a typed position")
    # The source reader discharges structural equations through collection
    # algebras. A formation judgment can turn a remaining equation into an inference.
    if reading.explicit_equations > reading.equations:
        raise ValueError("the reader added an equation")
    # Each source position has a qualified name. Its alternatives are
    # adjacent. A marked equation shares its name with the structural
    # reading of the same position, if one exists.
    clauses = re.findall(r"^\(infer (\S+) .*$", declarations, re.M)
    laws = re.findall(r"^\(equation (\S+) ", declarations, re.M)
    ordinary = [name for name in clauses if not name.startswith('"')]
    promoted = [name for name in clauses if name.startswith('"')]
    if len(set(ordinary)) != reading.inferences or len(set(laws + promoted)) != reading.explicit_equations:
        raise ValueError("an inference or equation has no corresponding source position")
    if len(set(laws)) != len(laws) or len(clauses) != reading.emitted_inferences:
        raise ValueError("malformed clause inventory")
    for labels in (ordinary, promoted):
        groups = [name for i, name in enumerate(labels) if not i or name != labels[i - 1]]
        if len(set(groups)) != len(groups):
            raise ValueError("split readings of an inference position")
    statements = re.findall(r"^\(infer .*$", declarations, re.M)
    if len(set(statements)) != len(statements):
        raise ValueError("duplicate reading of the same inference position")
    if reading.emitted_rewrites + reading.emitted_inferences != reading.rules:
        raise ValueError("the number of printed rules disagrees with compilation")
    if len(re.findall(r"^\(context ", declarations, re.M)) != reading.frames:
        raise ValueError("the number of printed frames disagrees with compilation")

    if reading.source in TYPED_ENTRIES and reading.theory:
        cases = TYPED_ENTRIES[reading.source].cases
    else:
        cases = selected_case(reading, probe)
        if not isinstance(cases, tuple):
            cases = (cases,)
    for index, selected in enumerate(cases):
        if selected is None:
            raise ValueError("missing observation for compiled theory")
        check_case(options, program, reading, declarations, index, selected)
        reading.checked_cases += 1


def check_case(options, program, reading, declarations, index, selected):
    prefix = "conditional-proof" if selected.premise else "proof"
    guarded = re.search(r'^\(equation .*\(when ', declarations, re.M) is not None

    def run(kind, question):
        if selected.premise and kind != "closed":
            question = f"(under (premises {selected.premise}) {question})"
        test = program.with_suffix(f".{index}.{kind}.tcalc")
        test.write_text(f"{declarations}\n{question}\n")
        def execute_at(internal):
            profile = f"budget={options.budget},internal={internal}"
            return execute(options.cetta, ["--lang", "tcalc", "--profile", profile, test], options.timeout)

        result = execute_at("presentation")
        if guarded and kind in ("replay", "negative", "wrong-citation"):
            # Keep the actual witness fixed. Only the enclosing rewrite
            # changes its reading. Conditions share one equality theory.
            alternate = execute_at("equational")
            def verdict(trace):
                return trace[-1].split(" (work ", 1)[0] if trace else "no verdict"
            if verdict(alternate) != verdict(result):
                difference = f"{selected.label} {kind} has {verdict(result)} literally and {verdict(alternate)} modulo conversion"
                if kind != "negative":
                    raise ValueError(difference)
                reading.other_reading = difference
        return result

    def refuse_changed(question, verdict):
        """The evidence for the question does not prove the changed statement."""
        if selected.changed:
            altered = run("changed", question)
            if not altered or not altered[-1].startswith(verdict):
                raise ValueError(f"{selected.label} changed statement {altered[-1:]}")

    label, goal = selected.label, selected.question
    reading.observation = f"{reading.observation},{label}" if index else label
    declarations += "\n" + selected.facts
    if goal.startswith("(read-sequent "):
        answer = run("sequent", goal)
        refused = run("missing-hypothesis", selected.refused)
        if not answer or not answer[0].startswith("(sequent-proof checked "):
            raise ValueError(f"{label} sequent {answer[:1]}")
        if not refused or not refused[0].startswith("(sequent-proof invalid"):
            raise ValueError(f"{label} absent hypothesis {refused[:1]}")
        reading.result = "sequent"
        return
    if selected.refused and not goal.startswith("(canonical "):
        rejected = run("negative", selected.refused)
        if not rejected or not rejected[-1].startswith(f"({prefix} refused "):
            raise ValueError(f"{label} negative {rejected[-1:]}")
    answer = run("question", goal)
    if selected.negative_only:
        if len(answer) != 1 or not answer[0].startswith("(proof refused "):
            raise ValueError(f"{label} unsupported conclusion {answer[-1:]}")
        reading.result = "negative"
        return
    if goal.startswith(("(derive ", "(derive-sequent ")):
        reader, verdict = "(read-judgment", "(judgment-proof"
        proofs = [item for item in answer if item.startswith("(derivation ")]
        if len(proofs) != 1:
            raise ValueError(f"{label} derivation {answer[-1:]}")
        proof = proofs[0]
        shared = proof.startswith("(derivation (terms ")
        expected = ""
        if shared:
            from guest_derivations import forms, display
            [(_, terms, *nodes)] = forms(proof)
            sites = re.findall(r'^\(infer (\S+)', declarations, re.M)
            used = [node[2] for node in nodes if node[0] == "inference"]
            names = [sites[int(site[1] if isinstance(site, tuple) else site)] for site in used]
            if not names or names[-1] != label or not set(selected.citations).issubset(names):
                raise ValueError(f"{label} missing a required inference in {names}")
            [(command, *parts)] = forms(goal)
            if command == "derive-sequent":
                # The receipt holds under the assumptions of its question.
                reader, verdict = f"(read-sequent {display(parts.pop(0))}", "(sequent-proof"
            claim, *observations = parts
            if selected.extent:
                [rank] = [option[1] for option in observations if option[0] == "proofs"]
                if f"(proofs {claim[0]} {selected.extent} (rank {rank}) (count 1))" not in answer:
                    raise ValueError(f"{label} expected {selected.extent} proof family {answer[-2:]}")
            expected = f" (conclusion {display(claim)})"
        elif goal.startswith("(derive (prove "):
            from guest_derivations import forms, display
            [(_, claim, *_)] = forms(goal)
            [(_, *nodes)] = forms(proof)
            root = nodes[-1]
            if root[0] != "computed" or root[3][0] != "prove" or root[3][:-1] != claim:
                raise ValueError(f"{label} missing exact computation")
            if not any(edge[:2] == ("rewrite", json.dumps(label)) for edge in root[3][-1][1:]):
                raise ValueError(f"{label} missing from the computed witness")
            expected = f" (conclusion {display(claim)})"
        elif not any(f" {label} (parents" in item for item in answer):
            raise ValueError(f"{label} missing from derivation")
        replay = run("replay", f"{reader} {proof}{expected})")
        if not replay or not replay[0].startswith(f"{verdict} checked "):
            raise ValueError(f"{label} replay {replay[:1]}")
        refuse_changed(f"{reader} {proof} (conclusion {selected.changed}))", f"{verdict} invalid")
        forged = re.sub(r"\) \d+ \(fresh ", ") 999999 (fresh ", proof, count=1)
        root = nodes[-1] if shared else ()
        later = [i for i, parent in enumerate(root[4]) if i and parent != "1"] if shared else []
        if later:
            # Keep the conclusion, rule and arity. Cite a different, earlier proof.
            parents = (*root[4][:later[0]], "1", *root[4][later[0] + 1:])
            wrong = (*root[:4], parents, *root[5:])
            forged = display(("derivation", terms, *nodes[:-1], wrong))
        if forged == proof:
            forged = re.sub(r"\(instance \d+ ", "(instance 999999 ", proof, count=1)
        if forged == proof:
            raise ValueError(f"{label} fixture did not alter a rule citation")
        refused = run("wrong-citation", f"{reader} {forged}{expected})")
        if not refused or not refused[0].startswith(f"{verdict} invalid"):
            raise ValueError(f"{label} wrong inference {refused[:1]}")
        reading.result = "derivation"
        return
    if goal.startswith("(canonical "):
        if not answer or not answer[-1].startswith("(canonical checked "):
            raise ValueError(f"{label} formation {answer[-1:]}")
        wrong = selected.refused or re.sub(r'^\(canonical "(?:\\.|[^"\\])*"', '(canonical "UnusedSort!"', goal)
        refused = run("wrong-sort", wrong)
        if not refused or not refused[-1].startswith("(canonical refused "):
            raise ValueError(f"{label} wrong sort {refused[-1:]}")
        reading.result = "formation"
        return
    if reading.rewrites == 0 and reading.equations:
        if len(answer) != 2 or not answer[-1].startswith(f"({prefix} proved "):
            raise ValueError(f"{label} equality {answer[-1:]}")
        witness = selected.witness or answer[0]
        citation = f'(forward {json.dumps(label)} (at'
        if citation not in witness:
            raise ValueError(f"{label} wrong law {witness[:180]}")
        replay = run("replay", f"{goal[:-1]} {witness})")
        if len(replay) != 1 or not replay[0].startswith(f"({prefix} checked "):
            raise ValueError(f"{label} replay {replay[:1]}")
        refuse_changed(f"{selected.changed[:-1]} {witness})", f"({prefix} invalid-witness ")
        forged = witness.replace(citation, '(forward "MissingLaw!" (at', 1)
        refused = run("wrong-citation", f"{goal[:-1]} {forged})")
        if len(refused) != 1 or not refused[0].startswith(f"({prefix} invalid-witness "):
            raise ValueError(f"{label} wrong law {refused[:1]}")
        reading.result = "conversion"
        return
    if len(answer) != 2 or not answer[-1].startswith(f"({prefix} proved "):
        raise ValueError(f"{label} proof {answer[-1:]}")
    witness = answer[0]
    if selected.witness:
        # A conversion can make two rules reach the same endpoint with
        # different premises. Replay both proofs with their own citations.
        original = run("discovered", f"{goal[:-1]} {witness})")
        if len(original) != 1 or not original[0].startswith(f"({prefix} checked "):
            raise ValueError(f"{label} discovered proof did not replay {original[-1:]}")
        witness = selected.witness
    if selected.premise:
        if "(hypothesis 1)" not in witness:
            raise ValueError(f"{label} missing local assumption")
        closed = run("closed", goal)
        if len(closed) != 1 or not closed[0].startswith("(proof refused "):
            raise ValueError(f"{label} assumption escaped its scope {closed[-1:]}")
        forged = witness.replace("(hypothesis 1)", "(hypothesis 2)", 1)
        altered = run("wrong-hypothesis", f"{goal[:-1]} {forged})")
        if len(altered) != 1 or not altered[0].startswith("(conditional-proof invalid-witness "):
            raise ValueError(f"{label} wrong local assumption {altered[-1:]}")
    actions = iter(re.findall(r'\(rewrite "([^"]+)"', witness))
    if not all(name in actions for name in selected.citations):
        raise ValueError(f"{label} missing required citations in {witness[:180]}")
    citation = "(rewrite " + json.dumps(label, ensure_ascii=False) + " (at"
    if citation not in witness:
        if selected.witness:
            raise ValueError(f"{label} supplied proof lacks the selected citation")
        # Two source rules can have the same endpoints. Require replay at
        # the selected occurrence even if search returned a different one.
        witness = re.sub(r'\(rewrite "(?:\\.|[^"\\])*" \(at', lambda _: citation, witness, count=1)
    replay = run("replay", f"{goal[:-1]} {witness})")
    if len(replay) != 1 or not replay[0].startswith(f"({prefix} checked "):
        raise ValueError(f"{label} replay {replay[-1:]}")
    refuse_changed(f"{selected.changed[:-1]} {witness})", f"({prefix} invalid-witness ")
    forged = witness.replace(citation, '(rewrite "MissingRule!" (at', 1)
    refused = run("wrong-citation", f"{goal[:-1]} {forged})")
    if len(refused) != 1 or not refused[0].startswith(f"({prefix} invalid-witness "):
        raise ValueError(f"{label} wrong citation {refused[-1:]}")
    reading.result = "replay"


# The clients that commit a choice import it.
CONTROL = "lib_tcalc_control, which only PeTTa has"


def compare_logic(options, source, work, reading):
    """Ask the separate logic client the same ground question as the step probe."""
    if options.language == "he":
        reading.detail = f"Not compared with the logic client, which imports {CONTROL}."
        return
    implementation = COMPILER.with_name("tcalc_gslt_logic.metta")
    declaration = '(logic (holds "Yes") (mode "Edge" (in out)) (mode "Path" (in out)) (universal "Forall") (fuel 200))'
    target = json.dumps('"Path"("A", "C")')
    check = work / "logic.metta"
    check.write_text(f'!(import! &self {json.dumps(str(implementation))})\n'
                     f'!(tcalc:logic-query {json.dumps(str(source))} "" LNil {declaration} ({target}))\n')
    trace = execute(options.cetta, [check], options.timeout)
    if trace != ["true", "(logic-proved ())"]:
        raise ValueError(f"logic observation changed {trace[:2]}")
    if reading.result != "replay" or "PathStep" not in reading.observation.split(","):
        raise ValueError("the direct probe must replay Path(A,C) before comparing the logic client")
    reading.detail = "Direct Transform and the logic client both derive Path(A,C)."


def classify(reading):
    source = reading.source.removesuffix(".module")
    expected = REFUSALS.get(source.removeprefix("fixtures/modules/")) if source.startswith("fixtures/modules/") else None
    if expected and not reading.theory:
        phase, reason, detail = expected
        if reading.result == phase and reading.detail == f'({phase} (gslt:refused "{reason}" {detail}))':
            reading.result = "refusal"
        else:
            reading.detail = f"expected {reason} at {detail}, got {reading.result} {reading.detail}"
            reading.result = "control-error"
    if source in GAPS:
        layer, reason, detail, explanation = GAPS[source]
        if reading.result == "lowering" and reading.detail == f'(lowering (gslt:refused "{reason}" {detail}))':
            reading.result = layer + "-gap"
            reading.detail = f"{explanation}. {reading.detail}"
    return reading


def check_module(options, entry):
    name, source = entry
    work = options.work / name
    work.mkdir(parents=True, exist_ok=True)
    results = []
    selectors = [""]
    if name in TYPED_ENTRIES:
        selectors.append(TYPED_ENTRIES[name].theory)
    for index, theory in enumerate(selectors):
        reading = Reading(name, theory, "loaded")
        driver = work / f"{index}.metta"
        program = work / f"{index}.tcalc"
        module, selected, notation = entry_point(options.gslt_source, name, source, theory)
        inputs = TYPED_ENTRIES[name].inputs if theory and name in TYPED_ENTRIES else "()"
        if module != source or selected != theory:
            reading.interpreted_in = f"{module.name} {selected}"
        library = f"(LCons {json.dumps(str(source.parent))} {options.library})"
        driver.write_text(compiler_input(module, selected, library, notation, inputs, program))
        phase = "compile"
        try:
            trace = execute(options.cetta, [driver], options.timeout)
            if len(trace) != 3 or trace[:2] != ["true", "true"]:
                raise ValueError("unexpected compiler output " + repr(trace)[:360])
            message = trace[2]
            if not theory and "a module with several theories and no entry" in message:
                names = re.findall(r'\(LCons "([^"]+)" ', message)
                if names:
                    if name == "fixtures/modules/gslt/refused_no_entry.module" and names != ["First", "Second"]:
                        raise ValueError(f"expected First and Second in the library, got {names}")
                    selectors.extend(names)
                    continue
            if name == "fixtures/modules/gslt/refused_no_entry.module" and not theory:
                raise ValueError("the library must decline an unnamed selection and offer both theories")
            if message.startswith(("(reader ", "(presentation ", "(lowering ")):
                reading.result = message.split()[0][1:]
                reading.detail = message[:480]
                results.append(reading)
                continue
            counts = re.fullmatch(r"\(compiled " + r"(\d+) " * 9 + r"(.+)\)", message)
            if not counts:
                raise ValueError("unexpected compilation result " + message[:360])
            (reading.rewrites, reading.rules, reading.frames, reading.context_rules, reading.mixed_rules,
             reading.positions, reading.equations, reading.explicit_equations, reading.inferences) = map(int, counts.groups()[:-1])
            phase = "load"
            trace = execute(options.cetta, ["--lang", "tcalc", program], options.timeout)
            if trace and not any("(finished true)" in line for line in trace):
                raise ValueError("unexpected load result " + repr(trace)[:360])
            phase = "probe"
            observe(options, program, reading, counts[10])
            if name == "fixtures/modules/logic/RelationalLogic.module":
                phase = "logic"
                compare_logic(options, source, work, reading)
        except subprocess.TimeoutExpired:
            reading.result = phase + "-timeout"
        except (ValueError, OSError) as exc:
            reading.result = phase + "-error"
            reading.detail = str(exc).replace("\n", " ")[:480]
        results.append(reading)
    return [classify(reading) for reading in results]


# Suites that HE cannot run, and why.
PETTA_ONLY = dict.fromkeys(
    ("modules_cek", "modules_choice_point", "modules_dispatch", "modules_logic", "modules_profile", "modules_resolve"),
    f"its programs import {CONTROL}")
# Suites that HE runs without some parts: the arguments that leave them out, and why.
IN_PART = {"outside_oracles": (["--only", "^(?!CallByValue$|ErlangMatch$)"],
                               f"without CallByValue and ErlangMatch, which import {CONTROL}")}

# Checks that another test or a build target runs.
ELSEWHERE = {
    "argument_partitions": "check_collection_replacement.py", "family_observers": "check_ind_maps.py",
    "family_rewriting": "../../Makefile",
    "formation_alternatives": "check_sort_parameters.py", "formation_profiles": "check_logical_framework.py",
    "judgment_collections": "check_computed_judgments.py",
    "judgments_with_proofs": "../../native/tcalc/build.mk", "lean_mmb": "../lean/check_authored.py",
    "micromath_history": "../../native/tcalc/build.mk", "module_inventory": "check_transform_corpus.py",
    "nested_observatory": "../../Makefile", "path_lifting": "check_guarded_images.py",
    "random_growth": "../../Makefile", "random_questions": "../../native/tcalc/build.mk",
    "reading_images": "check_guarded_images.py", "relation_scopes": "../../native/tcalc/build.mk",
    "schema_transport": "check_sort_parameters.py", "scope_replay": "higher_order/run.sh",
    "signature_transfers": "check_presented_diagrams.py", "sort_formers": "check_argument_maps.py",
    "transform_corpus": "../../native/tcalc/build.mk", "unknown_rests": "../../native/tcalc/build.mk",
}


def authored_commands(options, oslf):
    """Yield the exact invocation and whether it shares the Lean build directory."""
    source = options.gslt_source
    modules = source / "module"
    scripts = {
        "contextual_gslt": [oslf], "declared_equations": [oslf], "endpoint_sorts": [oslf], "behavior": [oslf],
        "modal": [oslf],
        "freshness_premises": [oslf], "local_premises": [oslf], "premise_contexts": [oslf],
        "premised_gslt": [oslf], "quantified_premises": [oslf], "relation_steps": [oslf],
        "indexed_folds": [source], "sort_parameters": [source], "imported_families": [source],
        "judgment_notation": [source], "dependent_collections": [source / "examples/DependentCollections.module"],
        "s7_stage_transport": [source / "examples/DependentCollections.module"],
        "collection_replacement": [modules / "CollectionIndependentMonoids.module"],
        "core_collections": [oslf],
        "micromath_gslt": [modules / "MicromathKernel.module"],
        "opentheory_gslt": [modules / "OpenTheory.module"],
        "opentheory_controls": [modules / "OpenTheory.module"],
        "lean_gslt": [modules / "LeanLogicFixtures.module"],
        "typed_calls": [modules.parent / "examples/CheckedCalls.module"],
        "micromath_stock": [modules / "MicromathKernel.module"],
        "profile_replies": [modules],
        "judgment_stages": [modules],
    }
    for name in ("compiler_layers", "application_scopes", "indexed_alternatives", "rule_origins", "reply_matching", "internal_conversion", "indexed_formation",
                 "authored_judgments", "computed_judgments", "judgment_instances", "literal_carriers",
                 "formation_equations", "guarded_equations", "hypothetical_conversion", "judgment_computation",
                 "judgment_replay", "judgment_telescopes", "stage_transport", "stage_search", "every_proof",
                 "growth_probes", "family_permissions", "two_visits", "family_modules", "family_extensions", "refusal_repairs",
                 "growth_behavior_boundary", "diagram_separation", "ind_maps", "presented_diagrams",
                 "parameter_transport",
                 "event_maps", "modal_maps", "modal_transport_differential", "argument_maps",
                 "shared_derivations", "apart_images", "theory_maps", "derivation_transport",
                 "computed_transport", "proof_graph", "equation_images", "directed_images",
                 "conditional_images", "guarded_images", "logical_framework",
                 "scoped_copies", "peer_review", "ordered_schedules", "scheduled_joins",
                 "firing_support", "query_routes", "provider_images", "indexed_providers",
                 "indexed_transitions", "routed_audit", "context_permissions",
                 "non_table_providers", "grouped_dispatch",
                 "proof_schedules", "placements", "silent_schedules",
                 "layer_laws", "family_laws", "outside_oracles", "rule_names", "name_readings"):
        scripts[name] = []
    extras = {name: ["--gslt-source", source]
              for name in ("indexed_formation", "judgment_computation", "freshness_premises", "theory_maps",
                           "declared_equations")}
    extras["modal_transport_differential"] = ["--gslt-source", source, "--jobs", str(options.jobs)]
    for name in ("layer_laws", "family_laws"):
        extras[name] = ["--jobs", str(options.jobs)]
    extras["outside_oracles"] = ["--artifacts-dir", oslf.parent, "--jobs", str(options.jobs)]
    if options.without_history:
        extras["two_visits"] = ["--without-history"]
    extras["logical_framework"] = ["--lean-root", oslf.parent.parent]
    for name in ("ordered_schedules", "scheduled_joins", "firing_support"):
        extras[name] = ["--lean-source", oslf.parent.parent / "Mettapedia/GSLT/Compilation/Correctness"]
    extras["premised_gslt"] = ["--metta-core", modules / "MeTTaCore.module"]
    if options.history_client is not None:
        extras["micromath_stock"] = ["--client", options.history_client.resolve(strict=True)]
    if options.require_complete:
        scripts["calculator"] = []
        extras["calculator"] = ["--jobs", str(options.jobs)]
        extras["modal_transport_differential"].append("--full")
        extras["layer_laws"].append("--strict-xfail")
        extras["family_laws"].append("--strict-xfail")
        extras["outside_oracles"] += ["--mutations", "--full"]
        extras["sort_parameters"] = ["--require-complete"]
        extras["s7_stage_transport"] = ["--lean-root", oslf.parent.parent]
        extras["collection_replacement"] = ["--full"]
        for name in ("opentheory_gslt", "opentheory_controls", "lean_gslt", "micromath_stock"):
            extras.setdefault(name, []).append("--require-complete")
    work = options.work / "authored"
    for name, inputs in scripts.items():
        extra = extras.get(name, [])
        cmd = [sys.executable, "-B", FIXTURES / f"check_{name}.py", options.cetta,
               *inputs, work / name, *extra]
        shared = "--lean-root" in extra or name == "sort_parameters"
        yield name, cmd, shared
    # The compile route by demand and the evaluation strategies have shell
    # suites, which start from the root of the checkout.
    for script in sorted(FIXTURES.glob("modules/**/run.sh")):
        name = "_".join(script.relative_to(FIXTURES).parts[:-1])
        yield name, ["env", "-C", FIXTURES.parents[1], "sh", script, options.cetta, work / name], False


def check_registered(names):
    """Every check in this directory has a caller. A new one fails here until it does."""
    present = {path.stem.removeprefix("check_") for path in FIXTURES.glob("check_*.py")}
    assert present == names | set(ELSEWHERE), sorted(present ^ (names | set(ELSEWHERE)))
    for name, caller in ELSEWHERE.items():
        assert f"check_{name}" in (FIXTURES / caller).read_text(), (name, caller)


def authored_checks(options, oslf):
    """Run the independent examples on their own declared inputs and observations."""
    work = options.work / "authored"
    work.mkdir(exist_ok=True)
    scripts = list(authored_commands(options, oslf))
    # The reference calculator runs only in the complete mode.
    check_registered({"calculator", *(name for name, cmd, _ in scripts if cmd[0] == sys.executable)})
    # Each suite owns its directory and log. Keep clients of the same
    # Lean build tree serial. The ledger names every suite from the start.
    lean, writing = Lock(), Lock()
    he = options.language == "he"
    rows = {name: [name, "", "", "", "not finished"] for name, _, _ in scripts}
    limit = [] if options.suite_timeout is None else ["timeout", "-k", "5", str(options.suite_timeout)]

    def write_ledger():
        with writing, (work / "verdicts.tsv").open("w", newline="") as ledger:
            record = csv.writer(ledger, delimiter="\t", lineterminator="\n")
            record.writerow(("suite", "exit_code", "seconds", "calls_in_he", "note"))
            record.writerows(rows.values())

    def run_suite(suite):
        name, cmd, shared = suite
        if he and name in PETTA_ONLY:
            rows[name][4] = "not run in HE: " + PETTA_ONLY[name]
            return write_ledger()
        extra, part = IN_PART.get(name, ([], "")) if he else ([], "")
        calls = work / f"{name}.calls"
        calls.write_text("")
        with lean if shared else nullcontext(), (work / f"{name}.log").open("w") as log:
            began = time.monotonic()
            code = subprocess.run([*limit, *cmd, *extra], stdout=log, stderr=subprocess.STDOUT,
                                  env={**os.environ, "HE_CALLS": str(calls)}).returncode
        asked = len(calls.read_text().splitlines()) if he else ""
        note = (f"stopped after {options.suite_timeout:g} s" if limit and code in (124, 137) else
                "failed" if code else "asks nothing in HE" if asked == 0 else part)
        rows[name][1:] = [code, round(time.monotonic() - began), asked, note]
        write_ledger()

    write_ledger()
    with ThreadPoolExecutor(options.suite_jobs) as pool:
        list(pool.map(run_suite, scripts))
    missing = [f"{name}: {note}" for name, code, _, _, note in rows.values() if code != 0]
    print(f"Authored suites {len(rows) - len(missing)}/{len(rows)}", *missing, sep="\n")
    return all(code == 0 or he and name in PETTA_ONLY for name, code, *_ in rows.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("gslt_source", type=Path, help="Mettapedia/metta/gslt")
    parser.add_argument("work", type=Path)
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--only", help="regular expression on the source path")
    parser.add_argument("--authored", action="store_true", help="also run the direct source and proof suites")
    parser.add_argument("--history-client", type=Path, help="use this set history client for stock replay")
    parser.add_argument("--require-complete", action="store_true", help="also fail for individually identified gaps")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--without-history", action="store_true", help="run worker checks without history recording")
    parser.add_argument("--suite-jobs", type=int, default=1,
                        help="independent authored suites to run concurrently (default 1)")
    parser.add_argument("--timeout", type=float)
    parser.add_argument("--suite-timeout", type=float, help="stop an authored suite after so many seconds")
    parser.add_argument("--language", choices=("petta", "he"), default="petta",
                        help="the dialect that runs the programs (default petta)")
    parser.add_argument("--budget", type=int, default=20000000, help="work allowance per Transform query")
    options = parser.parse_args()
    if options.suite_jobs < 1:
        parser.error("--suite-jobs must be positive")
    options.cetta = options.cetta.resolve(strict=True)
    if options.language == "he":
        os.environ["CETTA_ENGINE"], options.cetta = str(options.cetta), FIXTURES / "he_engine.py"
    root = options.gslt_source.resolve(strict=True)
    options.gslt_source = root
    options.work = options.work.resolve()
    options.work.mkdir(exist_ok=True, parents=True)
    os.environ["HE_CALLS"] = str(options.work / "corpus.calls")
    libraries = [path.resolve(strict=True) for path in options.library]
    if options.authored:
        oslf = next((p for p in libraries if (p / "RegexCore.module").is_file()), None)
        if not oslf:
            parser.error("--authored needs the OSLF language directory among the --library arguments")
    options.library = directories([root / "module", root / "examples", *libraries])
    files = [(f"{label}/{path.relative_to(folder)}", path)
             for label, folder in (("module", root / "module"), ("fixtures", FIXTURES))
             for path in sorted(folder.rglob("*.module"))]
    if options.only:
        files = [entry for entry in files if re.search(options.only, entry[0])]
    if not files and not options.authored:
        parser.error("no modules selected")
    counts = Counter()
    totals = Counter()
    accepted = {"conversion", "formation", "replay", "sequent", "derivation", "negative", "refusal"}
    failed = False
    with (options.work / "coverage.tsv").open("w") as ledger, ThreadPoolExecutor(options.jobs) as pool:
        report = csv.DictWriter(ledger, fieldnames=Reading.__annotations__, delimiter="\t")
        report.writeheader()
        futures = [pool.submit(check_module, options, entry) for entry in files]
        for future in futures:
            for reading in future.result():
                counts[reading.result] += 1
                totals.update({k: v for k, v in asdict(reading).items() if isinstance(v, int)})
                if reading.other_reading:
                    print(reading.source, reading.other_reading, file=sys.stderr)
                    if options.require_complete:
                        failed = True
                if reading.result not in accepted:
                    print(reading.source, reading.theory, reading.result, reading.detail, file=sys.stderr)
                    if options.require_complete or not reading.result.endswith("-gap"):
                        failed = True
                report.writerow(asdict(reading))
            ledger.flush()
    print(len(files), "files", dict(counts))
    print(totals["rewrites"], "source rewrites =", totals["emitted_rewrites"] - totals["mixed_rules"],
          "contraction only +", totals["mixed_rules"], "both +", totals["context_rules"],
          "context only,", totals["positions"], "typed positions")
    if options.require_complete and not options.only:
        subprocess.run([sys.executable, "-B", FIXTURES / "check_module_inventory.py",
                        options.cetta, root, options.work], check=True)
    if options.authored and not authored_checks(options, oslf):
        failed = True
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
