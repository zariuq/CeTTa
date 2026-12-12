"""Build a CeTTa observer from an authored strategy or an exported artifact."""
# Parked with rulec (2026-12-09): authored programs no longer say export or (prefix "pc_"), so rulec emits neither the entry points nor the pc_ names used below.

import argparse
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile


def export_strategy(module, strategy, theory, roots, lean_root, work, heads=False, comparison=None):
    driver = work / "Export.lean"
    artifact = work / "artifact.json"
    search = ""
    if roots:
        search = " using [" + ", ".join(json.dumps(str(root.resolve()), ensure_ascii=False) for root in roots) + "]"
    arguments = (str(module.resolve(strict=True)), theory, strategy, artifact.name)
    selection = " ".join(json.dumps(value, ensure_ascii=False) for value in arguments)
    observations = ' observing "heads"' if heads else ""
    if comparison is not None:
        observations += " comparing " + json.dumps(comparison, ensure_ascii=False)
    exporter = "Export" if comparison is not None else "WordExport"
    driver.write_text(
        f"import Mettapedia.GSLT.Compilation.PrivateCalls.{exporter}\n"
        f"#export_private_evaluation_from {selection}{search}{observations}\n",
        encoding="utf-8",
    )
    result = subprocess.run(["lake", "env", "lean", driver], cwd=lean_root,
                            capture_output=True, text=True, check=False)
    if result.returncode:
        detail = "\n".join(text.strip() for text in (result.stdout, result.stderr) if text.strip())
        raise ValueError(f"authored strategy export failed\n{detail}")
    return json.loads(artifact.read_text(encoding="utf-8"))


def index(value, bound):
    return type(value) is int and 0 <= value < bound


def binder_sorts(constructor, legacy_sort):
    if "binderSorts" in constructor:
        return constructor["binderSorts"]
    bits = constructor.get("binders", [False] * len(constructor["fields"]))
    return [legacy_sort if binds else None for binds in bits]


def input_scope(artifact):
    legacy_sort = artifact.get("scopeSort")
    domains = {sort for constructor in artifact["constructors"]
               for sort in binder_sorts(constructor, legacy_sort) if sort is not None}
    if not domains:
        return legacy_sort is not None, legacy_sort
    return True, next(iter(domains)) if len(domains) == 1 else None


def premise_counts(artifact):
    scoped, _ = input_scope(artifact)
    origins = (artifact.get("receiptLayout") or {}).get("rewrites", [])
    counts = []
    for ordinal, width in enumerate(artifact["proofArities"]):
        declared = origins[ordinal] if ordinal < len(origins) else {}
        count = declared.get("premises", 0 if scoped else width)
        if not index(count, width + 1):
            raise ValueError(f"proof {ordinal} has an invalid premise layout")
        counts.append(count)
    return counts


def validate(artifact):
    sorts = artifact["sorts"]
    if not isinstance(artifact["paper"], str) or not isinstance(sorts, list) or not all(
        isinstance(sort, str) for sort in sorts
    ):
        raise ValueError("a private-call artifact requires paper clauses and a sort list")
    if not isinstance(artifact["constructors"], list) or not isinstance(artifact["proofArities"], list):
        raise ValueError("a private-call artifact requires a constructor and proof layout")
    scope = artifact.get("scopeSort")
    if scope is not None and not index(scope, len(sorts)):
        raise ValueError("the scoped variable sort is outside the artifact's sort list")
    for row in artifact["constructors"]:
        if not isinstance(row["name"], str) or not index(row["sort"], len(sorts)):
            raise ValueError("a constructor has an invalid name or result sort")
        fields = row["fields"]
        if not isinstance(fields, list) or len(fields) > 255 or not all(index(field, len(sorts)) for field in fields):
            raise ValueError(f"constructor {row['name']} has an unsupported field layout")
        binders = row.get("binders", [False] * len(fields))
        if not isinstance(binders, list) or len(binders) != len(fields) or not all(type(bit) is bool for bit in binders):
            raise ValueError(f"constructor {row['name']} has an invalid binder layout")
        domains = binder_sorts(row, scope)
        if (not isinstance(domains, list) or len(domains) != len(fields) or
                any(domain is not None and not index(domain, len(sorts)) for domain in domains) or
                ("binders" in row and binders != [domain is not None for domain in domains])):
            raise ValueError(f"constructor {row['name']} has an invalid binder sort")
    scoped, external = input_scope(artifact)
    if "scopeSort" in artifact and scope != external:
        raise ValueError("the external variable sort disagrees with the declared scopes")
    metered = artifact.get("metered", scoped)
    if type(metered) is not bool or (scoped and not metered):
        raise ValueError("the artifact has an invalid guest meter layout")
    root_only = artifact.get("rootOnly", False)
    if type(root_only) is not bool or (root_only and (scoped or not metered)):
        raise ValueError("the artifact has an invalid root-only query qualification")
    if not all(index(arity, 256) for arity in artifact["proofArities"]):
        raise ValueError("a proof constructor exceeds the native field width")
    premise_counts(artifact)
    selection = artifact.get("selection")
    if selection is not None and (not isinstance(selection, dict) or not all(
        isinstance(selection.get(key), str) and selection[key] for key in ("theory", "strategy")
    )):
        raise ValueError("the source selection requires a theory and a strategy")


def source_layout(artifact):
    """The object reader's signature, from the same compilation as the calls."""
    selection = artifact.get("selection")
    if selection is None:
        return '\"\"'
    constructors = [[row["name"], row["sort"], list(zip(row["fields"], binder_sorts(row, artifact.get("scopeSort"))))]
                    for row in artifact["constructors"]]
    layout = [selection["theory"], selection["strategy"], artifact["sorts"], constructors]
    return json.dumps(json.dumps(layout, ensure_ascii=True, separators=(",", ":")))


def c_string(value):
    return '"' + "".join(f"\\{byte:03o}" for byte in value.encode("utf-8")) + '"'


def receipt_ports(artifact):
    layout = artifact.get("receiptLayout")
    if layout is None:
        return None
    constructors = artifact["constructors"]
    collections = {"ports", "rewrites", "visits", "views", "waiting"}
    if not isinstance(layout, dict) or not all(isinstance(layout.get(key), list) for key in collections):
        raise ValueError("a reference layout requires ports and the origins of rewrites, visits, views and lookups")
    ports = layout["ports"]
    if len(ports) != len(constructors) or any(
        not isinstance(names, list) or len(names) != len(ctor["fields"]) or
        not all(isinstance(name, str) and name and "\0" not in name for name in names) or
        len(set(names)) != len(names)
        for ctor, names in zip(constructors, ports)
    ):
        raise ValueError("each constructor field needs a distinct receipt port name")
    return ports


def receipt_visits(layout, ports):
    visits = layout["visits"]
    stages = set()
    for visit in visits:
        if not isinstance(visit, dict) or not isinstance(visit.get("stage"), str) or not visit["stage"]:
            raise ValueError("a continuation requires a generated stage name")
        if visit["stage"] in stages:
            raise ValueError("a generated continuation has multiple origins")
        stages.add(visit["stage"])
        if not index(visit.get("constructor"), len(ports)) or not index(
            visit.get("port"), len(ports[visit["constructor"]])
        ):
            raise ValueError("a continuation names a port outside its constructor")
    return visits


def reference_layout(artifact):
    """Render the source origins beside the generated reference rules."""
    ports = receipt_ports(artifact)
    if ports is None:
        return ""
    layout, constructors, sorts = (artifact[key] for key in ("receiptLayout", "constructors", "sorts"))
    receipt_visits(layout, ports)

    def distinct(entries, key):
        names = [entry[key] for entry in entries]
        return len(set(names)) == len(names)

    for entries, names, unique in ((layout["rewrites"], ("rule", "source"), "rule"),
                                   (layout["views"], ("rule", "source", "domain"), "rule"),
                                   (layout["waiting"], ("rule", "sort"), "rule")):
        if not all(isinstance(entry, dict) and all(isinstance(entry.get(key), str) and entry[key]
                                                  for key in names) for entry in entries):
            raise ValueError("a reference origin has an invalid name")
        if not distinct(entries, unique):
            raise ValueError("a generated reference address has multiple origins")
    domains = {f"PcSort{i}" for i in range(len(sorts))}
    if any(entry["domain"] not in domains or type(entry.get("right")) is not bool or
           not index(entry.get("constructor"), len(constructors)) or
           (entry.get("application") is not None and not index(entry["application"], len(constructors)))
           for entry in layout["views"]):
        raise ValueError("an equation view requires a declared constructor, binder and side")
    if any(not index(entry.get("constructor"), len(constructors)) or
           entry["sort"] != f'PcSort{constructors[entry["constructor"]]["sort"]}' for entry in layout["waiting"]):
        raise ValueError("a definition lookup requires its constructor's declared sort")
    later_first = layout.get("laterFirst")
    if later_first is not None and type(later_first) is not bool:
        raise ValueError("an unfolding priority must be earlier or later")
    if later_first is None and layout["waiting"]:
        raise ValueError("definition lookups require an unfolding priority")
    priority = {None: "CETTA_GSLT_UNFOLD_ORDER_UNKNOWN", False: "CETTA_GSLT_UNFOLD_EARLIER_FIRST",
                True: "CETTA_GSLT_UNFOLD_LATER_FIRST"}[later_first]

    def table(type_name, name, entries):
        entries = list(entries)
        return [f"static const {type_name} {name}[] = {{", *(entries or ["    {0},"]), "};"]

    output = ['\n#include "native/gslt_reference_layout.h"', ""]
    output += table("CettaGsltReferenceName", "reference_sorts", (
        f'    {{"PcSort{i}", {c_string(name)}}},' for i, name in enumerate(sorts)))
    for i, names in enumerate(ports):
        if names:
            output += table("CettaGsltReferenceName", f"reference_ports_{i}", (
                f'    {{"PcPort{i}_{j}", {c_string(name)}}},' for j, name in enumerate(names)))
    output += table("CettaGsltReferenceConstructor", "reference_constructors", (
        f'    {{"PcCtor{i}", {c_string(ctor["name"])}, '
        f'{f"reference_ports_{i}" if ports[i] else "NULL"}, {len(ports[i])}}},'
        for i, ctor in enumerate(constructors)))
    output += table("CettaGsltReferenceRewrite", "reference_rewrites", (
        f'    {{{c_string(row["rule"])}, {c_string(row["source"])}}},'
        for row in layout["rewrites"]))
    output += table("CettaGsltReferenceVisit", "reference_visits", (
        f'    {{{c_string(row["stage"])}, {row["constructor"]}, {row["port"]}}},' for row in layout["visits"]))
    output += table("CettaGsltReferenceView", "reference_views", (
        f'    {{{c_string(row["rule"])}, {c_string(row["source"])}, {c_string(row["domain"])}, '
        f'{"true" if row["right"] else "false"}, {row["constructor"]}, '
        f'{len(constructors) if row.get("application") is None else row["application"]}}},' for row in layout["views"]))
    output += table("CettaGsltReferenceWaiting", "reference_waiting", (
        f'    {{{c_string(row["rule"])}, {c_string(row["sort"])}, {row["constructor"]}}},'
        for row in layout["waiting"]))
    output += ["const CettaGsltReferenceLayout *pc_reference_layout(void) {",
               "    static const CettaGsltReferenceLayout layout = {",
               f"        .sorts = reference_sorts, .sort_count = {len(sorts)},",
               f"        .constructors = reference_constructors, .constructor_count = {len(constructors)},",
               f'        .rewrites = reference_rewrites, .rewrite_count = {len(layout["rewrites"])},',
               f'        .visits = reference_visits, .visit_count = {len(layout["visits"])},',
               f'        .views = reference_views, .view_count = {len(layout["views"])},',
               f'        .waiting = reference_waiting, .waiting_count = {len(layout["waiting"])},',
               f"        .unfold_order = {priority}, .rule_label = pc_reference_rule_label,",
               "    };", "    return &layout;", "}", "",
               "tc_call_rule *pc_reference_authored(tr_ctx *ctx, size_t *count) {",
               "    tc_call_rule *rules = pc_reference(ctx, count);",
               "    const CettaGsltReferenceLayout *layout = pc_reference_layout();",
               "    for (size_t i = 0; i < *count; ++i) rules[i].origin = layout;",
               "    return rules;", "}", ""]
    return "\n".join(output)


def wire_header(artifact, takes_depth, modes, links_arity, head_observer, lazy_observer, comparison_arity,
                head_evidence):
    scoped, external = input_scope(artifact)
    metered = artifact.get("metered", scoped)
    root_only = artifact.get("rootOnly", False)
    receipt = receipt_ports(artifact) if comparison_arity and scoped else None
    named_slots = 0
    constructors = []
    labels = ['    [TB_TAG_LAM] = "PcBinder",' if scoped else "    [0] = NULL,"]
    premises = []
    for ordinal, row in enumerate(artifact["constructors"]):
        name, arity = f"PcCtor{ordinal}", len(row["fields"])
        tag = f"pc_TAG_{name}_{arity}" if arity else "0"
        fields = "NULL"
        if arity:
            ports = zip(row["fields"], binder_sorts(row, artifact.get("scopeSort")))
            entries = ", ".join(f"{{{sort}, {domain if domain is not None else 'UINT32_MAX'}}}"
                                for sort, domain in ports)
            fields = f"(const Field[]){{{entries}}}"
            labels.append(f'    [{tag}] = "{name}",')
        source = c_string(row["name"])
        width = len(row["name"].encode("utf-8"))
        names, offset = "NULL", 0
        if receipt is not None:
            ports = ", ".join(c_string(port) for port in receipt[ordinal])
            names = f"(const char *const[]){{{ports}}}" if arity else "NULL"
            offset = named_slots
            if arity:
                named_slots += arity + 1
        constructors.append(f'    {{"{name}", {source}, {width}, {tag}, {arity}, {row["sort"]}, '
                            f'{fields}, {names}, {offset}}},')
    for ordinal, (arity, count) in enumerate(zip(artifact["proofArities"], premise_counts(artifact), strict=True)):
        if arity:
            tag = f"pc_TAG_PcProof{ordinal}_{arity}"
            labels.append(f'    [{tag}] = "PcProof{ordinal}",')
            if count:
                premises.append(f'    [{tag}] = {count}u,')
    for name, arity in (("PcRoot", 2), ("PcVisit", 3), ("PcPremise", 1), ("PcCallEntry", 3),
                        ("PcCallSuffix", 2), ("PcCallFrame", 2), ("PcCallOpen", 3), ("PcCallScope", 1), ("PcCallScope", 2),
                        ("PcHeadValue", 2), ("PcHeadStopped", 3), ("PcHeadFrame", 2), ("PcHeadFire", 5),
                        ("PcHeadSequence", 2),
                        ("PcWaiting", 2), ("PcFound", 2), ("PcLazyTrace", 3), ("PcLazyMeet", 2),
                        ("PcLazyResumed", 3), ("PcLazyFolded", 2), ("PcDefinitionUse", 7),
                        ("PcCmpSeq", 2), ("PcCmpField", 2), ("PcCmpSpine", 2),
                        ("PcCmpUnder", 2), ("PcCmpRetry", 2), ("PcCmpEta", 5)):
        tag = f"pc_TAG_{name}_{arity}"
        labels.extend([f"#ifdef {tag}", f'    [{tag}] = "{name}",', "#endif"])
    if scoped:
        for name, arity in (("PcFree", 1), ("PcAmbient", 1), ("PcBeta", 2)):
            tag = f"pc_TAG_{name}_{arity}"
            labels.extend([f"#ifdef {tag}", f'    [{tag}] = "{name}",', "#endif"])
    caller_modes = []
    if modes is not None:
        roles = [[index, name, arity] for name, (index, arity) in modes.items()
                 if name in ("evaluate", "resume_word") or re.fullmatch(r"evaluate_[0-9]+", name)]
        wire = json.dumps(roles, separators=(",", ":"))
        caller_modes = [
            f"#define PC_GUEST_MODE {modes['guest_step'][0]}u",
            f"static const char caller_roles[] = {json.dumps(wire)};",
        ]
    named = []
    if receipt is not None:
        named = [f"static const size_t named_slot_count = {named_slots}u;"]
        if head_evidence:
            visits = receipt_visits(artifact["receiptLayout"], receipt)
            spine = all(artifact["constructors"][visit["constructor"]]["name"] in ("App", "TypeApp")
                        and receipt[visit["constructor"]][visit["port"]] == "function" for visit in visits)
            named.append(f"#define PC_NAMED_SPINE {int(spine)}")
            if spine:
                named.extend(['#include "native/gslt_reference_layout.h"',
                              'static const CettaGsltReferenceVisit named_visits[] = {'])
                named.extend([f'    {{{c_string(visit["stage"])}, {visit["constructor"]}u, {visit["port"]}u}},'
                              for visit in visits] or ['    {0},'])
                named.extend(["};", f"static const size_t named_visit_count = {len(visits)}u;"])
    return "\n".join([
        f"#define PC_SCOPED_INPUT {int(scoped)}",
        f"#define PC_METERED {int(metered)}",
        f"#define PC_ROOT_ONLY {int(root_only)}",
        f"#define PC_CALL_SUMMARY {int(bool(links_arity))}",
        f"#define PC_HEAD_OBSERVER {int(head_observer)}",
        f"#define PC_HEAD_EVIDENCE {int(head_evidence)}",
        f"#define PC_LAZY_OBSERVER {int(lazy_observer)}",
        f"#define PC_COMPARE_OBSERVER {int(bool(comparison_arity))}",
        f"#define PC_NAMED_PORTS {int(receipt is not None)}",
        f"#define PC_COMPARE_TAKES_DEPTH {int(comparison_arity == 4)}",
        f"#define PC_LINKS_TAKES_DEPTH {int(links_arity == 2)}",
        f"#define PC_EVALUATE_TAKES_DEPTH {int(takes_depth)}",
        *caller_modes,
        "static const Constructor constructors[] = {", *(constructors or ["    {0},"]), "};",
        f"static const uint32_t constructor_count = {len(constructors)}u;",
        f"static const uint32_t sort_count = {len(artifact['sorts'])}u;",
        *(["static const char *const source_sorts[] = {",
           *[f"    {c_string(sort)}," for sort in artifact["sorts"]], "};"]
          if comparison_arity and scoped else []),
        f"static const char *const authored_layout = {source_layout(artifact)};",
        *named,
        *([f"static const uint32_t external_sort = {str(external) + 'u' if external is not None else 'UINT32_MAX'};"]
          if scoped else []),
        "static const char *const labels[] = {", *labels, "};",
        *(["static const uint8_t proof_premises[sizeof(labels) / sizeof(*labels)] = {",
           *(premises or ["    0,"]), "};"] if metered else []), "",
    ])


def exported_arity(header, name, result="TbList"):
    match = re.search(rf"^{result} pc_fn_ask_{name}\(pc_Ctx \*ctx((?:, TbTerm a[0-9]+)+)\);$",
                      header, re.MULTILINE)
    return match[1].count(",") if match else 0


def build(rulec, artifact, output, compiler, root_journal=False, schedule_journal=False,
          call_schedule=None, reference_plan=None, native_source=None):
    validate(artifact)
    metadata = reference_layout(artifact) if reference_plan is not None else ""
    ce_tta = Path(__file__).resolve().parents[2]
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="paper-observer-", dir=output.parent) as directory:
        work = Path(directory)
        paper = work / "strategy.tcalc"
        generated = work / "compiled.c"
        header = work / "compiled.h"
        library = work / "observer.so"
        paper.write_text(artifact["paper"], encoding="utf-8")
        runtime = ["--binder-rt", "tools/rulec/private_call_journal.h"] if root_journal or schedule_journal else []
        evidence = ["--emit-call-schedule", call_schedule] if call_schedule is not None else []
        if reference_plan is not None:
            evidence.extend(["--emit-reference", reference_plan])
        subprocess.run([rulec, "--tcalc-paper", paper, "--emit", generated, "--emit-h", header,
                        *runtime, *evidence], check=True)
        if metadata:
            with reference_plan.open("a", encoding="utf-8") as file:
                file.write(metadata)
        interface = header.read_text(encoding="utf-8")
        evaluate_arity = exported_arity(interface, "evaluate")
        seed_arity = exported_arity(interface, "must_seed")
        links_arity = exported_arity(interface, "must_links")
        offer_arity = exported_arity(interface, "word_offer")
        resume_arity = exported_arity(interface, "word_resume")
        arm_arity = exported_arity(interface, "guest_arm")
        direct_arity = exported_arity(interface, "guest_direct")
        roster_arity = exported_arity(interface, "guest_roster", "TbTerm")
        plan_arity = exported_arity(interface, "guest_plan", "TbTerm")
        fill_arity = exported_arity(interface, "guest_fill", "TbTerm")
        head_arity = exported_arity(interface, "head_observe")
        head_evidence_arity = exported_arity(interface, "head_evidence")
        lazy_arity = exported_arity(interface, "lazy_observe")
        compare_arity = exported_arity(interface, "compare_observe")
        if (seed_arity, links_arity) not in ((0, 0), (2, 1), (2, 2)):
            raise ValueError("the generated all-path observer has an invalid call layout")
        if (offer_arity, resume_arity) not in ((0, 0), (1, 0), (1, 2)) or (offer_arity and seed_arity != 2):
            raise ValueError("the generated word controller has an invalid call layout")
        if arm_arity not in (0, 2) or (arm_arity and not offer_arity):
            raise ValueError("the generated declaration producer has an invalid call layout")
        if direct_arity not in (0, 1) or (direct_arity and not arm_arity):
            raise ValueError("the generated nonemptiness probe has an invalid call layout")
        if (roster_arity, plan_arity, fill_arity) not in ((0, 0, 0), (1, 0, 2), (1, 2, 2)) or (
                roster_arity and not offer_arity):
            raise ValueError("the generated guest join has an invalid call layout")
        metered = artifact.get("metered", input_scope(artifact)[0])
        if evaluate_arity not in ((3, 4) if metered else (2,)):
            raise ValueError("the generated evaluate entry does not have the qualified input layout")
        if head_arity not in (0, 2):
            raise ValueError("the generated head observer has an invalid call layout")
        if head_evidence_arity not in (0, 2) or (head_evidence_arity and not compare_arity):
            raise ValueError("the generated head evidence has an invalid call layout")
        if lazy_arity not in (0, 3):
            raise ValueError("the generated comparison observer has an invalid call layout")
        if compare_arity not in (0, 3, 4) or (compare_arity and not lazy_arity):
            raise ValueError("the generated structural comparison has an invalid call layout")
        # Use the generated entry's call-table mode rather than a declaration ordinal.
        modes = None
        if schedule_journal:
            wrappers = re.finditer(
                r"^(?:TB_FN )?TbList pc_fn_ask_([a-z0-9_]+)\(pc_Ctx \*ctx"
                r"((?:, TbTerm a[0-9]+)+)\) \{\n"
                r"  return pc_query\(ctx, ([0-9]+)u, ([0-9]+)u, "
                r"\((?:const )?TbTerm\[\]\)\{([^{}]*)\}\);\n\}",
                generated.read_text(encoding="utf-8"), re.MULTILINE)
            modes = {}
            for name, inputs, mode, arity, arguments in (m.groups() for m in wrappers):
                count = int(arity)
                ports = ", ".join(f"a{i}" for i in range(count))
                if inputs.count(",") != count or arguments != ports:
                    raise ValueError(f"{name} has a different generated input layout")
                modes[name] = (int(mode), count)
            if modes.get("guest_step", (None, None))[1] != 1 or "evaluate" not in modes:
                raise ValueError("the generated guest-step entry does not have the qualified call layout")
        header_text = wire_header(artifact, evaluate_arity == 4, modes, links_arity, bool(head_arity),
                                  bool(lazy_arity), compare_arity, bool(head_evidence_arity))
        retained = all(f"{entry}(" in interface for entry in (
            "pc_advance", "pc_start_ask_guest_step", "pc_bind_read_closed_miss"))
        retained_must = bool(links_arity and retained and all(f"{entry}(" in interface for entry in (
            "pc_start_ask_must_seed", "pc_start_ask_must_links")))
        retained_ordered = bool(metered and retained and "pc_start_ask_evaluate(" in interface)
        frontier_entries = ["pc_start_ask_must_seed", "pc_start_ask_word_offer"]
        if resume_arity:
            frontier_entries.append("pc_start_ask_word_resume")
        if arm_arity:
            frontier_entries.append("pc_start_ask_guest_arm")
        if direct_arity:
            frontier_entries.append("pc_start_ask_guest_direct")
        word_frontier = bool(retained_ordered and offer_arity and
                             all(f"{entry}(" in interface for entry in frontier_entries))
        if roster_arity and not word_frontier:
            raise ValueError("the generated guest join needs retained private calls")
        ordered_arms = word_frontier and bool(arm_arity)
        ordered_join = bool(roster_arity and "pc_TAG_PcTryJoin_4" in interface)
        header_text += (f"\n#define PC_RETAINED_MUST {int(retained_must)}\n"
                        f"#define PC_RETAINED_ORDERED {int(retained_ordered)}\n"
                        f"#define PC_WORD_FRONTIER {int(word_frontier)}\n"
                        f"#define PC_WORD_RESUME {int(bool(resume_arity))}\n"
                        f"#define PC_ORDERED_ARMS {int(ordered_arms)}\n"
                        f"#define PC_ORDERED_PROBE {int(word_frontier and bool(direct_arity))}\n"
                        f"#define PC_ORDERED_JOIN {int(ordered_join)}\n"
                        f"#define PC_JOIN_MULTI {int(bool(plan_arity))}\n")
        (work / "wire.h").write_text(header_text, encoding="utf-8")
        journal = ["-DPC_ROOT_JOURNAL"] if root_journal else []
        if schedule_journal:
            journal.append("-DPC_SCHEDULE_JOURNAL")
        subprocess.run([
            *compiler, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DRC_CHECK_BINDERS", *journal,
            "-fPIC", "-fvisibility=hidden", "-shared", "-I", ce_tta, "-I", work,
            generated, ce_tta / "tools/rulec/private_call_observer.c", "-o", library,
        ], check=True)
        if native_source is not None:
            native_source.mkdir(parents=True, exist_ok=True)
            for file in (paper, generated, header, work / "wire.h"):
                (native_source / file.name).write_bytes(file.read_bytes())
        os.replace(library, output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rulec", type=Path)
    parser.add_argument("source", type=Path, help="an authored .module file or an exported JSON artifact")
    parser.add_argument("output", type=Path)
    parser.add_argument("--strategy", help="select a named strategy in the authored module")
    parser.add_argument("--theory", default="", help="select a theory other than the authored entry")
    parser.add_argument("--module-root", type=Path, action="append", default=[], help="search root for module imports")
    parser.add_argument("--lean-root", type=Path, help="MeTTapedia Lean package used to export a strategy")
    observation = parser.add_mutually_exclusive_group()
    observation.add_argument("--heads", action="store_true", help="include the stopped-head observation of an authored strategy")
    observation.add_argument("--comparison", help="derive the initial comparison in the specified extending theory")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--root-journal", action="store_true", help="include guest-root publication journals")
    parser.add_argument("--schedule-journal", action="store_true", help="include private-call scheduling journals")
    parser.add_argument("--emit-call-schedule", type=Path, help="write the RuleC premise schedule")
    parser.add_argument("--emit-reference", type=Path, help="write the reference call plan from the same clauses")
    parser.add_argument("--emit-native-source", type=Path, help="write the compiler input, C caller and wire layout")
    options = parser.parse_args()
    if not options.strategy and (options.source.suffix == ".module" or options.theory
                                 or options.module_root or options.lean_root or options.heads or options.comparison):
        parser.error("select an authored strategy with --strategy")
    try:
        rulec = options.rulec.resolve(strict=True)
        output = options.output.resolve()
        if options.strategy:
            lean_root = options.lean_root or Path(__file__).resolve().parents[4] / "Mettapedia/lean/mettapedia"
            output.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(prefix="authored-observer-", dir=output.parent) as directory:
                artifact = export_strategy(options.source, options.strategy, options.theory,
                                           options.module_root, lean_root.resolve(strict=True), Path(directory),
                                           heads=options.heads, comparison=options.comparison)
        else:
            artifact = json.loads(options.source.read_text(encoding="utf-8"))
        build(rulec, artifact, output,
              shlex.split(options.cc), root_journal=options.root_journal, schedule_journal=options.schedule_journal,
              call_schedule=options.emit_call_schedule.resolve() if options.emit_call_schedule else None,
              reference_plan=options.emit_reference.resolve() if options.emit_reference else None,
              native_source=options.emit_native_source.resolve() if options.emit_native_source else None)
    except (OSError, KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"private call observer: {error}\n")


if __name__ == "__main__":
    main()
