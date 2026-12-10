#!/usr/bin/env python3
"""Install a retained RuleC implementation beside a checked Datalog compiler."""
# Parked with rulec (2026-12-09): emit_datalog_rulec.lean no longer writes export or (prefix "dl_"), so rulec emits neither the entry points nor the dl_ names used below.

import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from build_lean_source_compilers import call_provider


def c_string(text):
    bytes_ = text.encode("utf-8")
    fragments = []
    for offset in range(0, len(bytes_), 64):
        body = "".join(
            chr(b) if 32 <= b < 127 and b not in (34, 92) else f"\\{b:03o}"
            for b in bytes_[offset:offset + 64])
        fragments.append(f'"{body}"')
    return "\n    ".join(fragments) or '""'


def vector(type_, values):
    return f"(const {type_}[]){{{', '.join(map(str, values))}}}" if values else "NULL"


def artifact_layout(layout, wire):
    relations = [name.replace(".", ":") for name in layout["relations"]]
    types = layout["relation_types"]
    inputs = layout["input_relations"]
    outputs = layout["outputs"]
    accesses = layout["accesses"]
    matches = layout["matches"]
    count = layout["literal_count"]
    if max(map(len, types), default=0) > 15 or any(len(m["reads"]) > 8 for m in matches):
        raise ValueError("the captured scalar join requires at most fifteen columns and eight reads")
    if any(max(len(m["inputs"]), len(m["outputs"])) > 64 for m in matches):
        raise ValueError("the captured scalar join requires at most sixty-four bindings")
    if any(t not in (0, 1, 2) for signature in types for t in signature):
        raise ValueError("the captured scalar join requires symbol or integer columns")

    lines = [
        f"#define PORT_FETCH {int(bool(accesses))}",
        f"#define PORT_MATCH {int(bool(matches))}",
        f"#define PORT_ORDER {int(layout['ordered'])}",
        f"static const char program_wire[] = {c_string(wire)};",
        "static const Relation relations[] = {",
    ]
    for name, signature in zip(relations, types, strict=True):
        lines.append(f"  {{{c_string(name)}, {len(signature)}, {vector('uint8_t', signature)}}},")
    if not relations:
        lines.append("  {0},")
    lines.extend(["};",
        f"static const size_t input_count = {len(inputs)};",
        f"static const size_t input_relations[] = {{{', '.join(map(str, inputs)) or '0'}}};",
        f"static const char *const input_heads[] = {{{', '.join(c_string(relations[i]) for i in inputs) or 'NULL'}}};",
        f"static const size_t literal_count = {count};", "static const Value literals[] = {"])
    for type_, value in zip(layout["value_types"][:count], layout["values"][:count], strict=True):
        if type_ == 0:
            scalar = ("{.kind = CETTA_SOURCE_STRING_V1, .bytes = " + c_string(value) +
                      f", .length = {len(value.encode('utf-8'))}" + "}")
        else:
            number = int(value)
            if not -(2**63) <= number < 2**63:
                raise ValueError("an authored literal is outside the captured integer carrier")
            expression = "INT64_MIN" if number == -(2**63) else f"INT64_C({number})"
            scalar = "{.kind = CETTA_SOURCE_INTEGER_V1, .integer = " + expression + "}"
        lines.append("  {.type = " + str(type_) + ", .scalar = " + scalar + "},")
    if not count:
        lines.append("  {0},")
    lines.extend(["};", f"static const size_t access_count = {len(accesses)};",
                  "#if PORT_FETCH", "static const Access accesses[] = {"])
    for view in accesses:
        relation, bound = view["relation"], view["inputs"]
        signature = types[relation]
        mask = ["true" if i in bound else "false" for i in range(len(signature))]
        rest = [t for i, t in enumerate(signature) if i not in bound]
        lines.append(f"  {{{relation}, {vector('bool', mask)}, {vector('uint8_t', rest)}}},")
    lines.extend(["};", "#endif", f"static const size_t region_count = {len(matches)};",
                  "#if PORT_MATCH", "static const Region regions[] = {"])
    for region in matches:
        fields = {}
        reads = []
        for read in region["reads"]:
            signature = types[read["relation"]]
            for operand, type_ in zip(read["fields"], signature, strict=True):
                if operand < 0 and fields.setdefault(-1 - operand, type_) != type_:
                    raise ValueError("inconsistent types for a captured variable")
            reads.append(f"{{{read['relation']}, {vector('int64_t', read['fields'])}, "
                         f"{vector('uint64_t', read['columns'])}, {len(read['columns'])}}}")
        types_out = [fields[slot] for slot in region["outputs"]]
        fields_in = vector("uint32_t", region["inputs"])
        fields_out = vector("uint32_t", region["outputs"])
        lines.append(f"  {{{vector('Pattern', reads)}, {len(reads)}, {fields_in}, {fields_out}, "
                     f"{len(region['inputs'])}, {len(region['outputs'])}, {vector('uint8_t', types_out)}}},")
    lines.extend(["};", "#endif", f"static const size_t output_count = {len(outputs)};",
                  "static const Output outputs[] = {"])
    lines.extend(f"  {{{relation}, dl_start_ask_r{relation}m}}," for relation in outputs)
    if not outputs:
        lines.append("  {0},")
    return "\n".join([*lines, "};", ""])


def build(rulec, checked, compiler, artifact, package, lean_root):
    compiler, artifact, package = [path.resolve() for path in (compiler, artifact, package)]
    if len({checked, compiler, artifact, package}) != 4:
        raise ValueError("the checked program, compiler, image and package need distinct paths")
    artifact.parent.mkdir(parents=True, exist_ok=True)
    package.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="datalog-port-", dir=artifact.parent) as temp:
        work = Path(temp)
        plan = work / "plan"
        emitter = lean_root.parent.parent / "metta/gslt/tools/emit_datalog_rulec.lean"
        subprocess.run(["lake", "env", "lean", "--run", emitter, "--image", checked, plan],
                       cwd=lean_root, check=True)
        layout = json.loads((plan / "layout.json").read_text())
        wire = (plan / "program.wire").read_text()
        subprocess.run([rulec, "--tcalc-paper", plan / "program.tcalc", "--emit", work / "program.c",
                        "--emit-h", work / "program.h"], check=True)
        if "#define dl_HAS_RETAINED_CALLS 1" not in (work / "program.h").read_text():
            raise ValueError("this program requires a premise without a retained native implementation")
        (work / "port_layout.h").write_text(artifact_layout(layout, wire))
        relative = os.path.relpath(compiler.parent, artifact.parent)
        subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-std=c11", "-O3",
                        "-Wall", "-Wextra", "-Werror", "-pthread", "-fPIC", "-fvisibility=hidden", "-shared",
                        "-I", ROOT, "-I", work, work / "program.c",
                        ROOT / "tools/rulec/datalog_source_execution.c",
                        "-Wl,-z,defs", "-Wl,--no-as-needed", "-L", compiler.parent,
                        f"-Wl,-l:{compiler.name}", f"-Wl,-rpath,$ORIGIN/{relative}",
                        "-o", work / artifact.name], check=True)
        (work / artifact.name).replace(artifact)
    reply = call_provider(compiler, "package", os.path.relpath(artifact, package.parent))
    if not reply["ok"]:
        raise ValueError(reply["message"])
    package.write_text(reply["value"]["module"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("rulec", "checked_program", "compiler", "artifact", "package"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--lean-root", type=Path, default=ROOT.parent.parent / "Mettapedia/lean/mettapedia")
    args = parser.parse_args()
    build(args.rulec.resolve(), args.checked_program.resolve(), args.compiler, args.artifact,
          args.package, args.lean_root.resolve())
