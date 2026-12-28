#!/usr/bin/env python3
"""Build portable parsers and an embeddable catalog through CeTTa's compiler."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from gslt2parse_schema_v1 import StringLiteral, Symbol, parse_sexprs, render
from parser_artifact_publication_v1 import publish_file, publish_generation

ROOT = Path(__file__).resolve().parents[1]


def form(head, *args):
    return "(" + " ".join((head, *args)) + ")"


def text(value):
    return json.dumps(str(value), ensure_ascii=False)


def lets(bindings, body):
    for name, value in reversed(bindings):
        body = form("let", name, value, body)
    return body


def headed(value, name, arity):
    return isinstance(value, tuple) and len(value) == arity + 1 and value[0] == Symbol(name)


def load_manifest(path):
    document = json.loads(path.read_text(encoding="utf-8"))
    if document.get("format") != "ParserBuildManifestV1" or not isinstance(document.get("parsers"), list):
        raise ValueError("expected ParserBuildManifestV1 with a parser list")
    rows = document["parsers"]
    names = [row.get("name") for row in rows]
    if not rows or any(not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.:-]*", name)
                       for name in names) or len(set(names)) != len(names):
        raise ValueError("parser names must be nonempty, unique catalog identifiers")
    for row in rows:
        if "fragments" in row and (row.get("format") != "lbnf" or not isinstance(row["fragments"], list)
                or not all(isinstance(fragment, str) and fragment for fragment in row["fragments"])):
            raise ValueError("LBNF fragments must be an ordered list of source paths")
        if row.get("strategy", "auto") not in ("general", "auto", "predictive"):
            raise ValueError("unknown parser execution strategy")
        if row.get("format") not in ("authored", "syntax", "lbnf", "bnf", "ebnf", "join", "reader", "module"):
            raise ValueError("unknown parser input format")
        if row.get("format") == "module":
            if any(not isinstance(row.get(key), str) or not row[key]
                   for key in ("reader", "source", "theory", "start")) or row["reader"] not in names:
                raise ValueError("module input requires a manifest reader, source, closed theory and start category")
            catalog = row.get("catalog", {})
            if not isinstance(catalog, dict) or any(not isinstance(k, str) or not isinstance(v, str)
                                                    for k, v in catalog.items()):
                raise ValueError("module catalog maps explicit import locations to source files")
    return rows


def source_path(manifest, name):
    path = Path(name)
    return path.resolve() if path.is_absolute() else (manifest.parent / path).resolve()


def dependencies(manifest, rows):
    result = {manifest}
    result.update(package for _, package in fixed_source_plans(manifest))
    for row in rows:
        result.update(source_path(manifest, fragment) for fragment in row.get("fragments", []))
        if row.get("policy") == "gslt-module":
            result.add(ROOT / "lib/gslt/syntax/identifiers.metta")
        for key in ("language", "profile", "source", "authority"):
            if key in row:
                result.add(source_path(manifest, row[key]))
        if row["format"] == "module":
            result.update(source_path(manifest, path) for path in row.get("catalog", {}).values())
    # Reader construction and lowering use the existing authored libraries.
    result.update((ROOT / "lib").glob("*bnf.metta"))
    result.update((ROOT / "lib/petta").glob("*bnf.metta"))
    result.update((ROOT / "langdef/bnf").glob("*.metta"))
    result.update((ROOT / "langdef/bnf").glob("*.bnf"))
    for lane in ("he", "petta"):
        result.update((ROOT / f"langdef/{lane}/generated").glob("plain_bnf*.metta"))
    result.update((ROOT / "lib/langdef.metta", ROOT / "lib/petta/langdef.metta",
                   ROOT / "lib/lib_module.metta", ROOT / "lib/petta/lib_module.metta",
                   ROOT / "tools/gslt2parse_schema_v1.py",
                   ROOT / "tools/parser_artifact_publication_v1.py", Path(__file__).resolve()))
    if any(not path.is_file() for path in result):
        raise ValueError("a parser manifest input does not exist")
    return sorted(result)


def one_form(path):
    values = parse_sexprs(path.read_text(encoding="utf-8"), source=str(path))
    if len(values) != 1:
        raise ValueError("a structured parser input must contain one data form")
    return values[0]


def fixed_source_plans(manifest):
    entries = json.loads(manifest.read_text(encoding="utf-8")).get("fixed_source_plans", [])
    if not isinstance(entries, list):
        raise ValueError("fixed_source_plans must be a list")
    plans = {}
    for row in entries:
        if not isinstance(row, dict):
            raise ValueError("expected a fixed source plan entry")
        name, package = row.get("name"), row.get("package")
        if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.-]*", name) or name in plans:
            raise ValueError("expected a unique fixed source plan name")
        if not isinstance(package, str) or not package:
            raise ValueError("expected a source package")
        plans[name] = source_path(manifest, package)
    return plans.items()


def source_descriptor(package):
    def field(record, key):
        if not isinstance(record, tuple) or record[:1] != (Symbol("Record"),):
            raise ValueError("expected a package record")
        matches = [f[2] for f in record[1:] if headed(f, "Field", 2) and f[1] == StringLiteral(key)]
        if len(matches) != 1:
            raise ValueError(f"expected exactly one package field: {key}")
        return matches[0]

    root = one_form(package)
    if not headed(root, "module:document", 1):
        raise ValueError("expected a module:document")
    exports = field(root[1], "exports")
    if not isinstance(exports, tuple) or exports[:1] != (Symbol("List"),):
        raise ValueError("expected a list of exports")
    plans = [entry for entry in exports[1:] if field(entry, "name") == StringLiteral("parserPlan")]
    if len(plans) != 1:
        raise ValueError("expected exactly one parserPlan export")
    spec = field(plans[0], "spec")
    values = tuple(field(spec, key) for key in ("productions", "classes", "start", "selection"))
    if not all(isinstance(value, StringLiteral) for value in values):
        raise ValueError("expected four parser descriptor strings")
    return tuple(value.text for value in values)


def bake_source_plan(binary, directory, name, fields, timeout):
    program = f'!(import! &self {text(ROOT / "lib/lib_module.metta")})\n!' + lets([
        ("$parser", form("langdef:load-source-plan", *(text(s) for s in fields))),
        ("$stored", form("__cetta_lib_source_plan_bake_v1", "$parser")),
        ("$closed", form("langdef:close-source-plan", "$parser")),
    ], "(function (return (SourcePlanBuildV1 $stored $closed)))") + "\n"
    values = run_compiler(binary, directory, "source-plan-" + name, program, timeout)
    if len(values) != 1 or not headed(values[0], "SourcePlanBuildV1", 2) or not (
            isinstance(values[0][1], StringLiteral) and values[0][2] == Symbol("true")):
        raise ValueError(f"checked storage construction refused {name}: {str(values)[:500]}")
    return values[0][1].text.encode("utf-8")


class Inputs:
    def __init__(self, manifest, rows):
        self.manifest = manifest
        self.rows = {row["name"]: row for row in rows}
        self.active = set()
        self.scope = 0

    def syntax(self, name):
        if name in self.active:
            raise ValueError("cyclic build-manifest composition")
        self.active.add(name)
        scope = self.scope
        self.scope += 1
        prefix = f"$build{scope}_"
        try:
            row = self.rows[name]
            kind = row["format"]
            if kind == "syntax":
                value = one_form(source_path(self.manifest, row["source"]))
                if headed(value, "SyntaxGSLTV1", 4):
                    return form("langdef:syntax-gslt", *(render(field) for field in value[1:]))
                if headed(value, "SyntaxGSLTAdmittedV1", 1):
                    return render(value)
                raise ValueError("syntax input must be SyntaxGSLTV1 or its admitted envelope")
            if kind == "lbnf":
                policy = row.get("policy", "bnfc-documented")
                if policy not in ("bnfc-documented", "bnfc-2.9.6.3-c-flex-2.6.4", "gslt-module"):
                    raise ValueError("unknown LBNF lexical policy")
                start = text(row["start"]) if "start" in row else "LbnfDefaultStartV1"
                read, binding, source, document, failure = (prefix + role for role in
                    ("read", "binding", "source", "document", "failure"))
                source_file = source_path(self.manifest, row["source"])
                read_source = form("lbnf:read-file", text(source_file))
                if row.get("fragments"):
                    parts = [source_file, *(source_path(self.manifest, f) for f in row["fragments"])]
                    read_source = form("lbnf:read-text", text("\n".join(p.read_text(encoding="utf-8") for p in parts)))
                # The full module grammar recognizes words in name positions
                # and the same author alphabet as the scoped compiler.
                lowered = (form("gslt:module-syntax", document, start)
                           if policy == "gslt-module" else
                           form("lbnf:lower-document", document, text(name), start,
                                form("SyntaxLexicalPolicyV1", policy)))
                return lets([(read, read_source)],
                    form("case", read, form(
                        form(form("LbnfReadValueV1", binding, source, document), lowered),
                        form(failure, failure))))
            if kind == "module":
                policy = row.get("policy", "bnfc-documented")
                if policy not in ("bnfc-documented", "bnfc-2.9.6.3-c-flex-2.6.4"):
                    raise ValueError("unknown module lexical policy")
                reader = prefix + "reader"
                document, presentation, language = (prefix + role for role in
                                                   ("document", "presentation", "language"))
                # Compile the explicitly named reader through this same pipeline;
                # do not require a baked parser in the bootstrap executable.
                bindings = [(reader, self.parser(row["reader"]))]
                catalog = []
                for index, (location, path) in enumerate(row.get("catalog", {}).items()):
                    variable = prefix + f"catalog{index}"
                    bindings.append((variable, form("module:read-file", reader,
                        text("build-import:" + location), text(source_path(self.manifest, path)))))
                    catalog.append(form("ModuleCatalogEntryV1", text(location), variable))
                catalog_list = "LNil"
                for item in reversed(catalog):
                    catalog_list = form("LCons", item, catalog_list)
                bindings += [
                    (document, form("module:read-file", reader, text("build-module:" + name),
                                    text(source_path(self.manifest, row["source"])))),
                    (presentation, form("module:assemble", document, text(row["theory"]),
                                        "LNil", catalog_list, "OriginViewV1", text("build-instance:" + name))),
                    (language, form("module:language", presentation, text(name), text(row["start"]),
                                    form("SyntaxLexicalPolicyV1", policy))),
                    (prefix + "closed", form("langdef:close-parser", reader)),
                ]
                return lets(bindings, form("module:language-syntax", language))
            if kind == "join":
                operands = row.get("operands", [])
                if not isinstance(operands, list) or len(operands) < 2 or not row.get("start"):
                    raise ValueError("join requires two or more syntax operands and a start category")
                bindings = [(prefix + f"operand{i}", self.syntax(operand)) for i, operand in enumerate(operands)]
                value = prefix + "operand0"
                for i in range(1, len(operands)):
                    key = prefix + f"joined{i}"
                    bindings.append((key, form("langdef:join-syntax-gslts", text(name), text(row["start"]),
                                               value, prefix + f"operand{i}")))
                    value = key
                return lets(bindings, value)
            raise ValueError("join operands must be syntax, LBNF, module, or another join")
        finally:
            self.active.remove(name)

    def parser(self, name):
        prefix = f"$build{self.scope}_parser_"
        self.scope += 1
        syntax, raw_name, selected, failure, chosen, closed = (prefix + part for part in
            ("syntax", "raw", "selected", "failure", "chosen", "closed"))
        strategy = self.rows[name].get("strategy", "auto")
        if (self.rows[name]["format"] in ("syntax", "lbnf", "module", "join")
                and not (self.rows[name]["format"] == "module" and "profile" in self.rows[name])):
            return lets([(syntax, self.syntax(name))],
                        form("langdef:compile-parser", syntax, strategy))
        raw = self.parser_source(name)
        selection = form("case", form("__cetta_lib_parser_select_strategy", raw_name, strategy),
                         form(form(form("return", selected), selected), form(failure, failure)))
        return lets([(raw_name, raw), (chosen, selection),
                     (closed, form("langdef:close-parser", raw_name))], chosen)

    def parser_source(self, name):
        row = self.rows[name]
        kind = row["format"]
        if kind == "module" and "profile" in row:
            prefix = f"$build{self.scope}_module_"
            self.scope += 1
            reader, document, theory, core, closed = (prefix + role for role in
                ("reader", "document", "theory", "core", "closed"))
            bindings = [(reader, self.parser(row["reader"]))]
            catalog_list = "LNil"
            catalog = []
            for index, (location, path) in enumerate(row.get("catalog", {}).items()):
                variable = prefix + f"catalog{index}"
                bindings.append((variable, form("module:read-file", reader,
                    text("build-import:" + location), text(source_path(self.manifest, path)))))
                catalog.append(form("ModuleCatalogEntryV1", text(location), variable))
            for item in reversed(catalog):
                catalog_list = form("LCons", item, catalog_list)
            # A typed module core and an explicitly authored lexical profile
            # use the ordinary value-entry compiler, not the historical BNFC
            # projection (whose default trivia policy would erase spaces).
            bindings += [
                (document, form("module:read-file", reader, text("build-module:" + name),
                                text(source_path(self.manifest, row["source"])))),
                (theory, form("module:assemble", document, text(row["theory"]),
                              "LNil", catalog_list, "OriginViewV1", text("build-instance:" + name))),
                (core, form("module:core", theory, text(name))),
                (closed, form("langdef:close-parser", reader)),
            ]
            return lets(bindings, form("langdef:load-authored-parser-values", core,
                    render(one_form(source_path(self.manifest, row["profile"])))))
        if kind in ("syntax", "lbnf", "module", "join"):
            syntax = f"$build{self.scope}_syntax"
            self.scope += 1
            return lets([(syntax, self.syntax(name))],
                        form("langdef:load-syntax-gslt-parser", syntax))
        if kind == "authored":
            return form("langdef:load-authored-parser", text(source_path(self.manifest, row["language"])),
                        text(source_path(self.manifest, row["profile"])))
        if kind in ("bnf", "ebnf"):
            operation = "bnf:parser-from-file" if kind == "bnf" else "bnf:parser-from-ebnf-file"
            source = text(source_path(self.manifest, row["source"]))
            if "authority" in row:
                parser = form(operation + "-with-authority", source,
                              render(one_form(source_path(self.manifest, row["authority"]))))
            else:
                parser = form(operation, source, text(row["start"]))
            if kind == "ebnf":
                # The authored EBNF frontend exposes a source/projection
                # receipt around its underlying prepared-parser handle.
                prefix = f"$build{self.scope}_ebnf_"
                self.scope += 1
                handle, binding, source, projection, failure = (prefix + role for role in
                    ("handle", "binding", "source", "projection", "failure"))
                return form("case", parser, form(
                    form(form("EBNF:SourceParser", handle, binding, source, projection), handle),
                    form(form("EBNF:Parser", handle, projection), handle),
                    form(failure, failure)))
            return parser
        if kind == "reader":
            reader = row["reader"]
            if reader == "lbnf":
                return "(lbnf:open-reader)"
            if reader == "ebnf":
                return "(bnf:open-ebnf-reader)"
        raise ValueError("unsupported parser construction")


def run_compiler(binary, directory, name, program, timeout):
    source = directory / f"{name}.metta"
    source.write_text(program, encoding="utf-8")
    result = subprocess.run([str(binary), "--lang", "petta", "--profile", "extended", str(source)],
                            cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    (directory / f"{name}.stdout").write_text(result.stdout, encoding="utf-8")
    (directory / f"{name}.stderr").write_text(result.stderr, encoding="utf-8")
    if result.returncode:
        # The temporary directory is removed on failure; retain the compiler's
        # diagnostic in the exception rather than losing the actual cause.
        raise ValueError(f"parser compiler failed for {name}: exit {result.returncode}\n"
                         f"{result.stderr[-4000:]}")
    values = []
    for line in result.stdout.splitlines():
        if line.strip() and line != "true":
            values.extend(parse_sexprs(line))
    return values


def compile_catalog(binary, manifest, rows, output, header, timeout):
    output.mkdir(parents=True, exist_ok=True)
    inputs = Inputs(manifest, rows)
    # Generated programs live beside their artifacts, not at the source root.
    imports = ''.join(f'!(import! &self {text(ROOT / "lib" / name)})\n'
                      for name in ('lib_lbnf.metta', 'lib_bnf.metta', 'lib_module.metta'))
    if any(row.get("policy") == "gslt-module" for row in rows):
        imports += f'!(import! &self {text(ROOT / "lib/gslt/syntax/identifiers.metta")})\n'
    with tempfile.TemporaryDirectory(prefix=".partial-", dir=output) as temporary:
        directory = Path(temporary)
        artifacts = []
        for row in rows:
            name = row["name"]
            path = directory / f"{name}.tpp"
            program = imports + "!" + lets([
                ("$parser", inputs.parser(name)),
                ("$frozen", form("langdef:freeze-parser", "$parser", text(path))),
                ("$closed", form("langdef:close-parser", "$parser")),
                ("$restored", form("langdef:load-parser-artifact-checked", text(path))),
                ("$info", form("langdef:parser-info", "$restored")),
                ("$closed-restored", form("langdef:close-parser", "$restored")),
            ], "(function (return (ParserBuildResultV1 $frozen $info $closed $closed-restored)))") + "\n"
            values = run_compiler(binary, directory, name, program, timeout)
            records = [value for value in values if headed(value, "ParserBuildResultV1", 4)]
            if len(records) != 1 or not headed(records[0][1], "ParserArtifactV1", 2) or \
                    not headed(records[0][2], "ParserInfoV1", 6) or \
                    records[0][3:] != (Symbol("true"), Symbol("true")):
                raise ValueError(f"parser construction or checked restoration refused {name}: {values!r}")
            artifacts.append((name, path.read_bytes()))
        digest = hashlib.sha256()
        emitted = ["/* Generated portable parser catalog. */"]
        for index, (name, content) in enumerate(artifacts):
            digest.update(name.encode("utf-8") + b"\0")
            digest.update(len(content).to_bytes(8, "little") + content)
            emitted.append(f"static const uint8_t cetta_baked_parser_bytes_v1_{index}[] = {{")
            for offset in range(0, len(content), 24):
                emitted.append("    " + ",".join(str(byte) for byte in content[offset:offset + 24]) + ",")
            emitted.append("};")
        emitted.append("static const CettaBakedParserV1 cetta_baked_parsers_v1[] = {")
        for index, (name, _) in enumerate(artifacts):
            emitted.append(f"    {{{json.dumps(name)}, cetta_baked_parser_bytes_v1_{index}, "
                           f"sizeof(cetta_baked_parser_bytes_v1_{index})}},")
        emitted += ["};", f"#define CETTA_BAKED_PARSER_COUNT_V1 {len(artifacts)}u", ""]
        files = {name + ".tpp": artifact for name, artifact in artifacts}
        fixed = []
        for i, (name, package) in enumerate(fixed_source_plans(manifest)):
            fields = source_descriptor(package)
            content = bake_source_plan(binary, directory, name, fields, timeout)
            filename = name + ".srcpack"
            files[filename] = content
            (directory / filename).write_bytes(content)
            keys = tuple(s.encode("utf-8") for s in fields)
            digest.update(b"\0fixed-source-plan\0" + filename.encode("ascii") + b"\0")
            for value in (*keys, content):
                digest.update(len(value).to_bytes(8, "little") + value)
            array = f"cetta_baked_source_plan_bytes_{i}"
            emitted.append(f"static const uint8_t {array}[] = {{")
            for offset in range(0, len(content), 24):
                emitted.append("    " + ",".join(map(str, content[offset:offset+24])) + ",")
            emitted.append("};")
            sizes = ", ".join(str(len(s)) for s in keys)
            hashes = ", ".join(json.dumps(hashlib.sha256(s).hexdigest()) for s in keys)
            fixed.append(f'    {{{{{sizes}}}, {{{hashes}}}, {array}, sizeof({array}), '
                         f'"{hashlib.sha256(content).hexdigest()}"}},')
        if fixed:
            emitted += ["static const CettaBakedSourcePlanV1 cetta_baked_source_plans_v1[] = {",
                        *fixed, "};", "#define CETTA_BAKED_SOURCE_PLANS_V1 1", ""]
        content = "\n".join(emitted).encode("ascii")
        generation = output / digest.hexdigest()
        # The generation is published only after every parser was restored
        # by the checked loader. Interrupted construction cannot expose it.
        publish_generation(directory, generation, files)
        publish_file(header, content)
    print(f"(ParserBuildCatalogV1 {len(artifacts)} {digest.hexdigest()})")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--dependencies", action="store_true")
    parser.add_argument("--manifest-key", action="store_true")
    parser.add_argument("--cetta", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--header", type=Path)
    parser.add_argument("--timeout", type=float, default=300)
    args = parser.parse_args()
    manifest = args.manifest.resolve()
    rows = load_manifest(manifest)
    if args.manifest_key:
        print(hashlib.sha256(str(manifest).encode("utf-8") + b"\0" + manifest.read_bytes()).hexdigest()[:16])
        return
    if args.dependencies:
        def make_path(path):
            return os.path.relpath(path, ROOT).replace("\\", "\\\\").replace(" ", "\\ ").replace("#", "\\#").replace("$", "$$")
        print(" ".join(make_path(path) for path in dependencies(manifest, rows)))
        return
    if not args.cetta or not args.output or not args.header:
        parser.error("catalog construction needs --cetta, --output and --header")
    compile_catalog(args.cetta.resolve(), manifest, rows, args.output.resolve(), args.header.resolve(), args.timeout)


if __name__ == "__main__":
    main()
