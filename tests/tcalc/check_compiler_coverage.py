#!/usr/bin/env python3
"""Compare the public Transform compiler on identical authored selections.

Each emitter runs on the same host, with its own matching module grammar.
A successful emission must also load. Coverage does not establish that the
program computes the right answers.

    check_compiler_coverage.py HOST RUNNER WORK OUT --mettapedia TREE
    check_compiler_coverage.py HOST RUNNER WORK NEXT --replay OUT --only REGEX
    check_compiler_coverage.py HOST RUNNER WORK LIVE --mettapedia TREE --current-only

OUT and NEXT must be fresh directories. The replay runs the current
working library on the archived inputs, retaining both earlier emitters
and the starting library as comparators. Add --frozen to check determinism.
Missing selections, diagnostics, failed loads and unrecognized output forms
keep the coverage gate red, even on a negative fixture. Changes in source
label spelling are a separate diagnostic for the semantic probes.
For a live inventory with different source or binary revisions,
--current-only runs the same load and output controls without comparing
historical emitters. It cannot certify retention of prior successes.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass
import csv
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import time

from direct_cases import INVALID_CASES, TYPED_ENTRIES
from transform_program import trees

ROOT = Path(__file__).resolve().parents[2]
BASELINES = {"past": "4912bdb7679e13ed37fda4729e189923a54db827",
             "switch": "954b2c2e4c25534f726b1fd5837ac142c5950f68"}
GRAMMAR = "langdef/parsers/module_v1.cf"
SOURCES = ("examples", "tests", "langdef", "lib", "native", "cesta",
           "mettapedia/module", "mettapedia/examples")
LIBRARIES = ("mettapedia/module", "mettapedia/examples", "mettapedia/upstream-authoring-20261008",
             "mettapedia/oslf-languages")
LEGACY = {"result-sort", "congruence", "context", "object-signature", "telescope",
          "equation", "mode", "family", "infer", "rewrite"}
ALLOWED = {"transform", "step", "space", "native-binder", "collection", "normal-carrier", "normal-cancel"}
APPLY = ('((definition "Apply" ("f" "x") "?f[x]") '
         '(definition "Apply3" ("f" "x" "y" "z") "?f[x,y,z]"))')
# Identifiers, line and block comments, quoted names and strings follow module_v1.cf.
LEX = re.compile(r"""--[^\n]*|\{-[\s\S]*?-\}|"(?:(?:\\.)|[^"\\])*"|«[^»]*»|'(?:\\.|[^'\\])'|[\w'′]+|[^\s]""")
TOKEN = re.compile(r';[^\n]*|"(?:[^"\\]|\\.)*"|[()]|[^\s()";]+')
q = json.dumps


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest(path):
    files = {str(f.relative_to(path)): digest(f) for f in sorted(path.rglob("*")) if f.is_file()}
    return hashlib.sha256(q(files, sort_keys=True).encode()).hexdigest()


def declarations(text):
    """Scan only module-level declarations. Keep applications and templates separate."""
    tokens = [x for x in LEX.findall(text) if not x.startswith(("--", "{-"))]
    depth, default, found = 0, None, []
    for i, t in enumerate(tokens):
        if t in ("{", "}"):
            depth += 1 if t == "{" else -1
        elif depth == 1 and t == "Theory" and i + 2 < len(tokens):
            name, after = tokens[i + 1:i + 3]
            if after == "{":
                found.append((name, 0))
            elif after == "(" and ")" in tokens[i + 3:]:
                stop = tokens.index(")", i + 3)
                params = tokens[i + 3:stop]
                found.append((name, params.count(",") + 1 if params else 0))
        elif depth == 1 and t == "theory":
            default = "".join(tokens[i + 1:-1])
    return found, default


@dataclass(frozen=True)
class Case:
    file: str
    kind: str
    selector: str
    notation: str = "()"
    inputs: str = "()"
    source: str = ""

    @property
    def key(self):
        return f"{self.file}#{self.kind}:{self.selector}"


def inventory(root):
    modules, cases = [], []
    for folder in SOURCES:
        for path in sorted((root / folder).rglob("*.module")):
            key = path.relative_to(root).as_posix()
            text = path.read_text()
            declarations_here, entry = declarations(text)
            closed = list(dict.fromkeys(n for n, arity in declarations_here if arity == 0))
            if text.lstrip().startswith("(module:document"):
                selection = "document"
            elif entry is not None:
                selection = "authored"
            elif len(declarations_here) != 1:
                selection = "needs-name" if declarations_here else "no-local-theory"
            else:
                selection = "sole" if closed else "needs-arguments"
            modules.append(dict(file=key, sha256=digest(path), entry=entry, default=selection,
                                declarations=declarations_here))
            cases.append(Case(key, "default", ""))
            cases.extend(Case(key, "named", name) for name in closed)
            probe = key.removeprefix("mettapedia/").replace("tests/tcalc/", "fixtures/")
            if probe in TYPED_ENTRIES:
                typed = TYPED_ENTRIES[probe]
                if typed.inputs != "()" or typed.theory not in closed:
                    cases.append(Case(key, "observed", typed.theory, inputs=typed.inputs))
    # Explicitly supplied applications have their own rows. They never
    # stand in for the default compilation of a fragment.
    for source, application, theory, notation in [
            ("IndexedNatVecAppend", "tests/tcalc/indexed_append.module", "Converted", "()"),
            ("IndexedSearchTreeFold", "tests/tcalc/indexed_folds.module", "Search", APPLY),
            ("IndexedVectorTreeFold", "tests/tcalc/indexed_folds.module", "VectorTree", APPLY),
            ("MeTTaToMegalodon", "mettapedia/examples/MeTTaMegalodonComposition.module", "Translation", "()")]:
        original = f"mettapedia/module/{source}.module"
        if (root / original).is_file():
            cases.append(Case(original, "application", theory, notation=notation, source=application))
    return modules, cases


def library(root, case):
    result = "LNil"
    for path in reversed([(root / case.file).parent, *(root / d for d in LIBRARIES)]):
        result = f"(LCons {q(str(path))} {result})"
    return result


def request(case, root):
    args = f"{q(str(root / (case.source or case.file)))} {q(case.selector)} {library(root, case)}"
    return (f"(gslt:compile-transform {args})" if case.inputs == case.notation == "()" else
            f"(gslt:compile-transform-in {args} {case.inputs} {case.notation})")


def emit(case, root, destination):
    return f'!(coverage:save {q(str(destination))} {q(str(destination) + ".status")} {request(case, root)})'


DRIVER = '''
!(import! &self "lib/tcalc_gslt_transform.metta")
!(import! &self fs)
(= (coverage:save $dest $result $answer)
  (if (fs:exists $result)
    (fs:write $result "multiple compiler results")
    (case $answer
      (((Compiled $rules $frames $text)
        (let $written (fs:write $dest $text)
          (fs:write $result (repr (emitted $rules $frames $written)))))
       ($bad (fs:write $result (repr $bad)))))))
'''


def heads(program):
    """Read top-level declaration heads and names, including multiline declarations."""
    depth, end, rows = 0, 0, []
    for m in TOKEN.finditer(program):
        if program[end:m.start()].strip():
            raise ValueError("unreadable token")
        token, end = m.group(), m.end()
        if token.startswith(";"):
            continue
        if token == "(":
            if depth == 0:
                rows.append([])
            depth += 1
        elif token == ")":
            depth -= 1
            if depth < 0 or depth == 0 and not rows[-1]:
                raise ValueError("invalid top-level declaration")
        elif depth == 0:
            raise ValueError("stray top-level token")
        elif depth == 1 and len(rows[-1]) < 2:
            rows[-1].append(token)
    if depth or program[end:].strip() or not rows:
        raise ValueError("missing or incomplete output")
    return rows


def inspect_program(path, runner, current, timeout):
    text = path.read_text()
    record = dict(sha256=digest(path), size=len(text.encode()))
    load = {}
    try:
        diagnostic = subprocess.run([runner, "--plans", path], stdout=subprocess.DEVNULL,
                                    stderr=subprocess.PIPE, text=True, timeout=timeout)
        if diagnostic.returncode or diagnostic.stderr:
            load = dict(status="load-error", error=diagnostic.stderr[:400], code=diagnostic.returncode)
    except subprocess.TimeoutExpired:
        load = dict(status="load-timeout")
    try:
        rows = heads(text)
    except ValueError as exc:
        return dict(record, status="unmapped-output", error=str(exc))
    counts = Counter(row[0] for row in rows)
    tags = sorted(set(counts) - ALLOWED)
    names = [(x[0], x[1]) for x in rows if x[0] in ("transform", "infer", "rewrite", "equation")
             and len(x) == 2]
    record.update(counts=counts, names=names)
    if not current and any(tag not in LEGACY for tag in tags):
        return dict(record, status="unmapped-output", error=", ".join(set(tags) - LEGACY))
    if current and tags:
        return dict(record, status="unmapped-output", error=", ".join(tags))
    if load:
        return dict(record, **load)
    if current and (counts["transform"] != len(names) or len(set(names)) != len(names)):
        return dict(record, status="unmapped-sites", error="missing or duplicate transform name")
    return dict(record, status="program" if names or counts["context"] else "header")


def clean(text, root):
    return text.replace(str(root) + "/", "").replace(str(root.parent) + "/", "")[:550]


def response_term(text):
    # One complete expression only. Discarding an unmatched quote or an
    # unrelated log line could turn a failed invocation into a pass.
    end = 0
    for token in TOKEN.finditer(text):
        if text[end:token.start()].strip() or token[0].startswith(";"):
            raise ValueError("noise in compiler response")
        end = token.end()
    if text[end:].strip():
        raise ValueError("unparsed text after compiler response")
    try:
        [result] = trees(text)
    except IndexError as exc:
        raise ValueError("unbalanced compiler response") from exc
    if not isinstance(result, list) or not result:
        raise ValueError("missing compiler response")
    return result


def result(path, root, runner, current, timeout, *, frozen=False, original=None):
    response = Path(str(path) + ".status").read_text()
    match = re.fullmatch(r'\(emitted (\d+) (\d+) \(\)\)', response)
    if match and path.is_file():
        row = inspect_program(path, runner, current, timeout)
        row.update(rules=int(match[1]), frames=int(match[2]))
        if (current and row["status"] in LOADED
                and row["rules"] + row["frames"] != row["counts"].get("transform", 0)):
            row.update(status="unmapped-sites", error="compiler site count differs from emitted transforms")
        return row
    if path.exists() or match:
        return dict(status="partial", error="compiler status and program disagree")
    try:
        term = response_term(response)
    except ValueError:
        return dict(status="unknown", error=clean(response, root))
    if original is not None and term == response_term(original):
        return dict(status="open", error=clean(response, root))
    if term[0] == "Compiled":
        return dict(status="partial", error=clean(response, root))
    # Only archived emitters are allowed to speak the historical protocol.
    historical = term[0] == "gslt:refused" and (not current or frozen)
    if len(term) != 3 or (term[0] != "gslt:invalid" and not historical):
        return dict(status="unknown", error=clean(response, root))
    if not isinstance(term[1], str) or not term[1].startswith('"'):
        return dict(status="unknown", error=clean(response, root))
    reason = json.loads(term[1])
    if not reason.strip():
        return dict(status="unknown", error=clean(response, root))
    if reason in ("the module does not parse", "a module that does not parse"):
        category = "parse"
    elif "no entry" in reason or reason == "a theory applied to another number of arguments than it takes":
        category = "selector"
    elif "import of a module" in reason or reason == "no module file":
        category = "import"
    else:
        category = "refused" if historical else "invalid"
    return dict(status=category, reason=reason, error=clean(response.partition(term[1])[2].strip(), root))


def batch(work, version, cases, seconds, retry, frozen=False):
    root, emitter = work / "authored", work / version
    [binary] = [f for f in (emitter / "runtime").iterdir() if not f.name.endswith(".proc-scope")]
    runner = work / "unified/tcalc_main"
    collected, missing = {}, []
    with tempfile.TemporaryDirectory(dir=work / "runs") as folder:
        paths = {c: Path(folder) / f"{i}.tcalc" for i, c in enumerate(cases)}
        script = DRIVER + "\n".join(emit(c, root, paths[c]) for c in cases)
        started = time.monotonic()
        try:
            process = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "--no-results",
                                      "-e", script], cwd=emitter, capture_output=True, timeout=seconds)
            fault = dict(status="host-error" if process.returncode else
                         "noise" if process.stderr or process.stdout else "silent",
                         code=process.returncode, error=clean((process.stderr or process.stdout).decode(
                             errors="replace"), root) or "no compiler result")
        except subprocess.TimeoutExpired:
            fault = dict(status="timeout", seconds=seconds)
        elapsed = round(time.monotonic() - started, 3)
        for case, path in paths.items():
            if fault["status"] == "silent" and Path(str(path) + ".status").exists():
                try:
                    row = result(path, root, runner, version == "current", min(30, seconds),
                                 frozen=frozen, original=request(case, root))
                except (OSError, ValueError, UnicodeError) as exc:
                    row = dict(status="unknown", error=clean(str(exc), root))
            else:
                row = fault.copy()
            if retry and row["status"] in ("timeout", "host-error", "unknown", "load-timeout"):
                missing.append(case)
            else:
                collected[case] = dict(row, batch_seconds=elapsed, batch_size=len(cases))
    for c in missing:
        row = batch(work, version, [c], retry, 0, frozen)[c]
        collected[c] = dict(row, retry=True)
    return collected


def line(f, row):
    print(json.dumps(row, ensure_ascii=False, separators=(",", ":")), file=f, flush=True)


def outputs(work, cases, versions, jobs, timeout, retry, stream, cached=None, frozen=False):
    grouped = defaultdict(list)
    for case in cases:
        grouped[case.file].append(case)
    # Share the grammar cache only between selections of one source.
    # A missing answer is always retried in its own process.
    large = sorted(grouped, key=lambda p: -(work / "authored" / p).stat().st_size)
    worklist = [grouped[path][i:i + 12] for path in large for i in range(0, len(grouped[path]), 12)]

    def compare_group(group):
        columns = {v: batch(work, v, group, timeout, retry, frozen) for v in versions}
        return [{**(cached[c.key] if cached else {}), "key": c.key,
                 **{v: rows[c] for v, rows in columns.items()}} for c in group]

    with ThreadPoolExecutor(jobs) as pool:
        pending = {pool.submit(compare_group, group): group for group in worklist}
        done = 0
        for future in as_completed(pending):
            for row in future.result():
                if frozen:
                    fields = ("status", "sha256", "reason", "error", "rules", "frames")
                    row["frozen_drift"] = any(row["initial"].get(k) != row["current"].get(k) for k in fields)
                line(stream, row)
                done += 1
            if done // 50 > (done - len(pending[future])) // 50 or done == len(cases):
                mode = "paired" if cached or len(versions) > 1 else "uncompared"
                print(f"{done}/{len(cases)} {mode} selections", flush=True)


CATALOG = '''
!(import! &self "lib/tcalc_gslt_transform.metta")
!(import! &self fs)
(= (coverage:theories LNil) ())
(= (coverage:theories (LCons $decl $more))
 (let* (($name (gslt:token (gslt:child $decl 0)))
        ($arity (if (== (gslt:label $decl) "MClosed") 0 (gslt:length (gslt:items (gslt:child $decl 1)))))
        ($rest (coverage:theories $more)))
   (cons-atom ($name $arity) $rest)))
(= (coverage:builders LNil) ())
(= (coverage:builders (LCons (ModuleTheoryV1 $n $ps $_) $rest))
 (cons-atom ($n (gslt:length $ps)) (coverage:builders $rest)))
(= (coverage:core-file $id $path $why)
 (let* (($reader (langdef:load-baked-parser "module-core-reader"))
        ($value (module:read-file $reader $path $path))
        ($_ (langdef:close-parser $reader)))
   (case $value
     (((ModuleValueV1 $_1 $_2 $_3 $defs $entries $_4 $_5)
       (println! (coverage $id (if (== $entries LNil) "BuilderNoEntry" "BuilderEntry")
                           (coverage:builders $defs))))
      ($bad (println! (coverage $id rejected $why)))))))
(= (coverage:catalog $id $path)
 (case (gslt:grammar-cached "ModuleFile" parser "the module grammar does not parse")
   (((Cached $syn $parser)
     (case (gslt:page-tree $parser $path)
       (((Ok $tree)
         (let* (($theories (coverage:theories (gslt:items (gslt:child $tree 2))))
                ($entry (case (gslt:module-entries $tree) (((Ok $e $f) (gslt:label $e)) ($_ unreadable)))))
           (println! (coverage $id $entry $theories))))
        ((gslt:portable-document $file $document)
         (case (module:core $document "core")
           (((LanguageDefV2 $_name $_types $_terms $_laws $_rules) (println! (coverage $id "PortableCore" ())))
            ($_other (println! (coverage $id "PortableData" ()))))))
        ((gslt:bad $why $where) (coverage:core-file $id $path $why))
        ($_ (println! (coverage $id unknown))))))
    ($_ (println! (coverage $id unknown))))))
'''


def catalog_entries(text, length):
    entries = {}
    for raw in text.splitlines():
        term = response_term(raw)
        if (len(term) != 4 or term[0] != "coverage" or not isinstance(term[1], str)
                or not term[1].isdecimal()):
            raise ValueError("unexpected module catalog reply")
        index, kind, body = int(term[1]), term[2], term[3]
        if index >= length or index in entries:
            raise ValueError("unmatched or repeated module")
        if kind == "rejected" and isinstance(body, str) and body.startswith('"'):
            entries[index] = (kind, [])
        elif kind in ('"MChosen"', '"MEntry"', '"MNoEntry"', '"PortableCore"', '"PortableData"',
                     '"BuilderNoEntry"', '"BuilderEntry"') and isinstance(body, list):
            declarations = []
            for item in body:
                if (not isinstance(item, list) or len(item) != 2 or not isinstance(item[0], str)
                        or not item[0].startswith('"') or not isinstance(item[1], str)
                        or not item[1].isdecimal()):
                    raise ValueError("malformed declaration catalog")
                declarations.append((json.loads(item[0]), int(item[1])))
            entries[index] = (json.loads(kind), declarations)
        else:
            raise ValueError("unknown module selection")
    return entries


def catalog(work, modules, seconds, *, frozen=False):
    """Check lexical discovery against the same module grammar as the current compiler."""
    emitter = work / "current"
    [binary] = [f for f in (emitter / "runtime").iterdir() if not f.name.endswith(".proc-scope")]

    def read(group):
        code = CATALOG + "\n".join(f'!(coverage:catalog {i} {q(str(work / "authored" / m["file"]))})'
                                   for i, m in enumerate(group))
        error = "unknown"
        try:
            p = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "--no-results",
                                "-e", code], cwd=emitter, capture_output=True, timeout=seconds)
            if p.returncode or p.stderr:
                entries, error = {}, "host-error" if p.returncode else "noise"
            else:
                entries, error = catalog_entries(p.stdout.decode(), len(group)), "silent"
        except subprocess.TimeoutExpired:
            entries, error = {}, "timeout"
        except ValueError:
            entries, error = {}, "unknown"
        for i, m in enumerate(group):
            if i not in entries and len(group) > 1 and error == "timeout":
                yield from read([m])
                continue
            kind, decls = entries.get(i, (error, []))
            if kind in {"PortableCore", "PortableData"}:
                status = ("portable" if kind == "PortableCore" else "other-format") if (
                    m["default"] == "document" and not decls and not m["declarations"]) else "disagreement"
            elif kind not in {"MChosen", "MEntry", "MNoEntry", "BuilderEntry", "BuilderNoEntry"}:
                status = kind
            elif (kind in {"MNoEntry", "BuilderNoEntry"}) != (m["entry"] is None) or decls != m["declarations"]:
                status = "disagreement"
            else:
                status = "agrees"
            yield dict(file=m["file"], status=status, entry=kind, declarations=decls)

    pages = []
    for m in modules:
        if m["default"] == "document" and frozen:
            yield dict(file=m["file"], status="other-format")
        else:
            pages.append(m)
    for i in range(0, len(pages), 12):
        yield from read(pages[i:i + 12])


LOADED = {"header", "program"}
INCOMPLETE = {"timeout", "load-timeout", "host-error", "unknown", "missing", "silent", "noise", "partial", "open"}
DIAGNOSTICS = {"parse", "selector", "import", "invalid", "refused"}


def source_name(text):
    if text.startswith('"'):
        try:
            return json.loads(text)
        except ValueError:
            return text
    return text


def difference(old, new):
    """Report loss of earlier admissions, independently of any new admissions.

    An equation can be compiled into a normalizer, and multiple clauses
    can implement one declaration. If the names do not establish the
    correspondence we leave it unclassified for a semantic test.
    """
    before, after = old["status"], new["status"]
    if before in INCOMPLETE or after in INCOMPLETE:
        return "unknown", []
    if after not in LOADED | DIAGNOSTICS:
        return "invalid-output", []
    if before not in LOADED | DIAGNOSTICS:
        return "invalid-baseline", []
    if any(v["status"] == "program" and "names" not in v for v in (old, new)):
        return "unmapped", []
    if before not in LOADED:
        return {"program": "new-program", "header": "new-header"}.get(after, "not-loaded"), []
    if after not in LOADED:
        return "lost-load", []
    if before == "program" and after == "header":
        laws = [label for kind, label in old["names"] if kind == "equation"]
        counts = new.get("counts", {})
        if (laws and len(laws) == len(old["names"]) and not old.get("frames")
                and (counts.get("normal-cancel") or counts.get("normal-carrier"))):
            return "normalizer-only", ["equation " + source_name(name) for name in laws]
        return "emptied", []
    if before == "header":
        return ("header" if after == "header" else "new-program"), []
    names = {source_name(n) for kind, n in new["names"] if kind == "transform"}
    missing = {f"{kind} {source_name(label)}" for kind, label in old["names"]
               if source_name(label) not in names}
    if old.get("frames", 0) > new.get("frames", 0):
        missing.add(f"frame positions {old['frames']} -> {new.get('frames', 0)}")
    return "retained", sorted(missing)


@cache
def negative_fixtures():
    """Only explicit negative assertions, keyed by file and selection.

    A reason seen in one fixture says nothing about another selection.
    Matching an assertion explains the row without waiving a failure.
    """
    fixtures = ROOT / "tests/tcalc"
    expected = {(f"tests/tcalc/modules/{name}.module", "default", ""):
                ("direct_cases.py", reason, where) for name, (_, reason, where) in INVALID_CASES.items()}
    text = (fixtures / "rule_names.metta").read_text()
    aliases = dict(re.findall(r'^\(= \((names:[^ )]+)\) "([^"]+[.]module)"\)', text, re.M))
    for alias, selector, why in re.findall(
            r'^!\(println! \(names:invalid \((names:[^ )]+)\) "([^"]+)" "([^"]+)"', text, re.M):
        expected[aliases[alias], "named", selector] = ("rule_names.metta", why, None)
    for suite in ("absent_judgments", "purse_layers", "short_forms", "undeclared_names"):
        target = fixtures / f"{suite}.expected"
        pages = {suffix: dict(declarations((fixtures / f"{suite}{suffix}.module").read_text())[0])
                 for suffix in ("", "_in_words")}
        # This pair of pages shares the selectors TwoSorts and Several.
        # The test sends both pages through the same list of expected rows.
        calls = defaultdict(list)
        if suite == "undeclared_names":
            for page, selector in re.findall(r'^!\(names:classify \(names:(module|words)\) "([^"]+)"',
                                             (fixtures / f"{suite}.metta").read_text(), re.M):
                calls[selector].append(page)
        for selector, reason, where in re.findall(
                r'^\(invalid "([^"]+)" ("(?:[^"\\]|\\.)*") (.+)\)$', target.read_text(), re.M):
            suffixes = [suffix for suffix, declarations_ in pages.items() if selector in declarations_]
            if suite == "undeclared_names":
                module = calls[selector].pop(0)
                suffixes = [s for s in suffixes if s == ("_in_words" if module == "words" else "")]
            if len(suffixes) != 1:
                raise ValueError(f"{target.name} needs a unique source for {selector}")
            name = f"tests/tcalc/{suite}{suffixes[0]}.module"
            key = name, "named", selector
            if key in expected:
                raise ValueError(f"{target.name} repeats the invalid declaration {key}")
            expected[key] = (target.name, json.loads(reason), where)
    return expected


@cache
def supplemental_fixtures():
    """Keep declarations added after the archive separate from its controls."""
    expected = {}
    source = "tests/tcalc/judgment_parameters.module"
    target = (ROOT / source).with_suffix(".expected")
    for row in target.read_text().splitlines():
        term = response_term(row)
        if len(term) != 4 or term[0] != "invalid":
            raise ValueError(f"{target.name} contains an invalid control {row}")
        _, selected, reason, _ = term
        prefix = f"(invalid {selected} {reason} "
        key = source, "named", json.loads(selected)
        if key in expected or not row.startswith(prefix):
            raise ValueError(f"{target.name} contains a duplicate or malformed selector {row}")
        expected[key] = (target.name, json.loads(reason), row[len(prefix):-1])
    return expected


def control(case):
    key = case.file, case.kind, case.selector
    original = negative_fixtures().get(key)
    if original or case.file != "tests/tcalc/judgment_parameters.module":
        return original
    return supplemental_fixtures().get(key)


def keyed(path, key="key"):
    records = {}
    with path.open() as src:
        for i, text in enumerate(src, 1):
            item = json.loads(text)
            name = item[key]
            if name in records:
                raise ValueError(f"{path.name} has duplicate {key} {name} at row {i}")
            records[name] = item
    return records


def classify(case, record, parsed, baselines):
    new = record.get("current", {"status": "missing"})
    out = dict(key=case.key, file=case.file, kind=case.kind, selector=case.selector,
               catalog=parsed.get("status", "missing"), current=new["status"],
               transforms=new.get("counts", {}).get("transform", 0) if new["status"] in LOADED else 0,
               reason=new.get("reason", new.get("error", "")),
               control="", control_source="", missing="", blocking="")
    negative = control(case)
    if negative:
        reference, why, detail = negative
        out["control_source"] = reference
        if new.get("reason") == why and (detail is None or new.get("error") == detail + ")"):
            out["control"] = "expected-invalid"
        else:
            out["control"] = "control-difference"
    blocking = set()
    if record.get("frozen_drift"):
        blocking.add("frozen-drift")
    if out["catalog"] not in {"agrees", "portable", "other-format"}:
        blocking.add("catalog-" + out["catalog"])
    if out["catalog"] == "other-format":
        blocking.add("other-format")
    if out["control"]:
        blocking.add(out["control"])
    if new["status"] in DIAGNOSTICS | INCOMPLETE:
        blocking.add(new["status"])
    if not baselines:
        if new["status"] not in LOADED:
            blocking.add(new["status"])
        out.update(change="uncompared", blocking=" ".join(sorted(blocking)), missing="[]")
        return out
    missing = set()
    changes = set()
    for name in baselines:
        old = record.get(name, {"status": "missing"})
        status, absent = difference(old, new)
        # A previous failed candidate is an observation to repair. Historical
        # emitters remain the reference, so a repaired candidate can go green.
        if (name == "initial" and old["status"] != "missing" and new["status"] in LOADED
                and status in {"unknown", "invalid-baseline"}):
            status = "recovered"
        out[name], out[name + "_change"] = old["status"], status
        changes.add(status)
        if status in {"lost-load", "emptied", "normalizer-only", "unmapped", "unknown", "invalid-output",
                      "invalid-baseline"}:
            blocking.add(status)
        missing.update(absent)
    # The union of prior obligations is taken case by case. A newly
    # accepted input elsewhere cannot offset a lost input in this row.
    priority = ("lost-load", "emptied", "normalizer-only", "invalid-output", "unmapped", "unknown",
                "invalid-baseline", "retained", "header", "recovered", "new-program", "new-header", "not-loaded")
    out.update(change=next(k for k in priority if k in changes),
               blocking=" ".join(sorted(blocking)), missing=q(sorted(missing), ensure_ascii=False))
    return out


def totals(rows, baselines):
    return {"cases": len(rows), "blocking": sum(bool(r["blocking"]) for r in rows),
            "controls": Counter(r["control"] for r in rows if r["control"]),
            "label_diagnostics": sum(r["missing"] != "[]" for r in rows) if baselines else None,
            "catalog": Counter(r["catalog"] for r in rows),
            "change": Counter(r["change"] for r in rows),
            "current": Counter(r["current"] for r in rows),
            "transforms": sum(r["transforms"] for r in rows),
            **{name: {"status": Counter(r[name] for r in rows),
                      "change": Counter(r[name + "_change"] for r in rows)} for name in baselines}}


def report(folder, cases, baselines, source="initial.jsonl"):
    raw = keyed(folder / source)
    parsed = keyed(folder / "catalog.jsonl", "file")
    expected = {c.key for c in cases}
    if not cases or len(expected) != len(cases) or raw.keys() - expected:
        raise ValueError("empty, duplicate, or unexpected cases")
    rows = [classify(c, raw.get(c.key, {}), parsed.get(c.file, {}), baselines) for c in cases]
    with (folder / "comparison.tsv").open("w", newline="") as out:
        writer = csv.DictWriter(out, list(rows[0]), delimiter="\t")
        writer.writeheader()
        writer.writerows(rows)
    groups = {"all": rows}
    reasons = Counter((r["kind"], r["reason"]) for r in rows if r.get("switch_change") == "lost-load")
    with (folder / "losses.tsv").open("w", newline="") as out:
        writer = csv.writer(out, delimiter="\t")
        writer.writerow(["count", "kind", "first reported reason"])
        writer.writerows((n, k, why) for (k, why), n in reasons.most_common())
    with (folder / "label-diagnostics.tsv").open("w", newline="") as out:
        writer = csv.writer(out, delimiter="\t")
        writer.writerow(["key", "prior names or positions without direct correspondence"])
        writer.writerows((r["key"], r["missing"]) for r in rows if r["missing"] != "[]")
    for r in rows:
        project = "mettapedia" if r["file"].startswith("mettapedia/") else "cetta"
        groups.setdefault(project + "/" + r["kind"], []).append(r)
        if r["catalog"] == "agrees":
            groups.setdefault("parsed/" + r["kind"], []).append(r)
    summary = {k: totals(rs, baselines) for k, rs in groups.items()}
    (folder / "summary.json").write_text(q(summary, sort_keys=True, indent=2) + "\n")
    print(q(summary["all"], sort_keys=True))
    return 1 if summary["all"]["blocking"] else 0


def archive(target, base, paths):
    with tarfile.open(target, "x:gz", compresslevel=5) as tar:
        for path in sorted(paths):
            if path.is_file():
                tar.add(path, arcname=str(path.relative_to(base)), recursive=False)


def extract(archive_path, destination):
    with tarfile.open(archive_path) as source:
        source.extractall(destination, filter="data")


def freeze_inputs(work, mettapedia):
    authored = work / "authored"
    for folder in dict.fromkeys((*SOURCES, *LIBRARIES)):
        if folder in LIBRARIES:
            origin = (mettapedia / ("metta/gslt" if folder in SOURCES else "lean/mettapedia/artifacts")
                      / folder.split("/")[-1])
        else:
            origin = ROOT / folder
        if not origin.is_dir():
            raise ValueError(f"missing authored source directory {folder}")
        for page in origin.rglob("*.module"):
            path = authored / folder / page.relative_to(origin)
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(page, path)


def freeze_compiler(work, version, revision):
    """Extract only the historical library and the grammar its reader consumes."""
    root = work / version
    grammar = root / GRAMMAR
    grammar.parent.mkdir(parents=True, exist_ok=True)
    if revision:
        with subprocess.Popen(["git", "archive", revision, "lib"], cwd=ROOT, stdout=subprocess.PIPE) as archive_:
            with tarfile.open(fileobj=archive_.stdout, mode="r|") as files:
                files.extractall(root, filter="data")
            if archive_.wait():
                raise RuntimeError(f"could not read {revision}")
        grammar.write_bytes(subprocess.check_output(["git", "show", f"{revision}:{GRAMMAR}"], cwd=ROOT))
    else:
        shutil.copytree(ROOT / "lib", root / "lib")
        shutil.copyfile(ROOT / GRAMMAR, grammar)


def pin_binary(work, host, runner, versions):
    if host.name.endswith(".proc-scope"):
        raise ValueError("use the compiler host itself")
    binary = work / "unified/runtime" / host.name
    binary.parent.mkdir(parents=True)
    shutil.copy2(host, binary)
    shutil.copy2(runner, work / "unified/tcalc_main")
    sidecar = Path(str(host) + ".proc-scope")
    if sidecar.exists():
        shutil.copy2(sidecar, binary.parent / sidecar.name)
    for version in versions:
        runtime = work / version / "runtime"
        runtime.mkdir()
        for f in binary.parent.iterdir():
            os.link(f, runtime / f.name)
        for f in (work / version / "lib").rglob("*"):
            if f.is_file():
                f.chmod(f.stat().st_mode & ~0o222)


def identity(work, versions):
    [host] = [p for p in (work / "unified/runtime").iterdir() if not p.name.endswith(".proc-scope")]
    root = work / "authored"
    sources = {f.relative_to(root).as_posix(): digest(f)
               for d in dict.fromkeys((*SOURCES, *LIBRARIES)) for f in (root / d).rglob("*.module")}
    return dict(host=digest(host), runner=digest(work / "unified/tcalc_main"),
                sources=hashlib.sha256(q(sources, sort_keys=True).encode()).hexdigest(),
                files=len(sources), libraries=list(LIBRARIES), profile=["--lang", "petta", "--profile", "extended"],
                emitters={v: dict(revision=BASELINES.get(v, "working-tree"),
                                  lib=manifest(work / v / "lib"), grammar=digest(work / v / GRAMMAR))
                          for v in versions})


def stored_cases(folder):
    return [Case(**{k: v for k, v in row.items() if k != "key"})
            for row in keyed(folder / "cases.jsonl").values()]


def execute(args, work):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    (work / "runs").mkdir()
    # A current-only archive can be replayed as a revision pair without
    # inventing historical results for sources that were never compared.
    baseline = json.loads((args.replay / "manifest.json").read_text()) if args.replay else None
    history = {} if args.current_only or (
        baseline and not args.recheck and set(baseline["emitters"]) == {"current"}) else BASELINES
    versions = [*history, "current"]
    if args.replay:
        extract(args.replay / "authored.tar.gz", work / "authored")
    else:
        freeze_inputs(work, args.mettapedia.resolve(strict=True))
    for role, revision in history.items():
        freeze_compiler(work, role, revision)
    if args.frozen:
        extract(args.replay / "initial-library.tar.gz", work / "current")
    else:
        freeze_compiler(work, "current", None)
    pin_binary(work, args.host.resolve(strict=True), args.runner.resolve(strict=True), versions)
    meta = identity(work, versions)
    modules, cases = inventory(work / "authored")
    if args.only:
        keep = re.compile(args.only)
        cases = [c for c in cases if keep.search(c.key)]
        modules = [m for m in modules if any(c.file == m["file"] for c in cases)]
    if not cases:
        raise ValueError("no selected compiler inputs")
    previous, cached = None, {}
    if args.replay:
        previous = keyed(args.replay / "initial.jsonl")
        original = {c.key: c for c in stored_cases(args.replay)}
        if not args.only and baseline.get("only"):
            cases = [c for c in cases if c.key in original]
            modules = [m for m in modules if any(c.file == m["file"] for c in cases)]
            args.only = baseline["only"]
        keys = ["sources", "libraries", "profile"]
        if not args.recheck:
            keys.extend(["host", "runner"])
        for key in keys:
            if baseline[key] != meta[key]:
                raise ValueError(f"the pinned {key} changed")
        for role in history:
            if role in baseline["emitters"] and baseline["emitters"][role] != meta["emitters"][role]:
                raise ValueError(f"the {role} baseline changed")
        if args.frozen and baseline["emitters"]["current"] != meta["emitters"]["current"]:
            raise ValueError("the archived working library changed")
        if any(original.get(c.key) != c for c in cases):
            raise ValueError("selection drift in replay")
        if not args.only and set(original) != {c.key for c in cases}:
            raise ValueError("missing authored selections in replay")
        for c in cases:
            row = previous.get(c.key, {})
            cached[c.key] = {**{k: row[k] for k in history if k in row},
                             "initial": row.get("current", {"status": "missing"})}
        if not args.recheck:
            versions = ["current"]
    meta.update(only=args.only, timeout=args.timeout, retry=args.retry, jobs=args.jobs, frozen=args.frozen,
                recheck=args.recheck, script=digest(Path(__file__)))
    (out / "manifest.json").write_text(q(meta, sort_keys=True, indent=2) + "\n")
    archive(out / "authored.tar.gz", work / "authored",
            (work / "authored").rglob("*.module"))
    archive(out / "initial-library.tar.gz", work / "current",
            [*(work / "current/lib").rglob("*"), work / "current" / GRAMMAR])
    with (out / "modules.jsonl").open("x") as stream:
        for mod in modules:
            line(stream, mod)
    with (out / "cases.jsonl").open("x") as stream:
        for c in cases:
            line(stream, dict(key=c.key, **asdict(c)))
    with (out / "catalog.jsonl").open("x") as stream:
        for entry in catalog(work, modules, args.timeout, frozen=args.frozen):
            line(stream, entry)
    with (out / "initial.jsonl").open("x") as stream:
        outputs(work, cases, versions, args.jobs, args.timeout, args.retry, stream, cached, args.frozen)
    return report(out, cases, [*history, *(["initial"] if previous is not None else [])])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path)
    parser.add_argument("runner", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path, help="new directory for the standalone evidence")
    parser.add_argument("--mettapedia", type=Path, help="MeTTapedia root containing metta and lean")
    parser.add_argument("--replay", type=Path, help="reuse exact authored inputs and prior loaded results")
    parser.add_argument("--current-only", action="store_true", help="inventory live inputs without a historical comparison")
    parser.add_argument("--frozen", action="store_true", help="use the replay archive's library too")
    parser.add_argument("--recheck", action="store_true", help="also rerun both historical emitters on this host")
    parser.add_argument("--only", help="regular expression on path#kind:selector")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--timeout", type=int, default=60, help="seconds per group")
    parser.add_argument("--retry", type=int, default=180, help="seconds per single retry, zero disables")
    args = parser.parse_args()
    if not args.replay and not args.mettapedia:
        parser.error("supply --mettapedia or --replay")
    if args.current_only and args.replay:
        parser.error("--current-only takes live sources, not a replay archive")
    if (args.frozen or args.recheck) and not args.replay:
        parser.error("--frozen and --recheck require --replay")
    if args.jobs <= 0 or args.timeout <= 0 or args.retry < 0:
        parser.error("jobs and timeout must be positive, retry nonnegative")
    args.work.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=args.work.resolve(), prefix="compiler-coverage-") as work:
        return execute(args, Path(work))


if __name__ == "__main__":
    raise SystemExit(main())
