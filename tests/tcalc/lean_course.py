"""Read the Lean curriculum in source order, naming otherwise anonymous declarations."""

from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from guest_derivations import forms


HERE = Path(__file__).parent.resolve()
DECLARATION = re.compile(r"^(def|theorem|inductive|structure|class|example|instance)\s+")
BLOCK = {"inductive", "structure", "class"}


@dataclass(frozen=True)
class Entry:
    name: str
    kind: str
    number: int


def inventory(path):
    body, entries = [], []
    namespace = None
    for line_number, line in enumerate(path.read_text().splitlines(), 1):
        if line == "import Lean":
            continue  # Already imported by the stock expression exporter.
        if line.startswith("namespace "):
            if namespace is not None:
                raise ValueError(f"{path.name} requires nested namespace support")
            namespace = line.split()[1]
        found = DECLARATION.match(line)
        if found:
            assert namespace
            kind = found[1]
            if kind in {"instance", "example"}:
                name = f"lesson{line_number}"
                command = "theorem" if kind == "example" else kind
                line = f"{command} {name} " + line[found.end() :]
            else:
                name = line[found.end() :].split()[0]
            entries.append(Entry(namespace + "." + name, kind, line_number))
        body.append(line)
    if not entries:
        raise ValueError(f"no declarations read in {path.name}")
    return "\n".join(body), entries


def source(path):
    body, entries = inventory(path)
    lines = [
        (HERE / "lean_terms.lean").read_text(),
        "#eval TransformReadback.KernelSource.before [" + ", ".join("`" + e.name for e in entries) + "]",
        body,
    ]
    for entry in entries:
        ref = "`" + entry.name
        call = "block " + ref if entry.kind in BLOCK else f"emit {ref} false"
        lines.append("#eval TransformReadback.KernelSource." + call)
    return "\n".join(lines) + "\n", entries


def exported(lines, entries):
    [host] = [json.loads(line[5:]) for line in lines if line.startswith("HOST ")]
    packet = [json.loads(line.split(" ", 1)[1]) for line in lines if line.startswith(("BLOCK ", "DECL "))]
    assert [item["label"] for item in packet] == [e.name for e in entries]
    return host, packet


def chapter_files(course, chapters):
    """Keep the caller's order when several chapters share the same prelude."""
    paths = sorted(course.glob("[01][0-9]_*.lean"))
    assert [p.name[:2] for p in paths] == [f"{i:02}" for i in range(1, 17)]
    if not chapters:
        return paths
    by_number = {p.name[:2]: p for p in paths}
    return [by_number[n] for n in dict.fromkeys(chapters)]


class Checker:
    """Pass source declarations in dependency order to the computed checker."""

    def __init__(self, binary, modules, work, lean, build):
        # The file client is a PeTTa command. Compile the theory in the
        # requested dialect and give that exact program to the client.
        self.binary = Path(os.environ["CETTA_ENGINE"]) if binary.name == "he_engine.py" else binary
        self.work = work
        self.root = HERE.parents[1]
        self.program = work / "lean.tcalc"
        prefix = Path(subprocess.check_output([lean, "--print-prefix"], cwd=build, text=True).strip())
        self.tools = prefix / "bin"
        self.env = dict(os.environ, LEAN_PATH=str(work), LEAN_SYSROOT=str(prefix),
                        PATH=str(self.tools) + os.pathsep + os.environ["PATH"])
        compiler = self.root / "lib/tcalc_gslt_computed.metta"
        signatures = self.root / "lib/gslt/interpretation/checker_signatures.metta"
        registry = self.root / "lib/gslt/interpretation/checker_registry.metta"
        layer = self.root / "lib/lean_session.module"
        signature = self.program.with_suffix(".tcalc.signature")
        driver = work / "compile-logic.metta"
        module = modules / "LeanComputation.module"
        driver.write_text(f'''!(import! &self {json.dumps(str(compiler))})
!(import! &self {json.dumps(str(signatures))})
!(import! &self {json.dumps(str(registry))})
!(import! &self fs)
!(case (signature:compile {json.dumps(str(module))} "Kernel" (Session {json.dumps(str(layer))} "Answers"))
   (((Typed $text $ports)
      (let* ((() (fs:write {json.dumps(str(signature))} $ports))
             (() (fs:write {json.dumps(str(self.program))} $text))) (compiled)))
    ($other $other)))
''')
        made = subprocess.run([binary, driver], cwd=self.root, capture_output=True, text=True)
        (work / "compilation.log").write_text(made.stdout + made.stderr)
        if (made.returncode or "(compiled)" not in made.stdout.splitlines() or
                not all(path.is_file() and path.stat().st_size for path in (self.program, signature))):
            raise ValueError(f"could not compile Kernel/Answers: {made.stdout[-300:]} {made.stderr[-200:]}")

        # Build the grammar once, next to the program. Each check starts
        # a fresh session and uses the same Transform reader for its input.
        reader = self.program.with_suffix(".reader")
        subprocess.run(["make", "-s", "-f", "mk/proof_checkers.mk", f"BIN={self.binary}",
                        f"PROOF_CHECKER_DIR={work}", reader], cwd=self.root, check=True)

    def inventory(self, label, text, roots):
        """Only the untouched stock source goes to Lean. The export is an input to CeTTa."""
        (self.work / (label + ".lean")).write_text(text)
        build = subprocess.run([self.tools / "lean", "-o", label + ".olean", label + ".lean"],
                               cwd=self.work, env=self.env, text=True, capture_output=True)
        if build.returncode:
            raise ValueError((build.stdout + build.stderr)[-1600:])
        raw = subprocess.check_output([self.tools / "leanexport", label, "--", *roots],
                                      cwd=self.work, env=self.env)
        self.file = self.work / (label + ".ndjson")
        self.file.write_bytes(raw)
        self.lines = raw.splitlines(keepends=True)
        self.check(self.file, "Stated")
        return build.stdout.splitlines()

    def check(self, path, expected, *, allowance=None):
        opts = ["--budget", str(allowance)] if allowance is not None else []
        proc = subprocess.run([self.binary, "--no-results", "--lang", "petta",
                               "tools/check_lean_export.metta", "--reader", "transform", *opts, self.program, path],
                              text=True, cwd=self.root, capture_output=True)
        result = forms(proc.stdout)
        if len(result) != 1 or result[0][0] != "Checked":
            raise ValueError((path.name, proc.returncode, proc.stdout[-600:], proc.stderr[-600:]))
        [(tag, verdict, asked, computed, axioms, aside)] = result
        assert proc.returncode == {"Stated": 0, "Invalid": 1, "Undecided": 2}[expected] and verdict[0] == expected, (
            path.name, expected, proc.returncode, verdict, proc.stderr[-200:])
        if expected == "Stated":
            assert int(asked[1]) and aside == ("aside", ()), result
        return verdict

    def roots(self):
        names = {0: ""}
        for i, line in enumerate(self.lines):
            row = json.loads(line)
            if "in" in row:
                part = row.get("str") or row["num"]
                prefix = names[part["pre"]]
                names[row["in"]] = (prefix + "." if prefix else "") + str(part.get("str", part.get("i")))
            for kind in ("def", "thm", "opaque", "inductive", "quot"):
                if kind in row:
                    record = row[kind]
                    if kind == "inductive":
                        for entry in record["types"]:
                            yield names[entry["name"]], i, kind
                    elif kind == "quot":
                        yield "Quot", i, kind
                    else:
                        yield names[record["name"]], i, kind

    def check_inventory(self, declarations, blocks):
        """Keep each original type, value, dependency and publication as a separate test."""
        locations = {n: (i, kind) for n, i, kind in self.roots()}
        assert not set(declarations + blocks).difference(locations), (declarations, blocks, locations.keys())
        wrong = next(json.loads(l)["ie"] for l in self.lines if json.loads(l).get("sort") == 0)
        for label in [*blocks, *declarations]:
            i, kind = locations[label]
            prefix = b"".join(self.lines[:i])
            last = self.lines[i]
            path = self.work / (label + ".ndjson")
            path.write_bytes(prefix + last)
            accepted = self.check(path, "Stated")
            path.write_bytes(prefix + last + last)
            duplicate = self.check(path, "Invalid")
            assert duplicate[1] == accepted[1], (label, accepted, duplicate)
            if label in declarations:
                row = json.loads(last)
                assert row[kind]["type"] != wrong
                row[kind]["type"] = wrong
                path.write_bytes(prefix + json.dumps(row).encode() + b"\n")
                changed = self.check(path, "Invalid")
                assert int(changed[1]) + 1 == int(accepted[1]), (label, accepted, changed)
                path.write_bytes(prefix + last)
                cut = self.check(path, "Undecided", allowance=1)
                assert "Limit" in repr(cut), cut
            print(label, kind, "accepted once, refused duplicate and checked declaration controls")

    def bad_values(self):
        """The same ill-typed terms that the source kernel is asked to reject."""
        sys.path.insert(0, str(HERE.parent / "lean"))
        import inductive_blocks as b
        from conversion_paths import equality, reflexive

        zero = b.numeral(0)
        true = b.const("Bool.true")
        args = (b.PROP, b.PROP, lambda p, q: p)
        for name, ty, value, theorem in [
            ("TypeMismatch", b.NAT, true, False),
            ("BadApplication", b.NAT, b.call(b.const("Nat.succ"), true), False),
            ("FailedReflexivity", equality(b.NAT, zero, b.numeral(1)), reflexive(b.NAT, zero), True),
            ("WrongConclusion", b.every(*args, body=lambda p, q, h: q), b.fun(*args, body=lambda p, q, h: h), True),
        ]:
            doc = b.Library().need("Eq", "Nat", "Bool")
            path = self.work / (name + ".ndjson")
            path.write_bytes(doc.encode())
            base = self.check(path, "Stated")
            (doc.theorem if theorem else doc.define)(name, ty, value)
            path.write_bytes(doc.encode())
            answer = self.check(path, "Invalid")
            assert answer[1] == base[1], (name, answer, base)

    def dependencies(self):
        """A missing record matters precisely when the receiver needs it."""
        locations = {n: i for n, i, _ in self.roots()}
        text = next(i for i, line in enumerate(self.lines) if json.loads(line).get("strVal") == "α and x₁")
        quotient = next(i for i, line in enumerate(self.lines) if "quot" in json.loads(line))
        name = next(i for i, line in enumerate(self.lines) if json.loads(line).get("str", {}).get("str") == "Quot")
        for root, omitted, reason in [
                ("SourceText", locations["String"], "Undeclared"),
                ("SourceText", locations["String.ofList"], "Undeclared"),
                ("SourceText", text, "Form"),
                ("IdentityAtNat", locations["id"], "Undeclared"),
                ("L07.addRec_zero", locations["L07.addRec"], "Undeclared"),
                ("Quot", locations["Eq"], "Undeclared"),
                ("Quot", name, "Form"),
                ("Quot", quotient, "MissingQuotient")]:
            end = locations[root]
            assert omitted < end
            file = self.work / f"{root}-omit-{omitted}.ndjson"
            file.write_bytes(b"".join(self.lines[:omitted] + self.lines[omitted + 1:end + 1]))
            verdict = self.check(file, "Invalid")
            why = verdict[3]
            assert (why[0] if isinstance(why, tuple) else why) == reason, (root, omitted, verdict)
        for family, root, needed in (("Nat", "L07.addRec", True), ("L07.Pair", "L07.Pair", False)):
            lines = self.lines[:locations[root] + 1]
            i = locations[family]
            record = json.loads(lines[i])
            assert record["inductive"]["recs"]
            record["inductive"]["recs"] = []
            lines[i] = json.dumps(record).encode() + b"\n"
            path = self.work / f"{root}-without-elimination.ndjson"
            path.write_bytes(b"".join(lines))
            verdict = self.check(path, "Invalid" if needed else "Stated")
            if needed:
                assert verdict[3][0] == "Undeclared", verdict
        print("Ten record omissions covering text, names, environments, equations, recursors and quotients")

    def chapters(self, course, selection):
        for path in chapter_files(course, selection):
            text, entries = source(path)
            outputs = self.inventory("Lesson" + path.name[:2], text, [e.name for e in entries])
            exported(outputs, entries)
            roots = {n for n, _, _ in self.roots()}
            assert all(e.name in roots for e in entries), (path, roots)
            print(path.name, len(entries), "source declarations")
