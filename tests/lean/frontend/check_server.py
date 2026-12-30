"""Lean's language server with our kernel in the place of Lean's.

    check_server.py TOOLCHAIN

TOOLCHAIN is what `make lean-frontend` makes. An editor has one process for each open file, and this process judges all
the texts that the file has one after the other. A verdict has to belong to the present text, whatever a name meant in
an earlier one.

`Server` is the part of an editor that the test needs, and `judge` compares the errors of a text with the expected ones.
Other tests can import both.
"""
import json, os, pathlib, queue, shutil, subprocess, sys, tempfile, threading, time

HERE = pathlib.Path(__file__).resolve().parent


def environment(toolchain, variables):
    """What a program of the toolchain sees: these variables, and nothing of Lean or Lake from outside."""
    mine = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN", "CETTA_KERNEL"))}
    return {**mine, **{k: str(v) for k, v in variables.items()}, "PATH": f"{toolchain}/bin:{mine['PATH']}"}


class Server:
    """A language server and the files that are open in it.

        with Server(toolchain, folder, "lean", "--server", CETTA_KERNEL_RECORD="") as server:
            server.open("File.lean")                          # a file of the folder
            server.edit("File.lean", "old words", "new words")
            server.errors("File.lean")                        # of the present text, once it is processed
            server.ask("textDocument/hover", "File.lean", "words in the text")

    COMMAND is a program of the toolchain with its arguments, and VARIABLES go into its environment. PATIENCE is the
    time in seconds after which an answer counts as missing.
    """

    def __init__(self, toolchain, folder, *command, patience=600, **variables):
        toolchain = pathlib.Path(toolchain).resolve()
        self.folder, self.patience = pathlib.Path(folder), patience
        self.texts, self.versions, self.published = {}, {}, {}
        self.number, self.messages, self.said = 0, queue.Queue(), tempfile.TemporaryFile()
        self.process = subprocess.Popen([toolchain / "bin" / command[0], *command[1:]], cwd=folder,
                                        env=environment(toolchain, variables), stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, stderr=self.said)
        threading.Thread(target=self._read, daemon=True).start()
        self.request("initialize", {"capabilities": {}})
        self.notify("initialized", {})

    def __enter__(self):
        return self

    def __exit__(self, failure, *_):
        """Ends the server as an editor does. After a failure it is enough that it ends."""
        try:
            if not failure:
                self.request("shutdown", None)
                self.notify("exit", None)
            self.process.stdin.close()
            status = self.process.wait(60)
        except (OSError, subprocess.TimeoutExpired):
            self.process.kill()
            status = self.process.wait()
        if status and not failure:
            sys.exit(f"FAIL the server ended with status {status}\n{self.errors_of_the_program()}")

    def errors_of_the_program(self):
        self.said.seek(0)
        return self.said.read().decode(errors="replace")

    def _write(self, **message):
        body = json.dumps({"jsonrpc": "2.0", **message}).encode()
        self.process.stdin.write(b"Content-Length: %d\r\n\r\n%s" % (len(body), body))
        self.process.stdin.flush()

    def _read(self):
        out = self.process.stdout
        while line := out.readline():
            length = 0
            while line.strip():
                name, _, value = line.partition(b":")
                if name.lower() == b"content-length":
                    length = int(value)
                line = out.readline()
            self.messages.put(json.loads(out.read(length)))
        self.messages.put(None)

    def notify(self, method, params):
        self._write(method=method, params=params)

    def request(self, method, params):
        """The answer of the server, with a `result` or an `error`."""
        self.number += 1
        end = time.monotonic() + self.patience
        try:
            self._write(id=self.number, method=method, params=params)
            while (m := self.messages.get(timeout=max(0, end - time.monotonic()))) is not None:
                if m.get("method") == "textDocument/publishDiagnostics":
                    self.published[m["params"]["uri"]] = m["params"]
                elif "method" in m and "id" in m:
                    self._write(id=m["id"], result=None)  # the server asks the editor for something
                elif m.get("id") == self.number:
                    return m
        except queue.Empty:
            sys.exit(f"FAIL no answer to {method} in {self.patience} s\n{self.errors_of_the_program()}")
        except OSError:
            pass
        sys.exit(f"FAIL the server has ended at {method}\n{self.errors_of_the_program()}")

    def uri(self, name):
        return (self.folder / name).as_uri()

    def open(self, name):
        self.texts[name] = (self.folder / name).read_text()
        self.versions[name] = self.versions.get(name, 0) + 1
        self.notify("textDocument/didOpen", {"textDocument": {
            "uri": self.uri(name), "languageId": "lean4", "version": self.versions[name], "text": self.texts[name]}})

    def close(self, name):
        self.notify("textDocument/didClose", {"textDocument": {"uri": self.uri(name)}})

    def place(self, name, words):
        """Where these words begin and end. They stand in the text once."""
        text = self.texts[name]
        assert text.count(words) == 1, f"{text.count(words)} times in {name}: {words}"
        places = []
        for at in (text.index(words), text.index(words) + len(words)):
            lines = text[:at].split("\n")
            places.append({"line": len(lines) - 1, "character": len(lines[-1].encode("utf-16-le")) // 2})
        return {"start": places[0], "end": places[1]}

    def edit(self, name, old, new):
        """Other words in one place of the text."""
        where = self.place(name, old)
        self.texts[name] = self.texts[name].replace(old, new)
        self.versions[name] += 1
        self.notify("textDocument/didChange", {"textDocument": {"uri": self.uri(name), "version": self.versions[name]},
                                               "contentChanges": [{"range": where, "text": new}]})

    def ask(self, method, name, words, **more):
        """A question about the place where these words begin: a hover, a goal."""
        where = {"textDocument": {"uri": self.uri(name)}, "position": self.place(name, words)["start"]}
        return self.request(method, {**where, **more}).get("result")

    def diagnostics(self, name):
        """All that the server says about the present text."""
        uri, version = self.uri(name), self.versions[name]
        answer = self.request("textDocument/waitForDiagnostics", {"uri": uri, "version": version})
        published = self.published.get(uri, {})
        if "result" not in answer or published.get("version") != version:
            sys.exit(f"FAIL no diagnostics of the present text of {name}\n{answer}\n{published}\n"
                     f"{self.errors_of_the_program()}")
        return published["diagnostics"]

    def errors(self, name):
        """The declarations of the present text that have an error, with the messages."""
        commands = ("def ", "theorem ", "axiom ", "inductive ", "init_quot", "claim ", "several ")
        lines, found = [line.removeprefix("public ") for line in self.texts[name].split("\n")], {}
        for d in self.diagnostics(name):
            at = d["range"]["start"]["line"]
            while at and not lines[at].startswith(commands):
                at -= 1
            if d.get("severity") == 1:
                found.setdefault(" ".join(lines[at].split()[:2][-1:]), []).append(d["message"])
        return found


cases = 0


def expect(case, holds, what):
    global cases
    if not holds:
        sys.exit(f"FAIL {case}\n{what}")
    cases += 1


def judge(case, server, name, *wrong, because=""):
    """Exactly these declarations of the present text have an error, and the message says why."""
    errors = server.errors(name)
    expect(case, set(errors) == set(wrong) and all(because in "\n".join(messages) for messages in errors.values()),
           f"errors expected in {', '.join(wrong) or 'nothing'}, and this came:\n"
           f"{json.dumps(errors, indent=2, ensure_ascii=False)}\nfor the text\n{server.texts[name]}")


# The elaborator does not compute what `decide +kernel` claims. So the kernel alone decides on these theorems.
TEXT = """\
def rate : Nat := 1

inductive Kind | first | second
def number : Kind → Nat | .first => 10 | .second => 20

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x * rate + total xs

theorem append (xs ys : List Nat) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [List.cons_append, total, ih]
    omega

theorem rate_one : rate = 1 := by decide +kernel
theorem rate_two : rate = 2 := by decide +kernel
theorem total_five : total [2, 3] = 5 := by decide +kernel
theorem total_ten : total [2, 3] = 10 := by decide +kernel
theorem first_ten : number .first = 10 := by decide +kernel
theorem first_twenty : number .first = 20 := by decide +kernel
theorem later (xs : List Nat) : total (xs ++ []) = total xs := by rw [append]; rfl
"""
RATE = {1: "def rate : Nat := 1\n", 2: "def rate : Nat := 2\n"}
NUMBER = {10: ".first => 10 | .second => 20", 20: ".first => 20 | .second => 10"}
WRONG = {1: ["rate_two", "total_ten"], 2: ["rate_one", "total_five"], 10: ["first_twenty"], 20: ["first_ten"]}
AT_ONCE = "-Dserver.reportDelayMs=0"  # otherwise the server waits a moment before it reports


def edits(toolchain, folder, record):
    """One file with many texts."""
    name = "Edits.lean"
    (folder / name).write_text(TEXT)
    with Server(toolchain, folder, "lean", "--server", AT_ONCE, CETTA_KERNEL_RECORD=record) as server:
        def step(case, old, new, *wrong):
            server.edit(name, old, new)
            judge(case, server, name, *wrong)

        server.open(name)
        judge("first text", server, name, *WRONG[1], *WRONG[10])

        # What does not depend on the change keeps its verdict.
        step("another proof", "    omega\n", "    simp only [Nat.add_assoc]\n", *WRONG[1], *WRONG[10])
        step("wrong proof", "    simp only [Nat.add_assoc]\n", "    rfl\n", "append", *WRONG[1], *WRONG[10])
        step("right proof", "    rfl\n", "    omega\n", *WRONG[1], *WRONG[10])
        more = "\n-- a line\ntheorem more : rate + rate = 2 := rfl\n"
        step("more lines", RATE[1], RATE[1] + more, *WRONG[1], *WRONG[10])
        step("fewer lines", more, "", *WRONG[1], *WRONG[10])
        step("syntax error", "theorem rate_one : rate", "theorem rate_one ( rate", "rate_one", *WRONG[1], *WRONG[10])
        step("syntax repaired", "theorem rate_one ( rate", "theorem rate_one : rate", *WRONG[1], *WRONG[10])

        # Two definitions, each with two values in turn. Nothing is to be left of an earlier value.
        for i in range(10):
            step(f"round {i}, rate 2", RATE[1], RATE[2], *WRONG[2], *WRONG[10])
            step(f"round {i}, first 20", NUMBER[10], NUMBER[20], *WRONG[2], *WRONG[20])
            step(f"round {i}, rate 1", RATE[2], RATE[1], *WRONG[1], *WRONG[20])
            step(f"round {i}, first 10", NUMBER[20], NUMBER[10], *WRONG[1], *WRONG[10])

        # The name is something else than a definition for a while.
        step("a theorem of that name", RATE[1], "theorem rate : 1 = 1 := rfl\n",
             "total", "append", "rate_one", "rate_two", "total_five", "total_ten", "later", *WRONG[10])
        step("a definition again", "theorem rate : 1 = 1 := rfl\n", RATE[1], *WRONG[1], *WRONG[10])

        # Edits that come before the server is done with the one before.
        value = 1
        for pause in (0, 0.01, 0.05, 0.2):
            for _ in range(11):
                server.edit(name, RATE[value], RATE[3 - value])
                value = 3 - value
                time.sleep(pause)
            judge(f"quick edits, {pause} s apart", server, name, *WRONG[value], *WRONG[10])

        hover = server.ask("textDocument/hover", name, "total xs + total ys")
        expect("hover", hover and "total : List Nat → Nat" in hover["contents"]["value"], hover)
        goal = server.ask("$/lean/plainGoal", name, "omega")
        expect("goal", goal and "total (xs ++ ys) = total xs + total ys" in goal["rendered"], goal)


# It adds up 2 ^ N numbers, and the elaborator leaves that to the kernel.
BUSY = """\
/- . -/
def busy : Nat → Nat → Nat
  | 0, k => k % 2
  | n + 1, k => busy n (2 * k) + busy n (2 * k + 1)

theorem claim : busy 1 1 = 1 := by decide +kernel
theorem other : 2 + 2 = 4 := by decide +kernel
"""


def abandoned(toolchain, folder, record):
    """When the text of a check is gone, the check is given up, and nobody waits for it."""
    name, small, endless = "Busy.lean", "busy 1 1 = 1", "busy 40 1 = 549755813888"
    (folder / name).write_text(BUSY)
    with Server(toolchain, folder, "lean", "--server", AT_ONCE, patience=60, CETTA_KERNEL_RECORD=record) as server:
        server.open(name)
        judge("small check", server, name)
        server.edit(name, small, endless)
        time.sleep(2)  # the kernel is at work now
        for _ in range(10):  # each of these texts asks it again
            server.edit(name, "/- .", "/- ..")
            time.sleep(0.1)
        hover = server.ask("textDocument/hover", name, "busy : Nat")
        expect("hover during a check", hover and "busy : Nat → Nat → Nat" in hover["contents"]["value"], hover)
        server.edit(name, endless, small)
        judge("after an endless check", server, name)
        # That a check was given up says nothing about its claim.
        for claim, wrong in (("busy 12 1 = 2048", []), ("busy 12 1 = 2049", ["claim"])):
            for pause in (0.01, 0.03, 0.1, 0.3):
                server.edit(name, small, claim)
                time.sleep(pause)
                server.edit(name, claim, small)
            server.edit(name, small, claim)
            judge(f"{claim}, given up before", server, name, *wrong)
            server.edit(name, claim, small)


# Lean's own library begins like this. The kernel knows `Eq` and `Quot` by their names, and here they stand in the file.
OWN = """\
prelude

universe u

axiom Fact : Prop
axiom fact : Fact
theorem above : Fact := fact

inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a

init_quot

theorem below : Fact := above
theorem same {α : Sort u} (r : α → α → Prop) (a : α) : Eq (Quot.mk r a) (Quot.mk r a) := Eq.refl (Quot.mk r a)
theorem unlike {α : Sort u} (r : α → α → Prop) (a b : α) : Eq (Quot.mk r a) (Quot.mk r b) :=
  Eq.refl (Quot.mk r a)
"""


def own_names(toolchain, folder, record):
    """A file that defines what the kernel knows by name. In each text these are other constants."""
    name = "Own.lean"
    (folder / name).write_text(OWN)
    with Server(toolchain, folder, "lean", "--server", AT_ONCE, CETTA_KERNEL_RECORD=record) as server:
        server.open(name)
        judge("own names", server, name, "unlike")
        for i in range(1, 5):
            server.edit(name, "universe u\n", "-- a line\nuniverse u\n")
            judge(f"own names, {i} lines more", server, name, "unlike")


# `copy` says what the file below proves itself, and so it is on record. Its own proof is wrong. It is accepted as long
# as the kernel relies on the record, and refused as soon as a kernel without a record has to be asked.
COPY = """\
import Forged.Library
open Lean Elab Command

smuggle copy : 1 + 1 = 2

/-- Declares many constants, and the kernel is asked about each of them. -/
elab "several " count:num : command => liftTermElabM do
  for i in [0:count.getNat] do
    let decl := .defnDecl { name := .num `several i, levelParams := [], type := mkConst ``Nat, value := mkConst `a
                            hints := .abbrev, safety := .safe }
    match (← getEnv).addDeclCore 0 0 decl none with
    | .ok env => setEnv env
    | .error _ => throwError "refused"
"""
MANY = """\
import Forged.Copy

theorem proved : 1 + 1 = 2 := rfl
def a : Nat := 1
axiom hope : a = 2
theorem hoped : a = 2 := hope
theorem also_hoped : a = 2 := hoped
theorem left_open : a + 0 = a := by sorry
theorem also_open : a + 0 = a := left_open
several 5000
theorem last : a = 2 ∧ a + 0 = a ∧ 1 + 1 = 2 := ⟨also_hoped, also_open, copy⟩
theorem seven : a = 7 := by decide +kernel
"""


def many_meanings(toolchain, folder, record):
    """A session forgets what it knows when too much of it is outdated. That happens while `several` is at work. What
    stands above is looked up on the record then. What rests on an axiom or on `sorry` is not there, and it is checked
    again."""
    project, name = folder / "many", "Forged/Many.lean"
    shutil.copytree(HERE / "forged", project)
    (project / "Forged/Copy.lean").write_text(COPY)
    (project / name).write_text(MANY)
    with Server(toolchain, project, "lake", "serve", "--", AT_ONCE, CETTA_KERNEL_RECORD=record) as server:
        server.open(name)
        judge("many meanings", server, name, "seven")
        for old, new in ((1, 3), (3, 7), (7, 1)):
            server.edit(name, f"def a : Nat := {old}", f"def a : Nat := {new}")
            judge(f"many meanings, a = {new}", server, name, *([] if new == 7 else ["seven"]))


def entries(record):
    """The table of the record, and what is in it."""
    tables = list(record.glob("*"))
    expect("a record", len(tables) == 1, f"{record} has {tables}")
    table = tables[0]
    data = table.read_bytes()
    return table, {data[i:i + 32] for i in range(0, len(data), 32) if any(data[i:i + 32])}


def replaced_table(toolchain, folder, record):
    """While a server lives, another program finds the table of the record half full and puts a wider one in its place.
    What the server accepts from then on has to stand in that one."""
    name, record = "Table.lean", folder / "replaced"
    (folder / name).write_text("theorem sum : 1 + 1 = 2 := rfl\n")
    with Server(toolchain, folder, "lean", "--server", AT_ONCE, CETTA_KERNEL_RECORD=record) as server:
        server.open(name)
        judge("first table", server, name)
        table, before = entries(record)
        wider = [bytes(32)] * (table.stat().st_size // 16)
        for digest in before:
            place = int.from_bytes(digest[:8], "little") % len(wider)
            while any(wider[place]):
                place = (place + 1) % len(wider)
            wider[place] = digest
        beside = folder / "beside"
        beside.write_bytes(b"".join(wider))
        beside.rename(table)
        server.edit(name, "1 + 1 = 2", "17 + 4 = 21")
        judge("wider table", server, name)
        _, after = entries(record)
        expect("accepted, and in the wider table", before < after, f"{len(before)} entries before, {len(after)} after")


def files(toolchain, folder, record):
    """Three files at once, each with a process of its own. One of them is a `module` and rests on constants that it
    does not see."""
    for name in ("Accepted", "Hidden", "Wrong"):
        shutil.copy(HERE / f"{name}.lean", folder)
    with Server(toolchain, folder, "lean", "--server", AT_ONCE, CETTA_KERNEL_RECORD=record) as server:
        for name in ("Accepted", "Hidden", "Wrong"):
            server.open(f"{name}.lean")
        judge("Accepted", server, "Accepted.lean")
        judge("Hidden", server, "Hidden.lean")
        judge("Wrong", server, "Wrong.lean", "wrong", because="(kernel)")


def projects(toolchain, folder, record):
    """A project with a tactic of its own, and a definition that changes in an imported file. The file that imports it
    is opened anew then. In the other project a library holds a proof that no kernel has seen."""
    project, forged = folder / "project", folder / "forged"
    shutil.copytree(HERE / "project", project)
    shutil.copytree(HERE / "forged", forged)
    (project / "Project/Uses.lean").write_text("import Project.Values\n"
                                               "theorem one : value = 1 := by decide +kernel\n"
                                               "theorem two : value = 2 := by decide +kernel\n")
    with Server(toolchain, project, "lake", "serve", "--", AT_ONCE, CETTA_KERNEL_RECORD=record) as server:
        server.open("Project/Use.lean")
        judge("own tactic", server, "Project/Use.lean")
        server.edit("Project/Use.lean", "a + 1 ≤ b :=", "a + 2 ≤ b :=")
        judge("own tactic, wrong theorem", server, "Project/Use.lean", "both")
        for value, wrong in ((1, "two"), (2, "one"), (1, "two")):
            (project / "Project/Values.lean").write_text(f"def value : Nat := {value}\n")
            server.open("Project/Uses.lean")
            judge(f"imported value {value}", server, "Project/Uses.lean", wrong)
            server.close("Project/Uses.lean")
    with Server(toolchain, forged, "lake", "serve", "--", AT_ONCE, CETTA_KERNEL_RECORD=record) as server:
        server.open("Forged/Honest.lean")
        judge("honest", server, "Forged/Honest.lean")
        # Lean's own kernel accepts this one. So it is really ours that is asked here.
        server.open("Forged/Use.lean")
        judge("forged", server, "Forged/Use.lean", "from_forged", because="in forged")


def cached_project(toolchain, folder, record):
    """Lake can keep the object files in its cache. In the project stand only their names then. A `module` rests on
    parts of them that Lake does not hand out."""
    project = folder / "cached"
    shutil.copytree(HERE / "twice", project)
    variables = {"LAKE_ARTIFACT_CACHE": "true", "LAKE_CACHE_DIR": folder / "lake", "CETTA_KERNEL_RECORD": record}
    done = subprocess.run([f"{toolchain}/bin/lake", "build", "Twice.First"], cwd=project, text=True,
                          env=environment(toolchain, variables), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    expect("build into the cache", done.returncode == 0, done.stdout)
    shutil.rmtree(project / ".lake/build")
    with Server(toolchain, project, "lake", "serve", "--", AT_ONCE, **variables) as server:
        server.open("Twice/First.lean")
        judge("from the cache", server, "Twice/First.lean")
        left = list((project / ".lake/build").rglob("*.olean*"))
        expect("object files in the cache only", not left, left)

        # The parts that a file sees only say what the theorems of a module claim. The proofs are in the private one.
        name = "Twice/Lost.lean"
        (project / name).write_text("module\n\nimport Twice.One\n\npublic def lost : Nat := 0\n")
        server.open(name)
        judge("nothing used of the library", server, name)
        for part in (folder / "lake/artifacts").glob("*.olean.private"):
            part.unlink()
        server.edit(name, "def lost : Nat := 0", "theorem lost : ∃ n : Nat, n = 1 := ⟨helper, helper_eq⟩")
        judge("the proofs are gone", server, name, "lost", because="the private part of Twice.One is missing")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        folder = pathlib.Path(folder)
        for run in (edits, abandoned, own_names, replaced_table, files, projects, cached_project, many_meanings):
            run(sys.argv[1], folder, folder / "record")
        for run in (edits, abandoned, own_names):
            run(sys.argv[1], folder, "")  # without a record
    print(f"PASS: {cases} cases of Lean's language server with our kernel")
