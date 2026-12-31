"""Ordinary Lean files with our kernel in the place of Lean's.

    check_frontend.py TOOLCHAIN

TOOLCHAIN is what `make lean-frontend` makes.
"""
import hashlib, os, pathlib, re, shutil, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
TOOLCHAIN = pathlib.Path(sys.argv[1]).resolve()
KERNEL = re.compile(r"kernel: asked (\d+), accepted (\d+), refused (\d+), undecided (\d+), unsafe or open (\d+), "
                    r"only this one refuses (\d+), only Lean's refuses (\d+)")
LIBRARY = re.compile(r"library checked (\d+), from the record (\d+), malformed (\d+)")


def run_with(variables, command, cwd):
    environment = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN", "CETTA_KERNEL"))}
    environment.update(variables, CETTA_KERNEL_REPORT="1", PATH=f"{TOOLCHAIN}/bin:{environment['PATH']}")
    done = subprocess.run([str(x) for x in command], cwd=cwd, env=environment, capture_output=True, text=True)
    return done.returncode, done.stdout + done.stderr


def run(command, cwd=HERE, **more):
    return run_with(dict(CETTA_KERNEL_REFEREE="1", CETTA_KERNEL_COMPARE="1", **more), command, cwd)


def counts(text):
    return [sum(int(m[i]) for m in KERNEL.findall(text)) for i in range(7)]


def library(text):
    return [sum(int(m[i]) for m in LIBRARY.findall(text)) for i in range(3)]


def expect(name, holds, text):
    if not holds:
        sys.exit(f"FAIL {name}\n{text}")


tests = 0
for name in ("Accepted", "Closed", "Hidden"):
    status, text = run([TOOLCHAIN / "bin/lean", f"{name}.lean"])
    asked, accepted, refused, undecided, _, ours, stock = counts(text)
    expect(name, status == 0 and asked == accepted > 0 and not (refused or undecided or ours or stock), text)
    tests += 1

# The front end reports the refusal where the declaration stands, and nothing rests on it.
status, text = run([TOOLCHAIN / "bin/lean", "Wrong.lean"])
asked, accepted, refused, undecided, _, ours, stock = counts(text)
expect("Wrong", status == 1 and "Wrong.lean:10:" in text and "Wrong.lean:9:" not in text and refused == 1 and
       not (undecided or ours or stock), text)
tests += 1

# A name can have another meaning on another branch, or none at all. The kernel mixes up none of them.
for name, wrong in (("Branches", 1), ("Again", 2)):
    status, text = run([TOOLCHAIN / "bin/lean", f"{name}.lean"])
    asked, accepted, refused, undecided, _, ours, stock = counts(text)
    expect(name, status == 0 and refused == wrong and not (undecided or ours or stock), text)
    tests += 1

# Lean's own kernel answers for what proves nothing. The count does not depend on the order.
status, text = run([TOOLCHAIN / "bin/lean", "Unsafe.lean"])
asked, accepted, refused, undecided, unsafe, ours, stock = counts(text)
expect("Unsafe", status == 0 and unsafe == 2 and asked == accepted > 0 and not (refused or undecided or ours or stock), text)
tests += 1

# What cannot be formed is an error, and neither kernel is asked for a verdict on it.
status, text = run([TOOLCHAIN / "bin/lean", "Malformed.lean"])
asked, accepted, refused, undecided, unsafe, ours, stock = counts(text)
expect("Malformed", status == 1 and "Malformed.lean:2:" in text and "non positive" in text and library(text)[2] == 1 and
       asked == accepted > 0 and not (unsafe or refused or undecided or ours or stock), text)
tests += 1

# Our kernel has no limit where Lean's own one gives up. To give up is no refusal, and so they do not disagree.
status, text = run([TOOLCHAIN / "bin/lean", "Limits.lean"])
asked, accepted, refused, undecided, _, ours, stock = counts(text)
expect("Limits", status == 1 and "Limits.lean:15:" in text and refused == 1 and "gave up 0" not in text and
       not (undecided or ours or stock), text)
tests += 1

# Lake calls the program for each file of a project. What our kernel was asked shows that it was ours.
with tempfile.TemporaryDirectory() as folder:
    project, documents = pathlib.Path(folder) / "project", pathlib.Path(folder) / "documents"
    shutil.copytree(HERE / "project", project)
    documents.mkdir()
    status, text = run([TOOLCHAIN / "bin/lake", "build"], cwd=project, CETTA_KERNEL_DOCUMENTS=str(documents))
    built = project / ".lake/build/lib/lean/Project"
    expect("project", status == 0 and (built / "Tactic.olean").exists() and (built / "Use.olean").exists() and
           any('"both"' in d.read_text() for d in documents.iterdir()), text)
    use = project / "Project/Use.lean"
    use.write_text(use.read_text().replace("a + 1 ≤ b :=", "a + 2 ≤ b :="))
    status, text = run([TOOLCHAIN / "bin/lake", "build"], cwd=project)
    expect("project with a wrong theorem", status != 0 and "Use.lean" in text, text)
    tests += 2

# A library can hold a proof that no kernel has seen. Lean trusts what a file imports. Our kernel checks what is used,
# and so it refuses the theorem that rests on that proof. The one that does not is accepted.
with tempfile.TemporaryDirectory() as folder:
    project = pathlib.Path(folder) / "forged"
    shutil.copytree(HERE / "forged", project)
    status, text = run([TOOLCHAIN / "bin/lake", "build"], cwd=project)
    built = project / ".lake/build/lib/lean/Forged"
    expect("forged", status != 0 and re.search(r"Use\.lean:3:.*refused.*in forged", text) and
           all((built / f"{name}.olean").exists() for name in ("Library", "Honest", "Meaning", "Wish")) and
           not (built / "Use.olean").exists(), text)
    tests += 1

# The same library as a `module`. The parts that a file sees only claim its theorems, as axioms, and the proofs stand
# in the private part. Lake names the parts that a file may see, and Lean is content with these. Our kernel needs the
# proof.
with tempfile.TemporaryDirectory() as folder:
    project = pathlib.Path(folder) / "forged"
    shutil.copytree(HERE / "forged", project)
    provider, user, objects = project / "Forged/Library.lean", project / "Forged/Use.lean", project / ".lake/build"
    source = provider.read_text()
    unchecked = source[source.index("  match "):source.index("smuggle forged")]
    provider.write_text(source.replace(unchecked, "  addDecl decl\n\n").replace(
        "import Lean\n", "module\n\npublic meta import Lean\nset_option debug.skipKernelTC true\n"))
    user.write_text("module\n\n" + user.read_text())
    status, text = run([TOOLCHAIN / "bin/lake", "build", "Forged.Use"], cwd=project)
    expect("forged module", status != 0 and re.search(r"Use\.lean:5:.*refused.*in forged", text), text)
    setup, = objects.rglob("Use.setup.json")
    (objects / "lib/lean/Forged/Library.olean.private").unlink()
    status, text = run([TOOLCHAIN / "bin/lean", "--setup", setup, "Forged/Use.lean"], cwd=project,
                       LEAN_PATH=str(objects / "lib/lean"))
    expect("missing private part", status == 1 and "the private part of Forged.Library is missing" in text, text)
    tests += 1

# Two modules that do not see each other can have a constant of one name, and a file can use theorems about both.
with tempfile.TemporaryDirectory() as folder:
    for name, variables in (("compared", {"CETTA_KERNEL_COMPARE": "1"}), ("recorded", {"CETTA_KERNEL_RECORD": f"{folder}/record"})):
        project = pathlib.Path(folder) / name
        shutil.copytree(HERE / "twice", project)
        status, text = run_with({"CETTA_KERNEL_REFEREE": "1", **variables}, [TOOLCHAIN / "bin/lake", "build"], project)
        asked, accepted, refused, undecided, _, ours, stock = counts(text)
        expect("twice", status == 0 and asked == accepted > 0 and not (refused or undecided or ours or stock), text)
        tests += 1

# What was accepted once is on record by its content, and is not checked again.
with tempfile.TemporaryDirectory() as folder:
    project, record = pathlib.Path(folder) / "forged", pathlib.Path(folder) / "record"
    shutil.copytree(HERE / "forged", project)
    source = project / "Forged/Library.lean"
    DIGEST = 32

    def library_with(old, new):
        assert old in source.read_text()
        source.write_text(source.read_text().replace(old, new))
        build()

    def build(**variables):
        status, text = run_with({"CETTA_KERNEL_RECORD": "", **variables}, [TOOLCHAIN / "bin/lake", "build", "Forged.Library"], project)
        expect("library", status == 0, text)

    def file(name):
        status, text = run_with({"CETTA_KERNEL_RECORD": str(record)}, [TOOLCHAIN / "bin/lake", "env", "lean", f"Forged/{name}.lean"], project)
        return status, *library(text)[:2], text

    build()
    status, checked, recalled, text = file("Honest")
    expect("first use", status == 0 and checked > 0 and recalled == 0, text)
    table, = record.iterdir()
    before = table.read_bytes()
    status, checked, recalled, text = file("Honest")
    expect("second use", status == 0 and checked == 0 and recalled > 0 and table.read_bytes() == before, text)
    for _ in range(2):
        status, checked, recalled, text = file("Use")
        expect("a refusal is no entry", status == 1 and "refused" in text and "in forged" in text, text)
    tests += 1

    # A damaged entry matches nothing, and a table without an empty place is no endless loop.
    for damage in (bytes(b ^ 1 if b else 0 for b in before), b"\xff" * len(before)):
        table.write_bytes(damage)
        status, checked, recalled, text = file("Honest")
        expect("damaged record", status == 0 and checked > 0 and recalled == 0, text)
        status, checked, recalled, text = file("Honest")
        expect("record after the damage", status == 0 and checked == 0 and recalled > 0, text)
    tests += 1

    # A table that is half full makes room, and what it had stays.
    table.write_bytes(before)
    entries = [before[i:i + DIGEST] for i in range(0, len(before), DIGEST)]
    others = [hashlib.sha256(str(i).encode()).digest() for i in range(len(entries) * 5 // 8)]
    for digest in others:
        place = int.from_bytes(digest[:8], "little") % len(entries)
        while any(entries[place]):
            place = (place + 1) % len(entries)
        entries[place] = digest
    table.write_bytes(b"".join(entries))
    status, checked, recalled, text = file("Meaning")
    expect("full record", status == 0 and checked > 0 and table.stat().st_size == 2 * len(before) and
           all(d in table.read_bytes() for d in others[::999]), text)
    status, checked, recalled, text = file("Honest")
    expect("wider record", status == 0 and checked == 0 and recalled > 0, text)
    tests += 1

    # The words of a statement are the same, but a definition in it has changed. That is another statement.
    status, checked, recalled, text = file("Meaning")
    expect("on record", status == 0 and checked == 0 and recalled > 0, text)
    library_with("def two : Nat := 2\ntheorem meant : two = 1 + 1 := rfl", "def two : Nat := 3\nsmuggle meant : two = 1 + 1")
    status, checked, recalled, text = file("Meaning")
    expect("changed definition", status == 1 and "refused" in text and "in meant" in text, text)
    tests += 1

    # What rests on an axiom of its own holds with this axiom only. The next library claims the same without one.
    status, checked, recalled, text = file("Wish")
    expect("own axiom", status == 0, text)
    library_with("axiom wish : 1 = 2\ntheorem wished : 1 = 2 := wish", "smuggle wished : 1 = 2")
    status, checked, recalled, text = file("Wish")
    expect("axiom gone", status == 1 and "refused" in text and "in wished" in text, text)
    tests += 1

    # This rests on some thousand facts of Lean's own library, and on all three axioms. The kernel forgets terms meanwhile.
    (project / "Forged/Text.lean").write_text("theorem text (l : List Char) : (String.ofList l).toList = l := by simp\n")
    status, checked, recalled, text = file("Text")
    expect("much to check", status == 0 and checked > 1000, text)
    status, checked, recalled, text = file("Text")
    expect("much on record", status == 0 and checked == 0 and recalled > 0, text)
    tests += 1

    # What the kernel accepts in a file is on record for the files that use it.
    library_with("smuggle forged : False\n", "")
    shutil.rmtree(record)
    source.write_text(source.read_text() + "\ntheorem deep (a b : Nat) : a + b = b + a := by omega\n")
    build(CETTA_KERNEL_RECORD=str(record))
    (project / "Forged/Deep.lean").write_text("import Forged.Library\ntheorem from_deep : 2 + 3 = 3 + 2 := deep 2 3\n")
    status, checked, recalled, text = file("Deep")
    expect("each declaration once", status == 0 and checked == 0 and recalled > 0, text)
    tests += 1

print(f"PASS: {tests} tests of Lean's front end with our kernel")
