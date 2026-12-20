"""Record compiler-gate invocations without changing file or argument boundaries.

Records retain the original command, working directory, runtime environment,
input bytes and the library/presentation context. Replays reject stale context
instead of interpreting an old qualification against a different program.
File-data inputs are declared separately and remain opaque during code replay.
"""
from __future__ import annotations

from contextlib import ExitStack, contextmanager
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import uuid

from check_transform_swi_differential import read_forms, write_form

ROOT = Path(__file__).resolve().parents[2]
SCHEMA = "cetta-gslt-invocation-v1"
ENV_PREFIXES = ("CETTA_", "GSLT_", "PETTA_", "METTA_")
ENV_NAMES = ("LD_LIBRARY_PATH", "SWI_HOME_DIR")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def runtime_environment():
    return {k: v for k, v in os.environ.items()
            if k.startswith(ENV_PREFIXES) or k in ENV_NAMES}


@contextmanager
def _context_lock(root, *, exclusive=False):
    """Keep replay's temporary source neighbours out of other snapshots.

    The replay owns this lock through input restoration and temporary-file
    cleanup. Captures take the shared side while identifying the context;
    no authored path is excluded from that identity.
    """
    directory = Path(root) / "runtime"
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / "gslt-invocation-context.lock").open("a+b") as stream:
        fcntl.flock(stream, fcntl.LOCK_EX if exclusive else fcntl.LOCK_SH)
        try:
            yield
        finally:
            fcntl.flock(stream, fcntl.LOCK_UN)


def _context_identity(root):
    entries = []
    for directory in (root / "lib", root / "langdef"):
        if directory.exists():
            for path in sorted(directory.rglob("*")):
                if path.is_file():
                    entries.append((str(path.relative_to(root)), digest(path.read_bytes())))
    return dict(root=str(root), sha256=digest(json.dumps(entries).encode()), files=entries)


def context_identity(root=ROOT):
    """Pin the installed textual libraries and authored/generated presentations."""
    with _context_lock(root):
        return _context_identity(root)


def save_json(path, value):
    temporary = path.with_name(path.name + "." + uuid.uuid4().hex + ".pending")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    os.replace(temporary, path)


def literal_imports(path, root):
    """Possible authored file imports; dynamic import operands remain explicit."""
    todo = list(read_forms(path.read_text()))
    found, unresolved = [], []
    while todo:
        form = todo.pop()
        if not isinstance(form, list) or not form:
            continue
        if form[0] == "quote":
            continue
        if form[0] != "import!" or len(form) != 3:
            todo.extend(form)
            continue
        target = form[2]
        if isinstance(target, list):
            if target[:1] == ["native"]:
                continue
            if len(target) == 2 and target[0] == "library" and isinstance(target[1], str):
                target = target[1]
            else:
                unresolved.append(form)
                continue
        if not isinstance(target, str) or target.startswith("$"):
            unresolved.append(form)
            continue
        if target.startswith('"'):
            try:
                target = json.loads(target)
            except ValueError:
                unresolved.append(form)
                continue
        elif target.startswith("r#") and '"' in target:
            opening = target.index('"')
            target = target[opening + 1:-(opening)]
        candidates = [path.parent / target, root / target,
                      root / "lib/petta" / target, root / "lib" / target]
        paths = []
        for candidate in candidates:
            for name in (candidate, Path(str(candidate) + ".metta")):
                if name.is_file():
                    paths.append(name.resolve())
        if not paths:
            unresolved.append(form)
        for imported in paths:
            found.append(imported)
            variant = root / "lib/petta" / imported.name
            if imported.parent == root / "lib" and variant.is_file():
                found.append(variant.resolve())
    return found, unresolved


def make_record(directory, command, arguments, *, root=ROOT, data_inputs=(), data_arguments=()):
    data_inputs = list(data_inputs)
    data_arguments = list(dict.fromkeys(data_arguments))
    if any(type(index) is not int or index < 0 or index >= len(arguments) for index in data_arguments):
        raise ValueError("data argument index is outside the original runtime arguments")
    opaque_arguments = set(data_arguments)
    positioned_paths = {Path(arguments[index]).resolve() for index in data_arguments}
    opaque_paths = {Path(path).resolve() for path in data_inputs} - positioned_paths
    explicit_separator = "--" in arguments
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    blobs = directory / "inputs"
    blobs.mkdir(exist_ok=True)
    sources, dependencies, unresolved, seen = [], [], [], set()

    def capture(path):
        logical = path.absolute()
        path = path.resolve()
        content = path.read_bytes()
        sha = digest(content)
        blob = blobs / sha
        if not blob.exists():
            temporary = blobs / (sha + "." + uuid.uuid4().hex)
            temporary.write_bytes(content)
            os.replace(temporary, blob)
        return dict(path=str(path), logical_path=str(logical), sha256=sha,
                    blob=str(blob.relative_to(directory)))

    filename_after_separator = False
    for index, argument in enumerate(arguments):
        if index in opaque_arguments:
            continue
        if filename_after_separator:
            if Path(argument).is_file():
                sources.append(dict(argument=index, **capture(Path(argument))))
            break
        if argument == "--":
            if sources:
                break
            filename_after_separator = True
            continue
        path = Path(argument)
        if not path.is_file():
            continue
        if not explicit_separator and path.resolve() in opaque_paths:
            continue
        sources.append(dict(argument=index, **capture(path)))
    todo = [Path(source["path"]) for source in sources]
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        try:
            imported, missing = literal_imports(path, root)
        except (UnicodeError, ValueError) as error:
            unresolved.append(dict(source=str(path), error=str(error)))
            continue
        unresolved.extend(dict(source=str(path), form=write_form(form)) for form in missing)
        for dependency in imported:
            if dependency not in seen:
                dependencies.append(capture(dependency))
                todo.append(dependency)
    environment = runtime_environment()
    data = []
    declared_data = [(argument, None) for argument in data_inputs]
    declared_data += [(arguments[index], index) for index in data_arguments]
    for argument, index in declared_data:
        logical = Path(argument).absolute()
        path = logical.resolve()
        if path.is_file():
            item = dict(kind="file", **capture(logical))
        elif not path.exists():
            item = dict(kind="absent", path=str(path), logical_path=str(logical))
        else:
            raise ValueError("declared data-file input is not a file: " + str(logical))
        if index is not None:
            item["argument"] = index
        data.append(item)
    artifacts = []
    for argument in [*command, *(environment[k] for k in ("CETTA_WRAPPED_BIN", "CETTA_BIN")
                                 if k in environment)]:
        # Launchers can name the runtime in an environment assignment, as
        # the sanitizer runner does with CETTA_WRAPPED_BIN.
        candidate = argument.partition("=")[2] if "=" in argument else argument
        found = candidate if Path(candidate).is_file() else shutil.which(candidate)
        if found and Path(found).is_file():
            path = Path(found).resolve()
            item = dict(path=str(path), sha256=digest(path.read_bytes()))
            if item not in artifacts:
                artifacts.append(item)
    record = dict(schema=SCHEMA, source_gate=os.environ.get("CETTA_GSLT_SOURCE_GATE"),
                  command=list(command), arguments=list(arguments),
                  cwd=os.getcwd(), environment=environment,
                  sources=sources, dependencies=dependencies, data_inputs=data,
                  data_arguments=data_arguments,
                  unresolved_imports=unresolved, artifacts=artifacts,
                  import_context=context_identity(root), started_ns=time.time_ns(),
                  process=dict(state="pending"))
    label = Path(sources[-1]["path"]).stem if sources else "invocation"
    path = directory / f"{label}.{uuid.uuid4().hex}.invocation.json"
    save_json(path, record)
    return path, record


def read_record(path):
    record = json.loads(Path(path).read_text())
    if record.get("schema") != SCHEMA:
        raise ValueError("unknown invocation schema")
    return record


def require_completed(record):
    """Unfinished programs and failed producer gates are not replay evidence."""
    if record["process"].get("state") != "exited" or record["process"].get("returncode") != 0:
        raise ValueError("source invocation did not complete successfully")
    if record.get("source_gate") and record.get("source_gate_status") != 0:
        raise ValueError("source gate did not complete successfully")


@contextmanager
def restored_inputs(path):
    """Restore only missing generated inputs, never replace a live source file."""
    path = Path(path).resolve()
    record = read_record(path)
    with _context_lock(Path(record["import_context"]["root"]), exclusive=True):
        with _restored_record_inputs(path, record) as restored:
            yield restored


def declared_inputs(record):
    """Each input a replay of RECORD reads, with the state it must find: its
    digest, or None where it must be absent."""
    return {source["path"]: None if source.get("kind") == "absent" else source["sha256"]
            for source in record["sources"] + record["dependencies"] + record.get("data_inputs", [])}


def replay_batches(paths):
    """PATHS, records, grouped for replays that run side by side: the records
    of a batch agree on the state of every input any of them declares, so
    what one's restoration writes is what each other one reads.  A record
    that cannot be read goes alone."""
    batches = []
    for path in paths:
        try:
            needs = declared_inputs(read_record(Path(path).resolve()))
        except (OSError, ValueError, KeyError):
            batches.append(dict(paths=[path], needs=None))
            continue
        for batch in batches:
            if batch["needs"] is not None and all(
                    batch["needs"].get(name, state) == state for name, state in needs.items()):
                break
        else:
            batch = dict(paths=[], needs={})
            batches.append(batch)
        batch["paths"].append(path)
        batch["needs"].update(needs)
    return [batch["paths"] for batch in batches]


@contextmanager
def restored_batch(paths):
    """Restore the missing generated inputs of several records at once, for
    replays that run side by side, under one hold of each context's lock.

    Yields each path's record, or the error that refused it, in order.  Every
    restored input stays until the batch ends.  The records must agree on
    their inputs (replay_batches).
    """
    paths = [Path(path).resolve() for path in paths]
    records = []
    for path in paths:
        try:
            records.append(read_record(path))
        except (OSError, ValueError) as error:
            records.append(error)
    roots = sorted({record["import_context"]["root"]
                    for record in records if isinstance(record, dict)})
    with ExitStack() as stack:
        for root in roots:
            stack.enter_context(_context_lock(Path(root), exclusive=True))
        identities = {root: _context_identity(Path(root)) for root in roots}
        restored = []
        for path, record in zip(paths, records):
            if not isinstance(record, dict):
                restored.append(record)
                continue
            try:
                restored.append(stack.enter_context(_restored_record_inputs(
                    path, record, identities[record["import_context"]["root"]])))
            except (OSError, ValueError) as error:
                restored.append(error)
        yield restored


@contextmanager
def _restored_record_inputs(path, record, current=None):
    context = record["import_context"]
    if record["unresolved_imports"]:
        raise ValueError("invocation has imports without captured resolution")
    if current is None:
        current = _context_identity(Path(context["root"]))
    if current["sha256"] != context["sha256"]:
        before, after = dict(context.get("files", [])), dict(current["files"])
        changed = sorted(path for path in before.keys() | after.keys()
                         if before.get(path) != after.get(path)) if before else []
        detail = ": " + ", ".join(changed[:5]) if changed else ""
        raise ValueError("recorded library/presentation context is stale" + detail)
    for artifact in record["artifacts"]:
        live = Path(artifact["path"])
        if not live.is_file() or digest(live.read_bytes()) != artifact["sha256"]:
            raise ValueError(f"recorded executable artifact is stale: {live}")
    made, directories = [], []
    try:
        for source in record["sources"] + record["dependencies"] + record.get("data_inputs", []):
            live = Path(source["path"])
            logical = Path(source.get("logical_path", source["path"]))
            if logical.resolve() != live:
                raise ValueError(f"recorded input resolution is stale: {logical}")
            if source.get("kind") == "absent":
                if live.exists() or live.is_symlink():
                    raise ValueError(f"recorded absent input is now present: {logical}")
                continue
            if live.exists():
                if not live.is_file() or digest(live.read_bytes()) != source["sha256"]:
                    raise ValueError(f"recorded input is stale: {live}")
                continue
            generated = Path(context["root"]) / "runtime"
            if not live.resolve().is_relative_to(generated.resolve()):
                raise ValueError(f"missing source outside generated output: {live}")
            data = (path.parent / source["blob"]).read_bytes()
            if digest(data) != source["sha256"]:
                raise ValueError("recorded input bytes fail their digest")
            missing = []
            parent = live.parent
            while not parent.exists():
                missing.append(parent)
                parent = parent.parent
            for parent in reversed(missing):
                parent.mkdir()
                directories.append(parent)
            with live.open("xb") as stream:
                stream.write(data)
            made.append((live, source["sha256"]))
        yield record
    finally:
        for live, sha in reversed(made):
            # A guest may have changed a file. Keep such output for inspection.
            if live.is_file() and digest(live.read_bytes()) == sha:
                live.unlink()
        for directory in reversed(directories):
            if directory.is_dir() and not any(directory.iterdir()):
                directory.rmdir()


def replay_environment(record):
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(ENV_PREFIXES) and k not in ENV_NAMES}
    env.update(record["environment"])
    return env


def main(arguments, *, data_inputs=(), data_arguments=()):
    if arguments[:1] == ["finish-gate"]:
        if len(arguments) != 4:
            raise SystemExit("usage: gslt_invocation.py finish-gate CORPUS GATE STATUS")
        status = int(arguments[3])
        for path in Path(arguments[1]).glob("*.invocation.json"):
            record = read_record(path)
            if record.get("source_gate") == arguments[2]:
                record["source_gate_status"] = status
                save_json(path, record)
        return 0
    if arguments[:1] == ["check-gate"]:
        if len(arguments) != 3:
            raise SystemExit("usage: gslt_invocation.py check-gate CORPUS GATE")
        records = [read_record(p) for p in Path(arguments[1]).glob("*.invocation.json")]
        selected = [r for r in records if r.get("source_gate") == arguments[2]]
        if not selected:
            raise SystemExit("source gate produced no invocation records: " + arguments[2])
        if any(r.get("source_gate_status") != 0 or
               r["process"].get("state") != "exited" or
               r["process"].get("returncode") != 0 for r in selected):
            raise SystemExit("source gate has unfinished or failed invocations: " + arguments[2])
        print(f"(GSLTRecordedGateV1 {arguments[2]} {len(selected)})")
        return 0
    if arguments[:1] != ["record"]:
        raise SystemExit("expected record, finish-gate or check-gate")
    arguments = arguments[1:]
    if len(arguments) < 3:
        raise SystemExit("usage: record_petta_direct_run.sh CORPUS COMMAND_ARGC COMMAND... ARGUMENTS...")
    try:
        count = int(arguments[1])
    except ValueError:
        raise SystemExit("COMMAND_ARGC must count the command's argv elements")
    if count < 1 or count > len(arguments) - 2:
        raise SystemExit("invalid command argument count")
    directory, command, args = arguments[0], arguments[2:2 + count], arguments[2 + count:]
    if not command:
        raise SystemExit("recording requires an executable command")
    path, record = make_record(directory, command, args, data_inputs=data_inputs,
                               data_arguments=data_arguments)
    try:
        run = subprocess.run(command + args)
    except OSError as error:
        record["process"] = dict(state="launch-failed", error=str(error))
        save_json(path, record)
        raise
    record["process"] = dict(state="exited", returncode=run.returncode)
    save_json(path, record)
    if run.returncode < 0:
        import signal
        signal.signal(-run.returncode, signal.SIG_DFL)
        os.kill(os.getpid(), -run.returncode)
    return run.returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
