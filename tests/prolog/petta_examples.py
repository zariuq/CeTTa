"""Compare both PeTTa providers on every entry, including indirect imports."""

import argparse
from collections import Counter
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import petta_corpus_manifest as corpus

# The pinned translator widens these equation heads. CeTTa checks the
# written arity before a maker may run (tests/petta/returned_arrows.metta).
# Check the precise boundary on both routes and keep it out of PASS.
SURPLUS = {
    "partial_builtin_arity.metta": ("div10", 0, 1),
    "partialdef.metta": ("mp", 0, 2),
    "typed_extra_arguments.metta": ("pu", 1, 2),
}
TRACE = "[swipl] "


def split_trace(run):
    calls, messages = Counter(), []
    for line in run.stderr.splitlines(keepends=True):
        if line.startswith(TRACE):
            calls[line[len(TRACE):].rstrip("\n")] += 1
        else:
            messages.append(line)
    return run._replace(stderr="".join(messages)), calls


def observe(name, run, start, end):
    text = corpus.semantic_stdout(run.stdout)
    if name == "test_datetime.metta" and run.exit == 0:
        # Three independent readings, printed as epoch time, UTC time
        # and UTC plus one hour. All other dates have fixed inputs.
        lines = text.splitlines(keepends=True)
        for i, offset in enumerate((0, 0, 3600), start=4):
            line = lines[i]
            if not line.startswith("(") or not line.endswith(")\n"):
                raise ValueError(f"bad clock result {line!r}")
            stamp = line[1:-2]
            if i == 4:
                instant = float(stamp)
            else:
                civil = datetime.strptime(stamp, "%Y-%m-%d %H:%M:%S")
                instant = civil.replace(tzinfo=timezone.utc).timestamp() - offset
            if not start - 1 <= instant <= end + 1:
                raise ValueError(f"clock result outside the run {line!r}")
            lines[i] = "(clock)\n"
        text = "".join(lines)
    return text


def outcome(entry, run, golden):
    name = entry["name"]
    if name in SURPLUS:
        head, defined, supplied = SURPLUS[name]
        expected = ("error: uncaught PeTTa error: (Error (domain_error "
                    f"(function_input_arities {head} ({defined})) {supplied}) none)\n")
        if (run.exit, run.stderr, run.stdout) == (2, expected, ""):
            return "SURPLUS"
        raise ValueError(f"expected source arity error, got {run.exit}, {run.stderr!r}")
    verdict = corpus.judge(entry, run, golden, entry["timeout"])
    if verdict.status not in {"PASS", "DIFF"}:
        raise ValueError(verdict.detail)
    return verdict.status


def compare(entry, check, args, work, inventory):
    name = entry["name"]
    path = corpus.golden_file(corpus.DEFAULT_GOLDEN_DIR, name)
    golden = path.read_text() if path.is_file() else None
    observations = []
    statuses = []
    problems = []
    for provider in ("foreign", "native"):
        source = work / provider
        start = time.time()
        run = corpus.run_example(
            "cetta", getattr(args, provider), source, name, entry["timeout"],
            fixture=corpus.CONTROLLED_CASES.get(name), overlay=check.overlays.get(name),
            scratch=work, clone_root=args.petta_dir, expected_prefix=golden,
            arguments=("--profile", "extended"))
        end = time.time()
        run, calls = split_trace(run)
        corpus.write_run_outputs(args.out / provider, name, run)
        if provider == "foreign":
            inventory[name] = calls
        elif calls:
            problems.append("native candidate emitted a foreign trace")
        try:
            statuses.append(outcome(entry, run, golden))
            output = observe(name, run, start, end)
            observations.append((run.exit, run.stderr, output))
        except (ValueError, IndexError) as error:
            problems.append(f"{provider} {error}")
    if problems:
        raise ValueError(" | ".join(problems))
    earlier, later = observations
    if statuses[0] != statuses[1] or earlier[:2] != later[:2]:
        raise ValueError("verdict, exit or diagnostics differ")
    if not corpus.stdout_observation_equal(
            earlier[2], later[2], entry.get("observation", corpus.STDOUT_EXACT_STREAM)):
        raise ValueError(corpus.first_difference(earlier[2], later[2]))
    return statuses[0]


def check_providers(args, work):
    # A second ordinary SWI-linked executable could agree on every
    # example. Observe the optional backend in each process explicitly.
    probe = work / "backend.metta"
    probe.write_text("!(import! &self lib_prolog)\n!(prolog:available?)\n")
    for binary, expected in ((args.native, "[False]"), (args.foreign, "[True]")):
        result = subprocess.run([binary, "--lang", "he", probe], text=True,
                                capture_output=True, timeout=30, check=True)
        if result.stdout.splitlines() != ["[()]", expected]:
            raise ValueError(f"{binary.name} expected {expected}, got {result.stdout!r}")

    rule = work / "replace.pl"
    rule.write_text("""replace_all(Input,Result) :- re_replace('a'/gi,"much",Input,Result).
replace_capture(Input,Result) :- re_replace('(a)(b)',"$2$1",Input,Result).
""")
    probe.write_text(f"""!(import! &self (library lib_import))
!(import_prolog_function re_replace)
!(import_prolog_functions_from_file "{rule.as_posix()}" (replace_all replace_capture))
!(println! (re_replace "é" "🙂" "éé"))
!(println! (re_replace "x" "z" "é"))
!(println! (replace_all "aA"))
!(println! (replace_capture "abc"))
""")
    for binary in (args.native, args.foreign):
        result = subprocess.run(
            [binary, "--lang", "petta", "--profile", "extended", "--no-results", probe],
            text=True, capture_output=True, timeout=30, check=True)
        if result.stdout != '"🙂é"\n"é"\n"muchmuch"\n"bac"\n':
            raise ValueError(f"{binary.name} regex replacement gave {result.stdout!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("native", "foreign", "petta-dir", "out"):
        parser.add_argument("--" + arg, required=True, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    base = args.petta_dir
    check = corpus.check_corpus(base, corpus.DEFAULT_MANIFEST, corpus.DEFAULT_OVERLAY_DIR,
                                corpus.DEFAULT_GOLDEN_DIR, True)
    revision = corpus.parse_base(check.manifest["base"])[1]
    if corpus.git_head(base)[1] != revision:
        raise SystemExit(f"expected PeTTa at {revision}")
    if check.problems or check.entry_problems:
        raise SystemExit(str(check.problems or check.entry_problems))
    args.out.mkdir(parents=True, exist_ok=True)
    os.environ["CETTA_PETTA_SEARCH_MACHINE"] = "1"
    inventory, counts = {}, Counter()
    with tempfile.TemporaryDirectory(dir=args.out) as temp:
        work = Path(temp)
        check_providers(args, work)
        for provider in ("foreign", "native"):
            corpus.copy_base(base, work / provider)
        for entry in check.manifest["entries"]:
            name = entry["name"]
            try:
                status = compare(entry, check, args, work, inventory)
            except ValueError as error:
                status = "FAIL"
                print(f"{name} {error}", flush=True)
            counts[status] += 1
            if status != "PASS" or inventory[name]:
                print(name, status, sum(inventory[name].values()), "SWI calls", flush=True)
    (args.out / "calls.json").write_text(json.dumps({
        "base": check.manifest["base"], "results": counts, "calls": inventory
    }, sort_keys=True, indent=2) + "\n")
    print(f"{sum(counts.values())} examples, {sum(map(bool, inventory.values()))} "
          f"using the SWI C interface, {dict(counts)}")
    for example, calls in {
        "list_shape_and_term_text": {"atom_to_term/3"},
        "prologimport": {"read_file_to_string/3", "re_replace/4", "myfunc/2", "myAdd/2"},
        "test_datetime": {"now/1", "format_date/3", "day_of_week/2"},
        "git_import2": {"faiss_create/2", "faiss_add/3", "faiss_search/4", "embed/3"},
    }.items():
        missing = calls.difference(inventory[example + ".metta"])
        if missing:
            raise SystemExit(f"{example} missing SWI calls {sorted(missing)}")
    if counts["FAIL"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
