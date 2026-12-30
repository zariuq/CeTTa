"""CeTTa's staged suite. Measure performance alone, then check correctness,
examples and comprehensive sweeps. Make still owns each gate's prerequisites
and assertions. The scheduler accounts for the parallelism of nested builds
and uses the measured costs of past runs to choose the next eligible gate.
"""

from __future__ import annotations

import collections
import concurrent.futures
import hashlib
import shlex
import json
import fcntl
import os
import re
import subprocess
import sys
import time
from pathlib import Path

from cetta_suite_schedule import (CORPUS_WORKERS, Job, cpu_jobs, memory_budget,
                                 ordered_jobs, schedule)

STAGES = ("asymptotic", "performance", "correctness", "examples", "comprehensive")
STAGE_TARGETS = {"test-all", "test-asymptotic", "test-performance", "test-examples", "test-comprehensive",
                 "test-qualify", "test-changed", "test-changed-plan"}
STAGE_VARIABLES = {stage: f"SUITE_{stage.upper()}_GATES" for stage in STAGES}
# In a build without Prime, a stage names a Prime gate prime-build/GATE: a
# pattern rule of the Makefile runs GATE in the build with Prime.
PRIME_BUILD = "prime-build/"
# Settings that name a build configuration.  A make that sets none of them, or
# only the configuration it already has, builds nothing new.
CONFIGURATION_SETTING = re.compile(
    r"^(BUILD|ENABLE_[A-Z0-9_]+|SANITIZERS|CETTA_TEST_ISOLATED|CETTA_PROVENANCE_ASSERT|"
    r"RHOCOST_COMMIT_AUDIT|TERM_UNIVERSE_COLLECTION_CHECKS|CETTA_INTERACTION_COMMIT_CHECKED|"
    r"CETTA_PROC_FORK_SPAWN|CETTA_PGO|CETTA_PGO_RUN|SQLITE_PROVIDER|PYTHON_CONFIG)=")
SAME_CONFIGURATION = {"BUILD=$(BUILD_CANON)", "BUILD=$(BUILD)"}


def gate_environment(stage):
    """The environment of the makes the suite runs: the stage named, test
    executables named by their configuration, as the prebuild makes them, and
    make's own flags without a job count or job server, which each make gets
    anew; settings given to the make that started the suite stay."""
    environment = dict(os.environ, CETTA_SUITE_STAGE=stage, CETTA_TEST_ISOLATED="1")
    flags = environment.get("MAKEFLAGS", "")
    if flags:
        head, separator, settings = flags.partition(" -- ")
        words = [word for word in head.split()
                 if not word.startswith(("-j", "--jobserver", "--jobs"))]
        if words and not words[0].startswith("-") and "=" not in words[0]:
            # single-letter flags first, as make writes them ("ks")
            words[0] = words[0].replace("j", "")
            if not words[0]:
                words = words[1:]
        environment["MAKEFLAGS"] = " ".join(words) + (separator + settings if separator else "")
    environment.pop("MAKELEVEL", None)
    return environment


def make_database(root, settings=(), stage="correctness", *, environment=None):
    """Prerequisites, recipes, phony targets and the stages' gate lists, as
    make itself reads them.

    A synthetic empty test goal uses the same isolated configuration
    as test-all. A malformed Makefile must never look like an empty suite.
    """
    goal = "test-suite-readiness-database"
    run = subprocess.run(["make", "-pq", *settings, f"--eval={goal}: ;", goal],
                         cwd=root, capture_output=True, text=True,
                         env=environment if environment is not None else gate_environment(stage))
    if run.returncode not in (0, 1):
        raise SystemExit(f"FAIL: cannot read the Makefile: {run.stderr.strip()}")
    text = run.stdout
    prerequisites = collections.defaultdict(list)
    recipes = collections.defaultdict(str)
    phony, ordered = set(), set()
    variables, values = {}, {}
    current = None
    # Updating an included makefile restarts make. Only the final
    # database describes the configuration that will run.
    text = text.rsplit("\n# Make data base, printed on ", 1)[-1]
    for line in text.splitlines():
        variable = re.match(r"^(SUITE_[A-Z]+_GATES) :?= ?(.*)$", line)
        if variable:
            variables[variable.group(1)] = variable.group(2).split()
            current = None
            continue
        value = re.match(r"^([A-Z][A-Z0-9_]*) :?= ?(\S*)$", line)
        if value:
            values[value.group(1)] = value.group(2)
            current = None
            continue
        if line.startswith("\t"):
            if current:
                recipes[current] += line + "\n"
        elif line.startswith("#"):
            if current and "Phony target" in line:
                phony.add(current)
        elif not line.strip():
            current = None
        else:
            rule = re.match(r"^([^\s:#=]+):(?![:=])\s*(.*)$", line)
            if rule and not re.match(r"^\S+\s*[:+?]?=", rule.group(2)):
                current = rule.group(1)
                names = rule.group(2).replace("|", " ").split()
                if ".WAIT" in names:
                    ordered.add(current)
                prerequisites[current].extend(name for name in names if name != ".WAIT")
    prerequisites[".SUITE"] = variables
    prerequisites[".VALUES"] = values
    # make prints the recipe of a pattern rule once, under the pattern
    for gate in {name for names in variables.values() for name in names
                 if name.startswith(PRIME_BUILD)}:
        recipes[gate] = recipes[PRIME_BUILD + "%"].replace("$*", gate[len(PRIME_BUILD):])
    return prerequisites, recipes, phony, ordered


def expand_aggregates(gates, database):
    """A gate that only gathers other gates, with no recipe of its own and no
    order among them, runs as those gates, so they spread over the jobs."""
    prerequisites, recipes, phony, ordered = database
    serial = set(prerequisites.get(".NOTPARALLEL", ())) | ordered
    expanded = []

    def add(gate):
        parts = prerequisites.get(gate, ())
        if (parts and not recipes.get(gate) and gate not in serial
                and all(part.removeprefix(PRIME_BUILD).startswith(("test-", "check-"))
                        for part in parts)):
            for part in dict.fromkeys(parts):
                add(part)
        elif gate not in expanded:
            expanded.append(gate)

    for gate in gates:
        add(gate)
    return expanded


STATS_SETTINGS = ("ENABLE_RUNTIME_STATS=1",)


def kept_setting(word, values):
    """A setting that leaves the configuration as it is: it passes the
    variable's own value on, or names the value the variable has."""
    name, _, value = word.partition("=")
    value = value.strip("'\"")
    if value in (f"$({name})", f"${{{name}}}") or (name == "BUILD" and value == "$(BUILD_CANON)"):
        return True
    have = values.get("BUILD_CANON" if name == "BUILD" else name)
    return have is not None and "$" not in value and value == have


def stats_goals(line, target, values=None):
    """The goals of a recipe line that runs make again: ("same", goals) when
    every make it runs keeps this configuration, ("stats", goals) when each
    only adds the runtime-stats build of it, or None when one builds another
    configuration.  A make that keeps the configuration but names its goals
    through variables makes files of it, and adds no goals to follow."""
    if "$(MAKE)" not in line or line.rstrip().endswith("\\"):
        return None
    values = values or {}
    if re.search(r"env\s+(-\S+\s+)*-u\s+(BUILD|MAKEFLAGS|CETTA_SUITE_STAGE)\b", line):
        return None  # the make chooses a configuration afresh
    kinds, goals = set(), []
    for command in line.split("$(MAKE)")[1:]:
        # the make command ends where its shell command does
        words = re.split(r";|&&|\|\|?|>|<", command, maxsplit=1)[0].split()
        if any(word in ("-n", "--dry-run", "--just-print", "--recon")
               or re.fullmatch(r"-[A-Za-z]*n[A-Za-z]*", word) for word in words):
            kinds.add("same")  # it prints commands and runs none
            continue
        # A forced rebuild, a directory change or a different makefile can
        # invalidate the ordinary build even without a configuration setting.
        if make_words(command, target) is None:
            return None
        settings = {word for word in words
                    if re.match(r"^[A-Za-z_][A-Za-z0-9_]*=", word)
                    and not kept_setting(word, values)}
        named = [word.replace("$@", target) for word in words
                 if "=" not in word and not word.startswith("-")
                 and not re.fullmatch(r"\$\([A-Z0-9_]+_CONFIGURATION_V1\)", word)]
        indirect = [goal for goal in named if "$" in goal]
        if settings == {"ENABLE_RUNTIME_STATS=1"} and not indirect:
            kinds.add("stats")
        elif not settings:
            kinds.add("same")
            named = [goal for goal in named if "$" not in goal]
        else:
            return None
        goals += named
    if len(kinds) != 1:
        return None
    return kinds.pop(), goals


def file_prerequisites(database, targets):
    """The files make needs before the recipes of these targets can run."""
    prerequisites, _, phony, _ = database
    return {name for target in targets
            for reached in closure(prerequisites, target) | {target}
            if is_gate(reached, phony)
            for name in prerequisites.get(reached, ()) if not is_gate(name, phony)}


def is_gate(name, phony):
    """A target that is a check rather than a file: declared phony, or named as
    a test or a check (some gates are not declared phony)."""
    return name in phony or name.removeprefix(PRIME_BUILD).startswith(("test-", "check-"))


def gate_log(state, name):
    """The log of a gate; a gate's name may hold a slash."""
    return state / "logs" / (name.replace("/", "-") + ".log")


def closure(prerequisites, target):
    seen, pending = set(), [target]
    while pending:
        for name in prerequisites.get(pending.pop(), ()):
            if name not in seen:
                seen.add(name)
                pending.append(name)
    return seen


def stage_gates(database):
    """Each stage's gates, in the Makefile's order.  A gate belongs to one stage,
    and a stage target gathers none: a gate made its prerequisite would run in
    any make of the target, outside the stages."""
    prerequisites, _, phony, _ = database
    for target in sorted(STAGE_TARGETS):
        if prerequisites.get(target):
            raise SystemExit(f"FAIL: {target} has prerequisites ({' '.join(prerequisites[target][:5])}); "
                             f"add a gate to its stage's SUITE_*_GATES instead")
    lists = prerequisites.get(".SUITE", {})
    stages, owner = {}, {}
    for stage in STAGES:
        gates = [name for name in dict.fromkeys(lists.get(STAGE_VARIABLES[stage], ()))
                 if is_gate(name, phony) and name not in STAGE_TARGETS]
        for gate in gates:
            if gate in owner:
                raise SystemExit(f"FAIL: {gate} is in both {owner[gate]} and {stage}")
            owner[gate] = stage
        stages[stage] = gates
    return stages


def last_results(path):
    """Each gate's latest result and time."""
    results = {}
    if path.exists():
        for line in path.read_text().splitlines():
            fields = line.split("\t")
            if len(fields) >= 5:
                results[fields[1]] = (fields[3], float(fields[4]))
    return results


def previous_peaks(path):
    peaks = {}
    if path.exists():
        for line in path.read_text().splitlines():
            fields = line.split("\t")
            if len(fields) == 4 and fields[3].isdigit():
                gate = fields[1]
                peaks[gate] = max(peaks.get(gate, 0), int(fields[3]))
    return peaks


def launch_make(root, state, stage, job, goals=None, build_jobs=1):
    env = gate_environment(stage)
    if stage == "profiles":
        env.pop("CETTA_SUITE_STAGE", None)
    if job.build:
        env["CETTA_SUITE_BUILD_JOBS"] = str(job.slots)
    elif job.name == "test-ordinary-performance":
        # A cold reference may compile in parallel before any samples run.
        env["CETTA_SUITE_BUILD_JOBS"] = str(build_jobs)
    elif job.name == "test-prime-large-examples":
        env["CETTA_SUITE_FIXTURE_JOBS"] = str(min(job.slots, 3))
        env["CETTA_SUITE_BUILD_JOBS"] = str(build_jobs)
    elif job.name.startswith("test-tcalc") or job.name in CORPUS_WORKERS or job.name in {
            "test-prime-fast-fixtures", "test-prime-examples", "test-symbol-holder-census"}:
        env["CETTA_SUITE_FIXTURE_JOBS"] = str(job.slots)
    parallel = job.build or goals or stage == "profiles" or job.name == "test-he-lazy-selection"
    argv = ["make", "-s", f"-j{job.slots if parallel else 1}"]
    argv.extend(goals if goals else [job.name])
    with gate_log(state, job.name).open("w") as log:
        # Without input: a gate that reads its own would wait for the runner's.
        return subprocess.Popen(argv, cwd=root, stdin=subprocess.DEVNULL,
                                stdout=log, stderr=subprocess.STDOUT, env=env)


def made_goals(database, target, seen=None):
    """The goals the recipes under a target run make for in the runtime-stats
    build, following makes that keep this configuration, or None when one
    makes another configuration."""
    prerequisites, recipes, _, _ = database
    seen = set() if seen is None else seen
    if target in seen:
        return []
    seen.add(target)
    goals = []
    values = prerequisites.get(".VALUES", {})
    for name in closure(prerequisites, target) | {target}:
        # a recipe line continued with a backslash is one command
        for line in recipes.get(name, "").replace("\\\n", " ").splitlines():
            if "$(MAKE)" in line:
                found = stats_goals(line, name, values)
                if found is None:
                    return None
                kind, named = found
                if kind == "stats":
                    goals += named
                else:
                    for goal in named:
                        more = made_goals(database, goal, seen)
                        if more is None:
                            return None
                        goals += more
    return goals


def stats_runs(database, stats_database, gate):
    """The runtime-stats goals a gate makes, followed into the runtime-stats
    build itself, or None when anything on the way makes something else."""
    pending = made_goals(database, gate)
    if pending is None:
        return None
    goals = set()
    while pending:
        goal = pending.pop()
        if goal not in goals:
            goals.add(goal)
            more = made_goals(stats_database(), goal)
            if more is None:
                return None
            pending += more
    return sorted(goals)


def make_environment(exported):
    """The environment of a make a parent make starts: ours, with what the
    parent exports."""
    environment = dict(os.environ)
    environment.update(exported)
    return environment


def configuration_arguments(configuration):
    """A configuration is a make's command-line settings, its goals and what
    its parent exports.  The goals are given as MAKECMDGOALS, since the
    Makefile reads some settings from them."""
    settings, goals, _ = configuration
    return [*settings, f"MAKECMDGOALS={' '.join(goals)}"]


def configuration_database(root, configuration, cache):
    if configuration not in cache:
        cache[configuration] = make_database(
            root, configuration_arguments(configuration),
            environment=make_environment(dict(configuration[2])))
    return cache[configuration]


def evaluate(root, configuration, text, cache):
    """TEXT as make expands it in this configuration and the shell then
    prints it, or None when make cannot."""
    key = (configuration, text)
    if key not in cache:
        marker = "@@suite-readiness@@"
        made = subprocess.run(
            ["make", "--no-print-directory", "-s", *configuration_arguments(configuration),
             f"--eval=suite-readiness-evaluate: ; @printf '%s\\n' '{marker}' {text}",
             "suite-readiness-evaluate"],
            cwd=root, capture_output=True, text=True,
            env=make_environment(dict(configuration[2])))
        printed = made.stdout.split(marker + "\n", 1)
        cache[key] = printed[1] if made.returncode == 0 and len(printed) == 2 else None
    return cache[key]


def configuration_identity(root, configuration, cache):
    """What a configuration builds: its object tag, whether it counts runtime
    statistics, and the path of its binary."""
    printed = evaluate(root, configuration,
                       "'$(BUILD_OBJ_TAG)|$(ENABLE_RUNTIME_STATS)|$(abspath $(BIN))'",
                       cache)
    fields = printed.split() if printed else []
    if len(fields) != 1 or fields[0].count("|") != 2:
        return None
    identity = tuple(fields[0].split("|"))
    return identity if identity[0] and identity[2] else None


# A make started with these flags makes what an ordinary make would; any other
# flag (-B, -C, -f, -e, -t, -q, -i, ...) changes what it makes or where.
PLAIN_MAKE_FLAGS = {"-s", "--silent", "--quiet", "-k", "--keep-going",
                    "--no-print-directory"}


def make_words(command, gate):
    """The settings and goals of one make a recipe line starts, its make
    references left for the caller; "dry" when it makes nothing (-n), None
    when a flag changes what it makes."""
    try:
        # the shell removes the quotes of the words it passes to make
        words = shlex.split(re.split(r";|&&|\|\|?", command, maxsplit=1)[0])
    except ValueError:
        return None
    # the make ends where its output is redirected
    for index, word in enumerate(words):
        if re.match(r"^(\d*[<>]|&>)", word):
            words = words[:index]
            break
    flags = [word for word in words if word.startswith("-")]
    if any(word in ("--dry-run", "--just-print", "--recon") or
           (not word.startswith("--") and "n" in word[1:]) for word in flags):
        return "dry"
    for word in flags:
        if not (word in PLAIN_MAKE_FLAGS or re.fullmatch(r"-j\d*|--jobs(=\d+)?", word)
                or (not word.startswith("--") and set(word[1:]) <= set("sk"))):
            return None
    settings, goals = [], []
    for word in words:
        if not word.startswith("-"):
            (settings if "=" in word else goals).append(word.replace("$@", gate))
    return settings, goals


def expand_words(root, configuration, words, cache):
    """WORDS with their make references expanded in the configuration of the
    make whose recipe holds them; an escaped $$ is left as one $ for the make
    they start.  None when a word holds both."""
    pending = [word for word in words if "$" in word.replace("$$", "")]
    if any("$$" in word for word in pending):
        return None
    values = {}
    if pending:
        separator = "@@word@@"
        printed = evaluate(root, configuration,
                           f" {separator} ".join(f"'{word}'" for word in pending), cache)
        if printed is None:
            return None
        groups = " ".join(printed.split()).split(separator)
        if len(groups) != len(pending):
            return None
        values = {word: group.split() for word, group in zip(pending, groups)}
    expanded = []
    for word in words:
        expanded += values[word] if word in values else [word.replace("$$", "$")]
    return expanded


def configuration_runs(root, database, target, parent, identity, caches, depth=0):
    """The makes a gate starts in other configurations, followed into them:
    a list of (configuration, identity), or None when a recipe starts make in
    a way its words do not name, or nests too deep."""
    if depth > 4:
        return None
    prerequisites, recipes, phony, _ = database
    inherited = dict(item.split("=", 1) for item in parent[0])
    # what the Makefile exports to the makes its recipes start
    printed = evaluate(root, parent, "'$(BUILD)|$(CETTA_TEST_ISOLATED)'", caches["evaluate"])
    fields = printed.strip().split("|") if printed is not None else []
    if len(fields) != 2:
        return None
    exported = {"BUILD": fields[0], "CETTA_TEST_ISOLATED": fields[1],
                "CETTA_PARENT_BUILD_SIGNATURE": f"{identity[0]}:{identity[1]}",
                "CETTA_PARENT_BINARY": identity[2]}
    runs = []
    for name in sorted(closure(prerequisites, target) | {target}):
        if not is_gate(name, phony):
            continue
        for line in recipes.get(name, "").replace("\\\n", " ").splitlines():
            if "$(MAKE)" not in line:
                continue
            for command in line.split("$(MAKE)")[1:]:
                found = make_words(command, name)
                if found == "dry":
                    continue
                if found is None:
                    return None
                own, goals = found
                words = expand_words(root, parent, own + goals, caches["evaluate"])
                if words is None:
                    return None
                own = [word for word in words if "=" in word]
                goals = [word for word in words if "=" not in word]
                if not goals or any("$" in goal for goal in goals):
                    return None
                settings = dict(inherited)
                settings.update(item.split("=", 1) for item in own)
                child = (tuple(sorted(f"{key}={value}" for key, value in settings.items())),
                         tuple(goals), tuple(sorted(exported.items())))
                child_identity = configuration_identity(root, child, caches["evaluate"])
                if child_identity is None:
                    return None
                runs.append((child, child_identity))
                # an overridden binary is what the child passes on
                below = child
                if "BIN" in settings and os.path.abspath(
                        os.path.join(root, settings["BIN"])) != child_identity[2]:
                    settings["BIN"] = os.path.relpath(child_identity[2], root)
                    below = (tuple(sorted(f"{key}={value}" for key, value in settings.items())),
                             child[1], child[2])
                child_database = configuration_database(root, below, caches["database"])
                for goal in goals:
                    nested = configuration_runs(root, child_database, goal, below,
                                                child_identity, caches, depth + 1)
                    if nested is None:
                        return None
                    runs += nested
    return runs


def plan_key(root, gates, state):
    """What a plan depends on: the gates, the makefiles make reads, the
    configuration's tag (which names the toolchain's settings) and the files
    the tree holds (which the makefiles' wildcards read)."""
    printed = subprocess.run(
        ["make", "--no-print-directory", "-s",
         "--eval=suite-readiness-makefiles: ; @echo '$(BUILD_OBJ_TAG)' $(MAKEFILE_LIST)",
         "suite-readiness-makefiles"],
        cwd=root, capture_output=True, text=True).stdout.split()
    listed = subprocess.run(["git", "ls-files", "-co", "--exclude-standard"],
                            cwd=root, capture_output=True, text=True).stdout.splitlines()
    # the suite's own records are not the tree's files
    own = str(Path(state).resolve().relative_to(Path(root).resolve())) + "/"
    listed = [name for name in listed if not name.startswith(own)]
    digest = hashlib.sha256("\n".join(gates + listed).encode())
    # and the planner itself
    digest.update(Path(__file__).read_bytes())
    for word in printed:
        digest.update(word.encode())
        path = Path(root) / word
        if path.is_file():
            digest.update(path.read_bytes())
    return digest.hexdigest()


def plan_configurations(root, database, gates, jobs, state=None):
    """Which of the gates that make other configurations can run beside the
    others once those configurations are made, and what to make for them:
    the configurations, grouped by the objects they compile (tag and runtime
    statistics), each with the files its makes need.  A plan is kept in the
    state directory and reused while what it depends on is unchanged."""
    if not gates:
        return [], {}
    saved = state / "configuration-plan.json" if state is not None else None
    key = plan_key(root, gates, state) if saved is not None else None
    if saved is not None and saved.exists():
        try:
            kept = json.loads(saved.read_text())
            if kept.get("key") == key:
                groups = {tuple(objects): [
                    ((tuple(settings), tuple(goals), tuple(map(tuple, exported))), needed)
                    for (settings, goals, exported), needed in builds]
                    for objects, builds in kept["groups"]}
                return kept["movable"], groups
        except (OSError, ValueError, KeyError, TypeError):
            pass
    movable, groups = plan_configurations_afresh(root, database, gates, jobs)
    if saved is not None:
        saved.write_text(json.dumps({"key": key, "movable": movable, "groups": [
            [list(objects), [[[list(c[0]), list(c[1]), [list(pair) for pair in c[2]]], needed]
                             for c, needed in builds]]
            for objects, builds in groups.items()]}))
    return movable, groups


def plan_configurations_afresh(root, database, gates, jobs):
    caches = {"database": {}, "evaluate": {}}

    def runs_of(gate):
        parent = ((), (gate,), ())
        identity = configuration_identity(root, parent, caches["evaluate"])
        if identity is None:
            return gate, None
        return gate, configuration_runs(root, database, gate, parent, identity, caches)

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        found = list(pool.map(runs_of, gates))
    movable = []
    groups = collections.defaultdict(dict)
    for gate, runs in found:
        if runs is None:
            continue
        movable.append(gate)
        for configuration, identity in runs:
            _, _, phony, _ = child_database = configuration_database(
                root, configuration, caches["database"])
            goals = configuration[1]
            needed = file_prerequisites(child_database, goals) | {
                goal for goal in goals if not is_gate(goal, phony)}
            # makes of one configuration differing only in goals make one build
            key = (configuration[0], configuration[2], identity)
            entry = groups[identity[:2]].setdefault(key, [configuration, set()])
            entry[1] |= needed
    return movable, {objects: [(configuration, sorted(needed))
                               for configuration, needed in builds.values()]
                     for objects, builds in groups.items()}


def build_configurations(root, state, stage, groups, jobs):
    """Make each configuration's files: files more than one object set needs
    first, then the object sets side by side, the builds of one object set one
    after another.  Returns what failed."""
    owners = collections.defaultdict(set)
    for objects, builds in groups.items():
        for _, needed in builds:
            for name in needed:
                owners[name].add(objects)
    shared = {name for name, objects in owners.items() if len(objects) > 1}
    # The caller already chose the stage's parallelism. Shared files
    # get all its slots, concurrent configurations divide the same set.
    width = max(1, min(jobs, len(groups)))

    def make(index, configuration, files, parallel):
        started = time.monotonic()
        build_log = state / "logs" / f"{stage}-build-{index}.log"
        with build_log.open("w") as log:
            made = subprocess.run(
                ["make", "-s", "-k", f"-j{parallel}", *configuration_arguments(configuration),
                 *files], cwd=root, stdout=log, stderr=subprocess.STDOUT,
                env=make_environment(dict(configuration[2])))
        return made.returncode, time.monotonic() - started, build_log

    failed = []
    index = 0
    for objects, builds in sorted(groups.items()):
        for configuration, needed in builds:
            files = [name for name in needed if name in shared]
            if files:
                index += 1
                status, seconds, log = make(index, configuration, files, jobs)
                shared -= set(files)
                if status != 0:
                    failed.append(f"{stage}-build-{index}")
                print(f"BUILT shared files for {objects[0]}{'-runtime-stats' if objects[1] == '1' else ''}"
                      f" in {seconds:.1f}s" + (" (FAILED)" if status else ""), flush=True)
    if failed:
        return failed
    work = []
    for objects, builds in sorted(groups.items()):
        steps = []
        for configuration, needed in builds:
            files = [name for name in needed if len(owners[name]) == 1]
            if files:
                index += 1
                steps.append((index, configuration, files))
        if steps:
            work.append((objects, steps))

    def build_objects(item):
        objects, steps = item
        outcome = []
        for step_index, configuration, files in steps:
            status, seconds, log = make(step_index, configuration, files,
                                        max(1, jobs // width))
            name = objects[0] + ("-runtime-stats" if objects[1] == "1" else "")
            print(f"BUILT {name} ({len(files)} files) in {seconds:.1f}s"
                  + (f" FAILED: see {log.relative_to(root)}" if status else ""), flush=True)
            if status != 0:
                outcome.append(f"{stage}-build-{step_index}")
        return outcome

    with concurrent.futures.ThreadPoolExecutor(max_workers=width) as pool:
        for outcome in pool.map(build_objects, work):
            failed += outcome
    return failed


def rebuilt_since(root, stamp, groups):
    """Objects and binaries of the prepared object sets that changed after
    STAMP: a make during the checks built what the plan did not."""
    tags = {objects[0] for objects in groups}
    found = subprocess.run(
        ["find", ".", "-path", "./.git", "-prune", "-o", "-type", "f", "-newer", str(stamp),
         "(", "-name", "*.o", "-o", "-path", "./runtime/cetta-*", ")", "-print"],
        cwd=root, capture_output=True, text=True).stdout.split()
    rebuilt = []
    for path in found:
        # a gate's own work directory under runtime/ holds what it makes
        parts = path.split("/")
        if (len(parts) > 3 and parts[1] == "runtime" and
                parts[2] not in ("objects", "bootstrap")):
            continue
        name = os.path.basename(path)
        if name.endswith(".o"):
            stem = name[:-2].removesuffix(".runtime-stats")
            if any(stem.endswith("." + tag) for tag in tags):
                rebuilt.append(path)
        elif name.startswith("cetta-") and name[6:].removesuffix("-runtime-stats") in tags:
            rebuilt.append(path)
    return sorted(rebuilt)


def stage_roots(gates, prerequisites):
    inside = set()
    for gate in gates:
        inside.update(closure(prerequisites, gate))
    return [gate for gate in gates if gate not in inside]


def run_stage(root, state, stage, gates, database, stats_database, jobs, last,
              peaks, budget, dry_run):
    started = time.monotonic()
    gates = stage_roots(gates, database[0])
    stats = {gate: stats_runs(database, stats_database, gate) for gate in gates}
    builds = {gate for gate in gates if stats[gate] is None}
    width = 1 if stage == "asymptotic" else jobs
    # A recursive gate with fully named configurations can run beside the
    # others once the files it would build have been prepared. Preserve the
    # single build lane whenever its recipe cannot be resolved.
    groups = {}
    if builds and not dry_run and stage != "profiles":
        movable, groups = plan_configurations(root, database, sorted(builds), width, state)
        builds.difference_update(movable)
    plan = ordered_jobs(gates, builds, width, last, peaks)
    print(f"STAGE {stage}: {len(plan)} gate{'s' if len(plan) != 1 else ''}, "
          f"{len(builds)} building other configurations, "
          f"{width} slot{'s' if width != 1 else ''}, memory budget {budget or 'unknown'} MiB",
          flush=True)
    record = dict(stage=stage, slots=width, budget_mib=budget, gates=[], builds=[],
                  planned=[job.name for job in plan])
    if dry_run:
        for job in plan:
            print(f"  {job.name}")
        return record

    def finished(job, status, seconds, peak, build=False):
        result = "pass" if status == 0 else "fail"
        stamp = time.strftime("%Y-%m-%d %H:%M:%S")
        entry = dict(name=job.name, status=result, seconds=round(seconds, 3),
                     slots=job.slots, peak_mib=peak)
        record["builds" if build else "gates"].append(entry)
        if not build:
            # Keep the existing five-column history for --failed and tools.
            with (state / "results.tsv").open("a") as results:
                results.write(f"{stamp}\t{job.name}\t{stage}\t{result}\t{seconds:.1f}\n")
            with (state / "peaks.tsv").open("a") as log:
                log.write(f"{stamp}\t{job.name}\t{job.slots}\t{peak}\n")
        print(f"{result:4s} {seconds:7.1f}s  {job.name}", flush=True)

    def prepare(batch):
        # Prebuild only this batch's shared files. In particular a cold
        # stats build for a later gate must not delay ordinary performance.
        ordinary = [job.name for job in batch if not job.build]
        files = file_prerequisites(database, ordinary)
        targets = {goal for gate in ordinary for goal in stats[gate] or ()}
        stats_files = file_prerequisites(stats_database(), targets) if targets else ()
        for settings, needed, suffix in (((), files, "files"),
                                         (STATS_SETTINGS, stats_files, "stats-files")):
            if not needed:
                continue
            name = f"{stage}-{suffix}"
            if len(batches) > 1 and batch is batches[0]:
                name = f"performance-{suffix}"
            task = Job(name, jobs)
            schedule([task], jobs, budget,
                     lambda job: launch_make(root, state, stage, job,
                                             ["-k", *settings, *sorted(needed)]),
                     lambda *args: finished(*args, build=True))
            if record["builds"][-1]["status"] == "fail":
                print(f"FAIL: prebuild {name}, see {gate_log(state, name)}",
                      flush=True)
                return False
        if groups and batch is batches[-1]:
            failures = build_configurations(root, state, stage, groups, width)
            for name in failures:
                record["builds"].append(dict(name=name, status="fail", peak_mib=0))
            if failures:
                return False
        return True

    batches = [plan]
    if (stage == "asymptotic" and len(plan) > 1 and
            plan[0].name == "test-ordinary-performance"):
        batches = [plan[:1], plan[1:]]
    simultaneous = 0
    for batch in batches:
        if stage != "profiles" and not prepare(batch):
            # Record the blocked roots as retryable, even on a checkout
            # with no earlier results. Nothing in this batch was checked.
            stamp = time.strftime("%Y-%m-%d %H:%M:%S")
            ran = {entry["name"] for entry in record["gates"]}
            with (state / "results.tsv").open("a") as results:
                for job in plan:
                    if job.name not in ran:
                        results.write(f"{stamp}\t{job.name}\t{stage}\tblocked\t0.0\n")
            break
        stamp = state / f"{stage}-prepared.stamp"
        if groups:
            stamp.touch()
        peak = schedule(batch, width, budget,
                        lambda job: launch_make(root, state, stage, job, build_jobs=jobs),
                        finished)
        simultaneous = max(simultaneous, peak)
        if groups:
            rebuilt = rebuilt_since(root, stamp, groups)
            if rebuilt:
                print(f"WARN {len(rebuilt)} prepared objects or binaries rebuilt during "
                      f"the checks, including {' '.join(rebuilt[:8])}", flush=True)
    record["seconds"] = round(time.monotonic() - started, 3)
    record["peak_mib"] = max([simultaneous] + [e["peak_mib"] for e in record["builds"]])
    failed = [e["name"] for e in record["gates"] + record["builds"] if e["status"] == "fail"]
    record["failed"] = failed
    print(f"STAGE {stage} {'FAIL' if failed else 'PASS'}: {len(record['gates'])} gates, "
          f"{len(failed)} failed, {record['seconds']:.0f}s, "
          f"peak {record['peak_mib']} MiB" + (": " + " ".join(failed) if failed else ""),
          flush=True)
    return record


def run_suite(args, root):
    jobs = args.jobs if args.jobs is not None else cpu_jobs()
    requested = getattr(args, "memory_mib", None)
    if jobs < 1 or (requested is not None and requested < 1):
        print("FAIL: jobs and memory budget must be positive", file=sys.stderr)
        return 2
    state = root / "runtime/main-readiness/suite"
    (state / "logs").mkdir(parents=True, exist_ok=True)
    if args.dry_run:
        return run_stages(args, root, state, jobs)
    with (state / "runner.lock").open("w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("FAIL: a suite run is already running in this checkout", file=sys.stderr)
            return 2
        return run_stages(args, root, state, jobs)


def select_gates(gates, targets, prerequisites, taken, *, retry=False):
    """The gates of a stage that named targets select, and the targets that
    select them: a gate named or inside a named aggregate, and a target inside
    a gate, which runs as a gate of its own unless an earlier stage ran it."""
    chosen, matched, inside = [], set(), None
    for target in targets:
        if target in taken:
            continue
        if target in gates:
            found = [target]
        else:
            inner = closure(prerequisites, target)
            found = [gate for gate in gates if gate in inner]
            # A focused run of one aggregate can share its build checks
            # inside one make. Keep separate roots for a larger selection,
            # where another selected gate can already cover some children.
            if (not retry and len(targets) == 1 and len(found) > 1
                    and any(target in group for group in prerequisites.get(".SUITE", {}).values())
                    and any(name.startswith("check-") for name in set.intersection(
                        *(closure(prerequisites, gate) for gate in found)))):
                found = [target]
            if not found and target not in taken:
                if inside is None:
                    inside = set().union(*(closure(prerequisites, gate) for gate in gates))
                if target in inside:
                    found = [target]
        if found:
            matched.add(target)
            chosen += [gate for gate in found if gate not in chosen]
    return chosen, matched


def run_stages(args, root, state, jobs):
    started = time.monotonic()
    scope = getattr(args, "changed_from", None)
    profiles = getattr(args, "profiles", False)
    if (scope is not None or profiles) and (args.stage or args.target or args.failed):
        print("FAIL: full and change-scoped qualification cannot be combined with "
              "--stage, --target or --failed", file=sys.stderr)
        return 2
    database = make_database(root)
    stats_cache = []

    def stats_database():
        if not stats_cache:
            stats_cache.append(make_database(root, STATS_SETTINGS))
        return stats_cache[0]

    stages = stage_gates(database)
    previous = last_results(state / "results.tsv")
    peaks = previous_peaks(state / "peaks.tsv")
    chosen = [args.stage] if args.stage else list(STAGES)
    selected, matched, taken = {}, set(), set()
    retry = [name for name, (status, _) in previous.items()
             if name != "test-profiles" and status in ("fail", "blocked")]
    for stage in chosen:
        gates = expand_aggregates(stages[stage], database)
        if args.target:
            gates, found = select_gates(gates, args.target, database[0], taken, retry=args.failed)
            matched |= found
            taken |= set(gates)
            if args.failed:
                gates = [gate for gate in gates if gate in retry]
        elif args.failed:
            # A focused run can fail on a nested check which normally runs
            # only inside its owner. Retry that check just like --target.
            gates, _ = select_gates(gates, retry, database[0], taken, retry=True)
            taken.update(gates)
        selected[stage] = gates
    unmatched = [target for target in args.target if target not in matched]
    if unmatched:
        where = f"the {args.stage} stage" if args.stage else "the suite"
        print(f"FAIL: no gate of {where} is, contains or runs {' '.join(unmatched)}",
              file=sys.stderr)
        return 2
    summary = dict(stages=[], complete=False, failed_stages=[], changed_from=scope)
    if not (scope or args.target or args.stage or args.failed or args.dry_run):
        from cetta_suite_scope import clean_revision
        summary["revision"] = clean_revision(root)
    if scope is not None:
        from cetta_suite_scope import changed_plan
        selected, details = changed_plan(root, scope, selected, database, previous)
        summary.update(details)
        profiles = profiles or bool(details["fallback"]) or bool(details["check_profiles"])
    if profiles or (args.failed and not args.stage and not args.target and
                    previous.get("test-profiles", ("",))[0] == "fail"):
        chosen.append("profiles")
        selected["profiles"] = ["test-profiles"]

    def save():
        summary["seconds"] = round(time.monotonic() - started, 3)
        temporary = state / "last-run.json.tmp"
        temporary.write_text(json.dumps(summary, indent=2) + "\n")
        temporary.replace(state / "last-run.json")

    active = [stage for stage in chosen if selected[stage]]
    if not active and not args.failed:
        print("FAIL: no gates selected", file=sys.stderr)
        return 2
    if not args.dry_run:
        save()
    for stage in active:
        record = run_stage(root, state, stage, selected[stage], database,
                           stats_database, jobs, previous, peaks,
                           memory_budget(getattr(args, "memory_mib", None)), args.dry_run)
        summary["stages"].append(record)
        if args.dry_run:
            continue
        if record["failed"]:
            summary["failed_stages"].append(stage)
        save()
        if record["failed"] and not getattr(args, "keep_going", False):
            break
    if args.dry_run:
        return 0
    summary["complete"] = (len(summary["stages"]) == len(active) and
                           all(len(r["planned"]) == len(r["gates"]) for r in summary["stages"]))
    if summary.get("revision"):
        from cetta_suite_scope import record_baseline
        record_baseline(root, state, summary["revision"], database, summary)
    save()
    ran = sum(len(r["gates"]) for r in summary["stages"])
    failed_stages = summary["failed_stages"]
    label = "ITERATION" if scope is not None and not summary["fallback"] else "SUITE"
    if failed_stages:
        print(f"{label} FAIL at the {', '.join(failed_stages)} stage, "
              f"{summary['seconds']:.0f}s; logs in {(state / 'logs').relative_to(root)}")
        return 1
    if active:
        print(f"{label} PASS: {', '.join(active)}, {ran} gate{'s' if ran != 1 else ''}, "
              f"{summary['seconds']:.0f}s")
    else:
        print(f"{label}: no failed or blocked gates to retry")
    return 0
