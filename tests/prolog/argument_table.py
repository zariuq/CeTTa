"""Call every built-in and base library predicate with one fixed table of arguments, here and in SWI-Prolog.

A name that exists does not prove that it behaves the same. argument_calls.pl makes the calls: for each
predicate every combination of the values for its arity, and calls with a repeated variable. Each call gives
its first answers with the goals that wait for their variables, or its error, and what it has written. The
two engines have to give the same line.

A predicate runs in a process and a folder of its own. argument_differences.txt names the predicates that are
not called, because they would end the process, wait for a person or give other answers in each session, and
those with accepted differences, each with a reason. Whatever else differs is reported and fails the check.
If both engines raise an error, but not the same one, the call has several faults as a rule. Those are counted
apart, shown with --errors and written with --save. A call that ends on one engine only is made again with more
time and more inferences. Where the order of the answers is free, the first answers of both are the same set,
unless there are more of them than a line has.
"""
import argparse
import collections
import concurrent.futures
import re
import signal
import subprocess
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("cetta", type=Path)
parser.add_argument("--swipl", default="swipl")
parser.add_argument("--jobs", type=int, default=6)
parser.add_argument("--only", action="append", help="a predicate as name/arity, a library, or builtins")
parser.add_argument("--show", type=int, default=3, help="how many differing calls of a predicate to print")
parser.add_argument("--all", action="store_true", help="also report the accepted differences")
parser.add_argument("--errors", action="store_true", help="also report other errors for the same call")
parser.add_argument("--save", type=Path, help="write all differing calls to this file")
args = parser.parse_args()
cetta = args.cetta.resolve()
# Both engines start with the usual handling of an interrupt, also when this
# program was started in the background, where a shell lets it be ignored.
signal.signal(signal.SIGINT, signal.default_int_handler)

LIST = r"""
hidden(N) :- sub_atom(N, 0, _, _, $).
entry(L, M, N, A) :- write_canonical(p(L,M,N,A)), nl.
builtins :- forall(( asked(N, A), \+ hidden(N), \+ control(N/A), functor(H, N, A), predicate_property(user:H, defined) ),
                   entry('', user, N, A)).
control(PI) :- memberchk(PI, [(',')/2, (;)/2, ('|')/2, (->)/2, (*->)/2, (!)/0, (:)/2, (@)/2, ($)/0, ($)/1]).
exports(L) :-
    catch(( absolute_file_name(library(L), F, [file_type(prolog),access(read),file_errors(fail)]),
            load_files(library(L), [if(not_loaded),silent(true),imports([])]),
            module_property(M, file(F)), module_property(M, exports(Es)) ), _, fail), !,
    forall(( member(N/A, Es), \+ hidden(N) ), entry(L, M, N, A)).
exports(_).
"""


def predicates(command, libraries, builtins):
    goal = "builtins," + ",".join(f"exports({name!r})" for name in libraries)
    with tempfile.TemporaryDirectory() as folder:
        Path(folder, "list.pl").write_text(LIST + builtins + f"go :- {goal}.\n")
        out = subprocess.run(command("go", folder, "list.pl"), cwd=folder, capture_output=True, text=True,
                             stdin=subprocess.DEVNULL, timeout=300).stdout
    found = {}
    for line in out.splitlines():
        if match := re.fullmatch(r"p\((.*?),('(?:[^']|'')*'|\w+),(.*),(\d+)\)", line):
            library, module, name, arity = match.groups()
            found[library.strip("'"), name.replace("'", ""), int(arity)] = (module, name)
    return found


def swipl(goal, folder, file):
    return [args.swipl, "-q", "-f", "none", "-g", f"load_files({file!r},[silent(true)]),{goal}", "-t", "halt"]


def ours(goal, folder, file):
    return [cetta, "--lang", "prolog", "--profile", "swi", "--query", f"{goal},halt.", file]


def calls(command, library, module, name, arity, which="all", factor=1):
    """The lines of all calls, or of those with the numbers WHICH, in a folder of their own."""
    with tempfile.TemporaryDirectory() as folder:
        load = f"load_files(library({library!r}),[if(not_loaded),silent(true),imports([])])," if library else ""
        goal = f"{load}run({module},{name},{arity},'calls.txt',{which},{factor})"
        try:
            run = subprocess.run(command(goal, folder, str(here / "argument_calls.pl")), cwd=folder,
                                 stdin=subprocess.DEVNULL, capture_output=True, timeout=120)
            state = "" if run.returncode == 0 else f"ended with {run.returncode}"
        except subprocess.TimeoutExpired:
            state = "did not end"
        file = Path(folder, "calls.txt")
        lines = file.read_text(errors="replace").splitlines() if file.exists() else []
    return [plain(line, folder) for line in lines], state


def plain(line, folder):
    """Without what differs from process to process."""
    line = line.replace(folder, "FOLDER")
    line = re.sub(r"<(\w+)>\([^()]*\)", r"<\1>", line)
    line = re.sub(r"\b_G?\d+\b", "_", line)
    return re.sub(r"\b\d{10}\.\d+\b", "TIME", line)


root = subprocess.run([args.swipl, "-q", "-f", "none", "-g",
                       "absolute_file_name(swi(library),D,[file_type(directory)]),write(D)", "-t", "halt"],
                      capture_output=True, text=True, check=True).stdout
libraries = [path.relative_to(root).with_suffix("").as_posix() for part in ("", "dcg", "unicode", "clp")
             for path in sorted(Path(root, part).glob("*.pl")) if path.stem not in ("INDEX", "MKINDEX")]

skipped, accepted, unordered, reason = {}, {}, {}, ""
expected = {}
for line in (here / "argument_differences.txt").read_text().splitlines():
    if line.startswith("# "):
        reason = line[2:]
    elif line.strip() and not line.startswith("%"):
        kind, _, names = line.partition(" ")
        for name in names.split():
            name, _, number = name.partition(":")
            {"skip": skipped, "differ": accepted, "order": unordered}[kind][name] = reason
            if number:
                expected[name] = int(number)


def listed(table, library, name, arity):
    return table.get(f"{name}/{arity}") or table.get(f"library({library})")


# They are visible everywhere, but SWI-Prolog defines them only when this library is loaded.
NEEDS = dict.fromkeys(("predicate_option_mode/2", "predicate_option_type/2"), "predicate_options")

asked = subprocess.run([args.swipl, "-q", "-f", "none", "-g",
                        "forall((predicate_property(system:H,defined),functor(H,N,A)),(writeq(asked(N,A)),write('.\\n')))",
                        "-t", "halt"], capture_output=True, text=True, check=True).stdout
reference, present = predicates(swipl, libraries, asked), predicates(ours, libraries, asked)
chosen = []
seen = set()
for (library, name, arity), (module, quoted) in reference.items():
    if (name, arity, module) in seen or (library, name, arity) not in present:
        continue
    seen.add((name, arity, module))
    if args.only and not {f"{name}/{arity}", library or "builtins"} & set(args.only):
        continue
    if not listed(skipped, library, name, arity):
        chosen.append((library, module, quoted, name, arity, present.get((library, name, arity), (module,))[0]))


MOST = 4  # so many answers has a line


def items(line):
    """The answers of a line, as texts."""
    found, start, depth, quote, at = [], None, 0, "", line.index("=>")
    while at < len(line):
        c = line[at]
        if quote:
            if c == "\\":
                at += 1
            elif c == quote:
                quote = ""
        elif c in "'\"`" and not (c == "'" and line[at - 1] == "0" and not line[at - 2].isalnum()):
            quote = c
        elif c in "([{":
            depth += 1
            if c == "[" and start is None:
                start, inside = at + 1, depth
        elif c in ")]}":
            if start is not None and depth == inside:
                return found + [line[start:at]]
            depth -= 1
        elif c == "," and start is not None and depth == inside:
            found.append(line[start:at])
            start = at + 1
        at += 1
    return found


def alike(a, b, several):
    if a == b or a.startswith("endless") and b.startswith("endless"):
        return True
    if not (several and a.startswith("answers") and b.startswith("answers")):
        return False
    a, b = items(a), items(b)
    return max(len(a), len(b)) >= MOST or sorted(a) == sorted(b)


def compare(entry):
    library, module, quoted, name, arity, own = entry
    library = NEEDS.get(f"{name}/{arity}", library)
    theirs, their_state = calls(swipl, library, module, quoted, arity)
    mine, my_state = calls(ours, library, own, quoted, arity)
    uneven = [i for i, (a, b) in enumerate(zip(theirs, mine)) if a.startswith("endless") != b.startswith("endless")]
    if uneven:
        longer = [calls(swipl, library, module, quoted, arity, uneven, 20)[0],
                  calls(ours, library, own, quoted, arity, uneven, 20)[0]]
        for i, a, b in zip(uneven, *longer):
            theirs[i], mine[i] = a, b
    differing, errors = [], []
    several = listed(unordered, library, name, arity)
    for a, b in zip(theirs, mine):
        if not alike(a, b, several):
            (errors if a.startswith("raises") and b.startswith("raises") else differing).append((a, b))
    if len(theirs) != len(mine) or their_state or my_state:
        differing.append((f"{len(theirs)} calls {their_state}", f"{len(mine)} calls {my_state}"))
    return entry, len(theirs), differing, errors


made, bad, known, others, pairs = 0, [], [], collections.Counter(), []
with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
    for (library, _, _, name, arity, _), count, differing, errors in pool.map(compare, chosen):
        made += count
        if errors:
            others[f"{name}/{arity}"] = len(errors)
            pairs.append((library, name, arity, count, errors, "another error"))
        if args.errors:
            differing += errors
        if not differing:
            continue
        text = listed(accepted, library, name, arity)
        if text and expected.get(f"{name}/{arity}", len(differing)) != len(differing):
            text = None
        (known if text else bad).append((library, name, arity, count, differing, text))
for library, name, arity, count, differing, text in bad + (known if args.all else []):
    print(f"{name}/{arity}{f' of library({library})' if library else ''}: {len(differing)} of {count}"
          f"{f' ({text})' if text else ''}")
    for a, b in differing[:args.show]:
        print(f"    SWI  {a[:300]}\n    here {b[:300]}")
print(f"{len(chosen)} predicates, {made} calls: {len(bad)} predicates differ, {len(known)} as accepted,"
      f" {len(reference) - len(chosen)} not called, {sum(others.values())} calls of {len(others)} with another error")
if args.save:
    args.save.write_text("".join(f"{library} {name}/{arity}\n  S {a}\n  C {b}\n"
                                 for library, name, arity, _, differing, _ in bad + known + pairs
                                 for a, b in differing))
if not args.only:
    print("reasons:", dict(collections.Counter(text for *_, text in known)))
raise SystemExit(bool(bad))
