"""Count the names of SWI-Prolog's core that the swi profile lacks.

SWI-Prolog lists the predicates of module system, the exports of its base
libraries and its flags. Here a built-in counts if a program can call it, and a
library only if it loads. left_out.txt names what is left out on purpose and
says why. Whatever else is missing is reported and fails the check, and so does
an entry of left_out.txt that names nothing missing. SWI-Prolog's packages are
not part of the comparison.
"""
import argparse
import collections
import re
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("cetta", type=Path)
parser.add_argument("--swipl", default="swipl")
parser.add_argument("--list", action="store_true", help="also list what is left out")
args = parser.parse_args()

LIST = r"""
entry(E) :- write_canonical(E), nl.
hidden(N) :- sub_atom(N, 0, _, _, $).
builtins :- forall(( predicate_property(system:H, defined), functor(H, N, A), \+ hidden(N) ), entry(builtin(N,A))).
callable_here(N, A) :- functor(H, N, A), predicate_property(user:H, defined), !, entry(builtin(N,A)).
callable_here(_, _).
flags :- forall(( current_prolog_flag(F, _), atom(F) ), entry(flag(F))).
exports(L) :-
    absolute_file_name(library(L), F, [file_type(prolog),access(read),file_errors(fail)]), !,
    (   catch(( load_files(library(L), [if(not_loaded),silent(true),imports([])]),
                module_property(M, file(F)), module_property(M, exports(Es)) ), E, true)
    ->  ( var(E) -> forall(member(N/A, Es), entry(library(L,N,A))), entry(loaded(L)) ; entry(broken(L,E)) )
    ;   entry(broken(L,no_module))
    ).
exports(L) :- entry(absent(L)).
end :- current_prolog_flag(version, V), entry(end(V)).
"""
# The reference that left_out.txt is about, and what it has.
REFERENCE = {"version": "100121", "builtin": 686, "library": 1507, "flag": 180}


def run(command, program):
    result = subprocess.run(command, input=program, capture_output=True, text=True, timeout=300)
    found, state = set(), collections.defaultdict(list)
    for line in result.stdout.splitlines():
        if match := re.fullmatch(r"(builtin|flag|library)\((.*)\)", line):
            found.add((match[1], match[2]))
        elif match := re.fullmatch(r"(loaded|broken|absent|end)\((.*)\)", line):
            state[match[1]].append(match[2])
    if result.returncode or len(state["end"]) != 1:
        raise SystemExit(f"{command[0]} did not finish: {result.returncode}\n{result.stderr[-2000:]}")
    for library in state["broken"]:
        print(f"{Path(command[0]).name} cannot load {library}")
    return found, state


def plain(entries):
    return {(kind, name.replace("'", "")) for kind, name in entries}


root = subprocess.run([args.swipl, "-q", "-f", "none", "-g",
                       "absolute_file_name(swi(library),D,[file_type(directory)]),write(D)", "-t", "halt"],
                      capture_output=True, text=True, check=True).stdout
libraries = [path.relative_to(root).with_suffix("").as_posix()
             for part in ("", "dcg", "unicode", "lynx", "dialect", "dialect/xsb", "clp")
             for path in sorted(Path(root, part).glob("*.pl")) if path.stem not in ("INDEX", "MKINDEX")]
exports = "forall(member(L, [" + ",".join(f"'{name}'" for name in libraries) + "]), exports(L))"
swi, reference = run([args.swipl, "-q", "-f", "none", "-g",
                      "load_files(user,[stream(user_input),silent(true)]),go", "-t", "halt"],
                     f"{LIST}go :- builtins, flags, {exports}, end.\n")
asked = "".join(f"asked({name}).\n" for kind, name in sorted(swi) if kind == "builtin")
ours, state = run([args.cetta.resolve(), "--lang", "prolog", "--profile", "swi", "/dev/stdin"],
                  f"{LIST}{asked}go :- forall(asked(N, A), callable_here(N, A)), flags, {exports}, end.\n"
                  ":- initialization((go,halt)).\n")
totals = {"version": reference["end"][0]}
totals |= {kind: sum(k == kind for k, _ in swi) for kind in ("builtin", "library", "flag")}
broken = bool(state["broken"] or reference["broken"] or reference["absent"])
if totals != REFERENCE:
    print(f"The reference is {totals}, left_out.txt was made for {REFERENCE}")
swi, ours = plain(swi), plain(ours)
missing = swi - ours

left_out, reason, unused = {}, "", []
for line in Path(__file__).with_name("left_out.txt").read_text().splitlines():
    if line.startswith("# "):
        reason = line[2:]
    elif line.strip() and not line.startswith("%"):
        kind, _, names = line.partition(" ")
        for name in names.split():
            if kind == "library" and "," not in name:
                hits = {entry for entry in missing if entry[0] == kind and entry[1].startswith(name + ",")}
            else:
                hits = {entry for entry in missing if entry == (kind, name)}
            unused += [] if hits else [f"{kind} {name}"]
            left_out |= dict.fromkeys(hits, reason)

kinds = {"builtin": "built-in predicates", "library": "predicates of base libraries", "flag": "flags"}
for kind, title in kinds.items():
    of = lambda names: sorted(name for k, name in names if k == kind)
    rest = of(missing - set(left_out))
    print(f"{title}: {len(of(swi))} in SWI-Prolog, {len(of(swi & ours))} here,"
          f" {len(of(left_out))} left out, {len(rest)} missing")
    groups = collections.defaultdict(list)
    for name in rest:
        library, _, predicate = name.partition(",") if kind == "library" else ("", "", name)
        groups[library].append(re.sub(r",(\d+)$", r"/\1", predicate))
    for library, names in groups.items():
        print("   ", library + ":" if library else "", " ".join(names))
if args.list:
    for text in dict.fromkeys(left_out.values()):
        print(f"{text}: {sum(value == text for value in left_out.values())}")
for entry in unused:
    print(f"left_out.txt names {entry}, which is not missing")
raise SystemExit(bool(missing - set(left_out)) or bool(unused) or broken or totals != REFERENCE)
