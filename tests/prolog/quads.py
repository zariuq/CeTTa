"""Run a file of queries with their expected answers, as the editors of the
Prolog standard publish them for phrase/2,3:

    https://www.complang.tuwien.ac.at/ulrich/iso-prolog/phrase_quad.pl

An entry is a number, a query and what a conforming system answers. The bar
at the start of a line separates answers of which any one will do.

    14 ?- phrase(([a];[]),L).
          L = [a] ; L = [].

An answer is a disjunction of equations, true, false, throw(Ball) or the first
argument of error/2. The dots in an error stand for any term.
"""
import argparse
import re
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("cetta", type=Path)
parser.add_argument("quads", type=Path)
parser.add_argument("--profile", choices=["iso", "iso-strict", "swi"], default="iso")
args = parser.parse_args()

# The names of variables are shared between a query and its answers. Those of
# the runner begin with an underscore.
CHECK = r"""
quad(Found, Expected) :-
    ( Expected = raises(F) -> Found = error(E), ( E = error(G, _) -> true ; G = none ),
                              subsumes_term(F, G)
    ; Expected = throws(B) -> Found = error(E), E == B
    ; Expected = answers(S) -> Found = answers(T), subsumes_term(S, T), subsumes_term(T, S) ).
"""


def answer(text, names):
    text = " ".join(text.split())
    template = f"[{','.join(names)}]"
    if re.match(r"\w*_error\b", text):
        return f"_Want = raises({text.replace('...', '_')})"
    if text.startswith("throw("):
        return f"_Want = throws({text[6:-1]})"
    goal = "fail" if text == "false" else text
    return f"findall({template}, ({goal}), _All), _Want = answers(_All)"


def entries(text):
    for number, query, answers in re.findall(
            r"^(\w+)\s*\?- (.*?)\.\n(.*?)\.\n(?:\s*\n|\Z)", text, re.M | re.S):
        yield number, " ".join(query.split()), re.split(r"\n\s*\|\s", answers)


failed = total = 0
for number, query, answers in entries(args.quads.read_text()):
    names = sorted(set(re.findall(r"\b[A-Z]\w*", re.sub(r"'[^']*'", "", query))))
    tests = " ; ".join(f"({answer(a, names)}, quad(_Found, _Want))" for a in answers)
    program = (f"run :- catch((findall([{','.join(names)}], ({query}), _Got), _Found = answers(_Got)),"
               f" _Ball, _Found = error(_Ball)),\n    ( ( {tests} ) -> write(agrees)"
               f" ; write('found '), writeq(_Found) ), nl, halt.\n")
    result = subprocess.run([args.cetta.resolve(), "--lang", "prolog", "--profile", args.profile,
                             "/dev/stdin"], input=CHECK + program + ":- initialization(run).\n",
                            capture_output=True, text=True, timeout=30)
    total += 1
    if result.stdout != "agrees\n":
        failed += 1
        print(f"{number}: {query}\n    expected {' or '.join(' '.join(a.split()) for a in answers)}\n"
              f"    {(result.stdout + result.stderr).strip()}")
if not total:
    raise SystemExit("No entries found")
print(f"{total - failed} of {total} agree in {args.profile}")
raise SystemExit(failed > 0)
