"""What can be seen in the text of the kernel and of its driver, without running them.

    check_lean_text.py

For the files that are trusted: the kernel, its two tables and the driver, lib/lean_kernel.metta, lib/proof/LiteralLaws.metta,
lib/proof/StandardAxioms.metta and lib/lean_check.metta:

  one equation     No two equations of a function can match the same call. So no call leaves a second equation
                   pending while the first one changes something. Where heads would overlap there is one equation
                   with a case, whose first matching branch is taken.
  whole calls      Every call has as many arguments as the equations of the function.
  known calls      What is called is defined in these files, or the model of MeTTa in Lean knows it: the lists FORMS and MODEL
                   below, as they stand there. What the driver needs beyond that, for files, JSON, numerals and the way out,
                   stands in OUTSIDE, with the only functions that may call it.
  the protocol     The part of the driver under the heading "The protocol" has exactly the equations of PROTOCOL. They call
                   each other, the kernel, what the model knows, and the three functions of tests/lean/decoded.metta.
  no made calls    No expression that is evaluated has a variable at its head. So nothing that a file or a witness
                   says is ever called.
  counted queries  Every match stands in a collapse of its own, which is read by its number of answers. The two that
                   enumerate all answers are identified by their exact queries in COMPLETE.
  known variables  Every variable that is used was given a value before. So a call with known arguments has a known answer.

For the search, lean_search.metta and what it loads besides these files:

  only data        It names no space and no cell of the kernel or of the driver, defines no function of theirs, and calls
                   only those that change nothing (READS are computed from the text). The one function that both have
                   equations for is witness:next, and there the sources are different.

The same is asked first of some equations with one fault each, and these must be found.
"""
import argparse
from pathlib import Path
import sys

from check_lean_kernel import Atom, parse

# The forms that the model evaluates by itself (Mettapedia.Languages.MeTTa.PeTTa.Eval).
FORMS = {'let', 'let*', 'case', 'if', 'collapse', 'superpose', 'empty', 'quote', 'unique', 'match'}
# The operations that it knows (Mettapedia.Languages.MeTTa.PeTTa.StdLib.known).
EXACT_ARITY = {'/': 2, 'integer:shift-left': 2, 'integer:shift-right': 2, 'integer:bit-length': 1,
               'integer:and': 2, 'integer:or': 2, 'integer:xor': 2}
MODEL = set(EXACT_ARITY) | {'+', '-', '*', '%', '<', '<=', '>', '>=', '==', 'and', 'or', 'not', 'cons', 'size-atom', 'index-atom', 'new-space', 'add-atom',
         'remove-atom', 'get-atoms', 'match', 'get-state', 'change-state!', 'reverse', 'is-member', 'get-metatype', 'get-type',
         'str:byte-length', 'str:byte-slice', 'str:concat', 'str:join', 'str:from-codepoints', 'parse', 'cons-atom', 'union-atom',
         'sort-atom', 'msort', 'unique-atom', 'superpose'}
# What the driver needs of the world outside, and the only functions that use it.
OUTSIDE = {
    'json:parse': {'check:decoded'},            # the data of a line
    'str:is-all-in': {'check:numeral', 'check:safe-text'},  # digits for numerals, printable ASCII fast path for verdicts
    'str:string->number': {'check:numeral'},    # and its value
    'str:codepoint-values': {'check:code-points'},  # the characters of a string
    'fs:read-lines': {'check:file'},            # all lines of a file, or why it cannot be read
    'catch': {'witness:next', 'check:main-with', 'check:safe-text'},    # a line that is no expression, malformed UTF-8, or a fault that ends the run
    'repr': {'check:outcome'},                 # only the host exception kind in a failed verdict
    'println!': {'check:say'},                  # the verdict
    'system:exit': {'check:say'},               # and the status
}
# Of what the model knows, what has several answers, or stores something. The first is not used at all.
SEVERAL = {'superpose', 'unique', 'get-atoms', 'is-member'}
EFFECTS = {'add-atom', 'remove-atom', 'change-state!', 'new-space', 'println!', 'system:exit'}
KNOWN = FORMS | MODEL | set(OUTSIDE)
# A word of the tables that the kernel writes too: (lit N) is a literal in a statement. It is data, as every word is that has a
# large first letter. No file defines such a word, and the model does not know it.
DATA = {'lit'}
PROTOCOL = ['check:verdict', 'check:with-policy', 'check:empty-export', 'check:header', 'check:version', 'check:first', 'check:lines', 'check:end', 'check:proof', 'check:after', 'check:kind',
            'check:name', 'check:spelled', 'check:spelled-all']
# The queries whose whole answer is wanted, in any number.
# A file collects all extra assumptions. A search may consult all
# observed run lengths for one function and seed. Repeated still
# requires exactly one result for the specified length.
COMPLETE = {
    ('kernel:answer', '(match &kernel:assumptions (Assumption $c) $c)'),
    ('kernel:iterations', '(match &kernel:file (At "repeat" (Iteration $fn $w $n) $y) (Last $n $y))'),
}
# Functions with equations in the trusted files and in those of the search.
SHARED = {'witness:next'}


def variable(x):
    return isinstance(x, str) and x.startswith('$')


def variables(p):
    if isinstance(p, str):
        return [p] if variable(p) else []
    return [v for x in p for v in variables(x)]


# ---- Unification. An expression is a list, and (cons H T) is any list that is not empty.
def cells(p, tag):
    if isinstance(p, str):
        return tag + p if variable(p) else str(p)
    if len(p) == 3 and p[0] == 'cons':
        return (cells(p[1], tag), cells(p[2], tag))
    out = ()
    for x in reversed(p):
        out = (cells(x, tag), out)
    return out


def is_var(x):
    return isinstance(x, str) and x[1:2] == '$'


def value(x, s):
    while is_var(x) and x in s:
        x = s[x]
    return x


def unify(a, b, s):
    todo = [(a, b)]
    while todo:
        a, b = todo.pop()
        a, b = value(a, s), value(b, s)
        if a == b and not isinstance(a, tuple):
            continue
        if is_var(a):
            s[a] = b
        elif is_var(b):
            s[b] = a
        elif isinstance(a, tuple) and isinstance(b, tuple):
            if len(a) != len(b):
                return False
            todo += zip(a, b)
        else:
            return False
    return True


def overlap(p, q):
    return unify(cells(p, 'a'), cells(q, 'b'), {})


# ---- The files.
class File:
    def __init__(self, path, text=None):
        self.path, self.text = path, path.read_text() if text is None else text
        self.forms = parse(self.text)
        self.equations = [(q[1], q[2]) for q in self.forms if isinstance(q, list) and len(q) == 3 and q[0] == '=']


def name_of(head):
    return str(head[0]) if isinstance(head, list) else str(head)


class Check:
    def __init__(self):
        self.faults, self.counts = [], {}

    def fault(self, file, x, what):
        self.faults.append(f'{file.path.name}:{getattr(x, "line", 0)}: {what}')

    def count(self, what, n=1):
        self.counts[what] = self.counts.get(what, 0) + n


def shown(x):
    return str(x) if isinstance(x, str) else '(' + ' '.join(map(shown, x)) + ')'


def one_equation(files, c):
    """The heads of the equations of each function, over all these files."""
    heads = {}
    for f in files:
        for head, _ in f.equations:
            heads.setdefault(name_of(head), []).append((f, head))
    for name, hs in heads.items():
        c.count('functions')
        c.count('equations', len(hs))
        for i, (f, p) in enumerate(hs):
            for g, q in hs[:i]:
                c.count('pairs of equations')
                if len(p) == len(q) and overlap(p, q):
                    c.fault(f, p, f'{shown(p)} and {shown(q)} in {g.path.name} match the same call')
    for name, hs in heads.items():
        if name in DATA | KNOWN or name[0].isupper():
            c.fault(*hs[0], f'{name} is data or an operation, and has an equation here')
    return {name: {len(p) - 1 for _, p in hs} for name, hs in heads.items()}


class Walk:
    """One equation: calls, queries and variables."""

    def __init__(self, file, head, body, arities, c):
        self.file, self.name, self.arities, self.c = file, name_of(head), arities, c
        self.calls, self.effects = set(), set()
        self.walk(body, set(variables(head)), None)

    def fault(self, x, what):
        self.c.fault(self.file, x, f'{self.name}: {what}')

    def known(self, x, bound):
        if variable(x):
            self.c.count('uses of variables')
            if x not in bound:
                self.c.count('unbound variables')
                self.fault(x, f'{x} has no value here')

    def walk(self, e, bound, around):
        if isinstance(e, str):
            return self.known(e, bound)
        if not e:
            return
        h = e[0] if isinstance(e[0], str) else None
        if h == 'quote':
            for v in variables(e[1]):
                self.known(v, bound)
        elif h == 'let' and len(e) == 4:
            self.walk(e[2], bound, ('let', e[1]))
            self.walk(e[3], bound | set(variables(e[1])), None)
        elif h == 'let*' and len(e) == 3:
            b = set(bound)
            for p, x in e[1]:
                self.walk(x, b, ('let', p))
                b |= set(variables(p))
            self.walk(e[2], b, None)
        elif h == 'case' and len(e) == 3:
            self.walk(e[1], bound, ('case', e[2]))
            for p, x in e[2]:
                self.walk(x, bound | set(variables(p)), None)
        elif h == 'match':
            self.fault(e, f'{shown(e)} is not in a collapse of its own')
        elif h == 'collapse':
            self.collapse(e, bound, around)
        elif h in FORMS and not (h == 'if' and len(e) == 4 or h == 'empty' and len(e) == 1) and h not in SEVERAL:
            self.fault(e, f'{shown(e)[:60]} has the wrong number of parts')
        elif h == 'remove-atom':
            self.effects.add(str(h))
            self.known(e[1], bound)
        else:
            self.expression(e, bound)

    def collapse(self, e, bound, around):
        inner = e[1]
        if isinstance(inner, list) and inner and inner[0] == 'match' and len(inner) == 4:
            self.c.count('queries')
            _, space, pattern, answer = inner
            self.known(space, bound)
            inside = bound | set(variables(pattern))
            if isinstance(answer, list) and answer and (variable(answer[0]) or answer[0] in self.arities or answer[0] in KNOWN):
                self.fault(e, f'the answer {shown(answer)} of a query is a call')
            for v in variables(answer):
                self.known(v, inside)
            if not self.counted(around) and (self.name, shown(inner)) not in COMPLETE:
                self.fault(e, f'nothing asks how many answers {shown(inner)[:60]} has')
        else:
            self.walk(inner, bound, None)
            if not self.counted(around):
                self.fault(e, f'nothing asks how many answers {shown(inner)[:60]} has')

    @staticmethod
    def exact(p):
        """A pattern for no answer or for one."""
        return isinstance(p, list) and (not p or len(p) == 3 and p[0] == 'cons' and p[2] == [])

    def counted(self, around):
        if around is None:
            return False
        kind, p = around
        if kind == 'let':
            return self.exact(p)
        if kind == 'case':
            return all(self.exact(q[0]) or variable(q[0]) and q is p[-1] for q in p)
        return True

    def expression(self, e, bound):
        h = e[0]
        if variable(h):
            self.fault(e, f'{shown(e)[:60]} has a variable at its head')
        elif isinstance(h, str) and h in self.arities:
            self.c.count('calls')
            self.calls.add(str(h))
            if len(e) - 1 not in self.arities[h]:
                self.fault(e, f'{h} has {len(e) - 1} arguments here')
        elif isinstance(h, str) and h in KNOWN:
            self.c.count('calls')
            self.calls.add(str(h))
            if h in EXACT_ARITY and len(e) - 1 != EXACT_ARITY[h]:
                self.fault(e, f'{h} has {len(e) - 1} arguments here')
            if h in EFFECTS:
                self.effects.add(str(h))
            if h in SEVERAL:
                self.fault(e, f'{h} may have several answers')
            if h in OUTSIDE and self.name not in OUTSIDE[h]:
                self.fault(e, f'{h} belongs to the world outside, and only {", ".join(sorted(OUTSIDE[h]))} may use it')
        elif (isinstance(h, str) and h not in DATA and not h.startswith(('"', '&'))
              and not h.removeprefix('-').isdecimal() and (':' in h or not h[:1].isupper())):
            self.fault(e, f'{h} is not defined, and the model does not know it')
        for x in e[1:] if isinstance(h, str) else e:
            around = ('read', None) if h in ('kernel:only', '==', 'check:say') else None
            self.walk(x, bound, around)


def reach(start, calls):
    seen, todo = set(), list(start)
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            todo += calls.get(x, ())
    return seen


def protocol(driver, calls, c):
    """The equations under the heading of the protocol, and what they call."""
    start = driver.text.index('; ---- The protocol.')
    end = driver.text.index('\n; ---- ', start)
    inside = [name_of(head) for head, _ in driver.equations if start < head.start < end]
    outside = {name_of(head) for head, _ in driver.equations if not start < head.start < end}
    if inside != PROTOCOL or outside & set(inside):
        c.faults.append(f'{driver.path.name}: the protocol has the equations {" ".join(inside)}')
    given = File(Path(__file__).resolve().parents[1] / 'decoded.metta')
    stand_in = {name_of(head) for head, _ in given.equations}
    used = {x for f in inside for x in calls[f]} - set(inside)
    if not stand_in == {x for x in used if not x.startswith('kernel:') and x not in FORMS | MODEL}:
        c.faults.append(f'{driver.path.name}: the protocol uses {" ".join(sorted(used))}, and {given.path.name} gives {" ".join(sorted(stand_in))}')
    c.count('equations in the protocol', len(inside))


def loaded(path, seen):
    """The files that a file imports by its own relative paths."""
    for q in parse(path.read_text()):
        if isinstance(q, list) and q and q[0] == 'import!' and q[2].startswith('"'):
            p = (path.parent / q[2].strip('"')).resolve()
            if p not in seen:
                seen.append(p)
                loaded(p, seen)
    return seen


def atoms(x):
    if isinstance(x, str):
        yield x
    else:
        for y in x:
            yield from atoms(y)


def trusted(files, c):
    arities = one_equation(files, c)
    calls, effects = {}, {}
    for f in files:
        for head, body in f.equations:
            w = Walk(f, head, body, arities, c)
            calls.setdefault(w.name, set()).update(w.calls)
            effects.setdefault(w.name, set()).update(w.effects)
    return arities, calls, effects


# Right equations, and the same with one fault.
RIGHT = """
(= (pick $x) (case $x ((zero (get-state &cell)) ($_ 1))))
(= (write $x) (let $_ (change-state! &cell $x) $x))
(= (both $x) (let $y (pick $x) (write $y)))
(= (first (cons $x $_more)) $x)
(= (first ()) None)
(= (kind (Foo $x)) $x)
(= (kind (Bar $x)) (cons $x ()))
(= (look $k) (let (cons $x ()) (collapse (match &space (Entry $k $x) $x)) $x))
(= (kernel:iterations $fn $w)
  (collapse (match &kernel:file (At "repeat" (Iteration $fn $w $n) $y) (Last $n $y))))
(= (next-of $n) (+ $n 1))
(= (width $n) (integer:bit-length $n))
(= (half-even $n) (/ (- $n (% $n 2)) 2))
(= (find $k) (case (collapse (match &space (Entry $k $x) $x)) (((cons $x ()) $x) (() None))))
"""
FAULTS = [
    ('dropping the function key in the enumeration', '(Iteration $fn $w $n)', '(Iteration $_other $w $n)'),
    ('omitting the observed length', '(Last $n $y)', '(Last 1 $y)'),
    ('unknown punctuation', '(/ (- $n (% $n 2)) 2)', '(// (- $n (% $n 2)) 2)'),
    ('unknown arithmetic operator', '(+ $n 1)', '(++ $n 1)'),
    ('division without a divisor', '(/ (- $n (% $n 2)) 2)', '(/ $n)'),
    ('wrong bit length arity', '(integer:bit-length $n)', '(integer:bit-length $n 1)'),
    ('a fallback as an equation', '(= (first ()) None)', '(= (first $_) None)'),
    ('a list that is an expression too', '(= (kind (Bar $x)) (cons $x ()))', '(= (kind (cons $x $more)) (cons $x ()))'),
    ('an equation twice', '(= (first ()) None)', '(= (first ()) None)\n(= (first ()) Nothing)'),
    ('a query whose answers are alternatives', '(case (collapse (match &space (Entry $k $x) $x)) (((cons $x ()) $x) (() None)))',
     '(match &space (Entry $k $x) $x)'),
    ('a query that takes the first of many', '(((cons $x ()) $x) (() None))', '(((cons $x $_) $x) (() None))'),
    ('a call with an argument less', '(let $y (pick $x) (write $y))', '(let $y (pick) (write $y))'),
    ('a call of what is not defined', '(let $y (pick $x) (write $y))', '(let $y (peek $x) (write $y))'),
    ('a word that is data with an equation', '(= (first ()) None)', '(= (first ()) None)\n(= (None) 1)'),
    ('a call of what the model does not know', '(+ $n 1)', '(max $n 1)'),
    ('a file that is read somewhere', '(+ $n 1)', '(fs:read-lines $n)'),
    ('an operation with several answers', '(+ $n 1)', '(superpose $n)'),
    ('a list with a variable at its head', '(= (kind (Bar $x)) (cons $x ()))', '(= (kind (Bar $x)) ($x 1))'),
    ('a variable without a value', '(let $_ (change-state! &cell $x) $x)', '(let $_ (change-state! &cell $x) $y)'),
]


def examples():
    """The names of the faults that are not found, or of the right text if a fault is found there."""
    missed = []
    for what, a, b in [('nothing', '', '')] + FAULTS:
        c = Check()
        assert not a or RIGHT.count(a) == 1, what
        trusted([File(Path('example'), RIGHT.replace(a, b) if a else RIGHT)], c)
        if bool(c.faults) != bool(a):
            missed.append((what, c.faults))
    return missed


def main():
    argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter).parse_args()
    lib = Path(__file__).resolve().parents[3] / 'lib'
    c = Check()
    texts = [File(lib / f) for f in ('proof/LiteralLaws.metta', 'proof/StandardAxioms.metta', 'lean_kernel.metta', 'lean_check.metta')]
    arities, calls, effects = trusted(texts, c)
    protocol(texts[-1], calls, c)
    own = len(c.faults)
    # the search
    known = {f.path.resolve() for f in texts}
    search = [File(p) for p in [lib / 'lean_search.metta', *loaded(lib / 'lean_search.metta', [])] if p.resolve() not in known]
    search.append(File(lib / 'lean_replay.metta'))
    reads = {f for f in arities if not any(effects.get(x) or x in EFFECTS for x in reach([f], calls))}
    for f in search:
        used = {}
        for q in f.forms:
            for x in atoms(q):
                if x.startswith(('&kernel:', '&check:')):
                    c.fault(f, x, f'names {x}')
                if x.startswith(('kernel:', 'check:')) and x in arities:
                    used.setdefault(x, x)
        for head, _ in f.equations:
            n = name_of(head)
            if n in arities and n not in SHARED:
                c.fault(f, head, f'has an equation for {n}')
            if n in SHARED:
                for t in texts:
                    for other, _ in t.equations:
                        if name_of(other) == n and overlap(other, head):
                            c.fault(f, head, f'{shown(head)} and {shown(other)} match the same call')
        for x in used.values():
            c.count('functions of the kernel that the search calls')
            if x not in reads and x not in STARTS:
                c.fault(f, x, f'calls {x}, which changes something')
    for x in c.faults:
        print(x)
    print(', '.join(f'{n} {what}' for what, n in c.counts.items()))
    print(f'{own} faults in the kernel and the driver, {len(c.faults) - own} in the {len(search)} files of the witness providers')
    missed = examples()
    for what, found in missed:
        print(f'EXAMPLE: {what}: {found or "not found"}')
    print(f'{len(FAULTS)} examples with a fault, {len(missed)} judged wrongly')
    return bool(c.faults or missed)


# The search begins and ends a run with the driver's own functions, and keeps the lines of the file in a space of its own.
STARTS = {'check:with-policy', 'check:write', 'check:say'}

if __name__ == '__main__':
    sys.exit(main())
