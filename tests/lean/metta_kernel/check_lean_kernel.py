"""Tests of the Lean kernel in MeTTa, lib/lean_kernel.metta, and of its driver, lib/lean_check.metta.

    check_lean_kernel.py CETTA                     all tests: lean_kernel_*.metta, lean_check_*.metta, lean_search_*.metta
    check_lean_kernel.py CETTA --editions          require derivability decisions and also show procedural agreement
    check_lean_kernel.py CETTA --editions stock    additionally require the recorded procedural verdicts
    check_lean_kernel.py CETTA --broken            check each mutation by a counterexample, a source check or an explicit equivalence control
    check_lean_kernel.py CETTA --model PETTARUN    recorded messages to the kernel, and whole runs of the driver, on the model of
                                                   MeTTa and on CeTTa
    check_lean_kernel.py CETTA --arena DIR         require verification of good/ and nonacceptance of bad/ after replay
    add --require-refusal to --arena DIR          require an explicit replayed refusal for every bad/ file
    check_lean_kernel.py CETTA --export FILE ..    exports, decided with the proofs of the search; then what the search said is
                                                   replayed by the kernel and the driver alone, which must give the same verdict

What can be seen in the text alone is checked by check_lean_text.py.

The faults of --broken are made from the text: one condition is left out, or something that is computed is changed a little (a
scope, a comparison, a number, a level), or a space or a cell is not emptied at the start."""
import argparse
from collections import Counter
import concurrent.futures
import json
from pathlib import Path
import queue
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TESTS = HERE.relative_to(ROOT)
RECORDED = ['small', 'axioms', 'blocks', 'lets', 'nested', 'numbers', 'shapes']
# changes that change no result: which of two equal numbers is taken, going into a term in vain, and at which of the unused
# levels the variables for motives and minor premises stand. The type of a word is asked for in the model only under the first
# condition; the evaluator has an answer without it
SAME_RESULT = {
    ('kernel:do Number', 'not asked: (== (get-metatype $x) Grounded)'),
    ('kernel:do Text', 'not asked: (== (get-metatype $x) Grounded)'),
    # The identifier of a ground lookup is already fixed. Both readers
    # repeat it in their match and result templates. Rechecking it in
    # the caller makes no further restriction.
    ('kernel:byte-library', '(kernel:constant $pack): $pack may be another'),
    ('kernel:byte-library', '(kernel:inductive $pack): $pack may be another'),
    ('kernel:byte-library', '(kernel:constant $ctor): $ctor may be another'),
    ('kernel:larger', '(< $a $b): the other comparison'),
    ('kernel:do AtLeast', '(<= $k $m): the other comparison'),
    # same-joins depends only on the two levels. In a split branch it
    # already returned false on these very arguments. Repeating that
    # question under nonempty signs can only repeat the same answer.
    ('kernel:same-split', 'not asked: (== $signs ())'),
    ('kernel:change Close', '(<= $n $m): the other comparison'),
    ('kernel:change Put', '(<= $n $m): the other comparison'),
    ('kernel:value', '(< $m $n): the other comparison'),
    # Both branches of truncated subtraction give zero at equality.
    ('kernel:literal-disagrees', '(< $u $v): the other comparison'),
    # At exactly the magnitude length the natural shift already gives zero.
    # Book.Arithmetic.shift_boundary proves the two answers agree.
    ('kernel:value', '(<= (integer:bit-length $m) $n): the other comparison'),
    ('kernel:generated', '(+ $np $nt): only the first'),
    ('kernel:generated', '(+ $np $nt): only the second'),
    ('kernel:generated', '(+ $n $nt): only the first'),
    ('kernel:generated', '(+ $n $nt): only the second'),
}
# In the driver: a number has one name and a line one text, of a text one thing is read, and the kernel hears no end while
# something is left to be proved
SAME_RESULT_DRIVER = {
    # check:version matches the original header against the same singleton
    # "meta" pattern before check:header can select a format.
    ('check:header', '$header: "meta" may be another'),
    ('check:after', 'the end is taken from the source'),
    ('check:spelled', '(collapse (match &kernel:pairs (Pair $a $b $c) (Pair $a $b))): () may be another'),
    ('witness:next', '(collapse (match &check:written (Line $i $x) $x)): () may be another'),
    ('witness:next', '(collapse (catch (parse $text))): () may be another'),
}


# ---- The text of the kernel as expressions that know their places in it.
class Node(list):
    start = end = line = 0


class Atom(str):
    def __new__(cls, text, start, line):
        a = str.__new__(cls, text)
        a.start, a.end, a.line = start, start + len(text), line
        return a


def files():
    return ['lib/lean_kernel.metta', 'lib/petta/str.metta', 'lib/petta/integer.metta',
            'lib/proof/LiteralLaws.metta', 'lib/proof/StandardAxioms.metta']


def parse(text):
    top = []
    stack = [top]
    i, line = 0, 1
    while i < len(text):
        c = text[i]
        if c == '\n':
            line += 1
            i += 1
        elif c.isspace():
            i += 1
        elif c == ';':
            while i < len(text) and text[i] != '\n':
                i += 1
        elif c == '(':
            n = Node()
            n.start, n.line = i, line
            stack[-1].append(n)
            stack.append(n)
            i += 1
        elif c == ')':
            stack.pop().end = i + 1
            i += 1
        else:
            j = i + 1
            if c == '"':
                while text[j] != '"':
                    j += 2 if text[j] == '\\' else 1
                j += 1
            else:
                while j < len(text) and not text[j].isspace() and text[j] not in '()"':
                    j += 1
            stack[-1].append(Atom(text[i:j], i, line))
            i = j
    return top


def is_variable(x):
    return isinstance(x, str) and x.startswith('$')


def variables(p):
    if isinstance(p, str):
        return [p] if is_variable(p) else []
    return [v for x in p for v in variables(x)]


class Faults:
    def __init__(self, text):
        self.text, self.found, self.count = text, [], 0
        for q in parse(text):
            if isinstance(q, str) or not q or q[0] != '=':
                continue
            head, body = q[1], q[2]
            self.name = head[0] if isinstance(head, list) else head
            if self.name in ('kernel:do', 'kernel:derive', 'kernel:answer', 'kernel:change', 'kernel:facts'):
                self.name += ' ' + (head[1] if isinstance(head[1], str) else str(head[1][0]))
            self.start(head, body)

    def source(self, x):
        return self.text[x.start:x.end]

    def shown(self, x, n=80):
        return ' '.join(self.source(x).split())[:n]

    def add(self, x, new, what):
        self.found.append((x.line, self.name, what, self.text[:x.start] + new + self.text[x.end:]))


# Faults of the driver that are no condition left out: what it must not say to the kernel, and what it must not say itself.
OTHER_FAULTS = [
    ('lean_kernel', 'kernel:do Ground', 'an arbitrary numeral must be zero',
     '(integer:xor $x $x)', '$x'),
    ('lean_kernel', 'kernel:do Ground', 'every numeric token is an integer',
     '(integer:xor $x $x)', '0'),
    ('lean_kernel', 'kernel:do Ground', 'floating subtraction can raise',
     '(integer:xor $x $x)', '(- $x $x)'),
    ('lean_kernel', 'kernel:value', 'or in place of and', '(integer:and $m $n)', '(integer:or $m $n)'),
    ('lean_kernel', 'kernel:value', 'xor in place of or', '(integer:or $m $n)', '(integer:xor $m $n)'),
    ('lean_kernel', 'kernel:value', 'and in place of xor', '(integer:xor $m $n)', '(integer:and $m $n)'),
    ('lean_kernel', 'kernel:shift-at-width', 'ignore the requested width',
     '(== (+ (integer:bit-length $d) $n) $width)', 'true'),
    ('lean_kernel', 'kernel:value', 'shift left the wrong way',
     '(integer:shift-left $m $n)', '(integer:shift-right $m $n)'),
    ('lean_kernel', 'kernel:value', 'shift right the wrong way',
     '(integer:shift-right $m $n)', '(integer:shift-left $m $n)'),
    ('lean_kernel', 'kernel:value', 'bit count in place of floor of logarithm',
     '(- (integer:bit-length $n) 1)', '(integer:bit-length $n)'),
    ('lean_kernel', 'kernel:do Operand', 'a result cites the left endpoint',
     '((Proved $_s $_a $b $_t) (kernel:raw $i))', '((Proved $_s $b $_a $_t) (kernel:raw $i))'),
    ('lean_kernel', 'kernel:derive SuccessorFrom', 'use zero instead of the selected operand',
     '(kernel:derive (Successor $n))))', '(kernel:derive (Successor 0))))'),
    ('lean_kernel', 'kernel:derive ComputeFrom', 'use a different licence',
     '(kernel:derive (Compute $i $ns))))', '(kernel:derive (Compute 999999999 $ns))))'),
    ('lean_kernel', 'kernel:derive ComputeFrom', 'reverse the selected operands',
     '(kernel:derive (Compute $i $ns))))', '(kernel:derive (Compute $i (reverse $ns)))))'),
    ('lean_check', 'check:verdict', 'the kernel is not started', '(let $_ (kernel:start)', '(let $_ ()'),
    ('lean_check', 'check:header', 'the version is ignored', '(check:version $header)', '"3.1.0"'),
    ('lean_check', 'check:end', 'a file without a declaration is verified', '(if (== $n 0) (Refused 0 End)', '(if false (Refused 0 End)'),
    ('lean_check', 'check:end', 'the assumptions are not named', '($_ (Refused $n End))))))', '($_ (Refused $n End))))))\n(= (kernel:hear End) (Assuming ()))'),
    ('lean_check', 'check:after', 'a record is taken from the source', '((Types $_lines) (kernel:hear', '((Record $_r) (let $_n (kernel:hear $witness) $goal)) ((Types $_lines) (kernel:hear'),
    ('lean_check', 'check:after', 'the end is taken from the source', '((Types $_lines) (kernel:hear', '(End (let $_n (kernel:hear End) $goal)) ((Types $_lines) (kernel:hear'),
    ('lean_check', 'check:after', 'anything else is passed over', '((Proof $_type $_value $_lets) (kernel:hear $witness))', '((Proof $_type $_value $_lets) (kernel:hear $witness)) ($_else $goal)'),
    ('lean_check', 'check:after', 'a step need not be answered', '(let $_line (kernel:hear $witness) $goal)', '(let $_line (collapse (kernel:hear $witness)) $goal)'),
    ('lean_check', 'check:proof', 'a source may have several answers', '(kernel:only (collapse (witness:next $source $goal)))', '(witness:next $source $goal)'),
    ('lean_check', 'check:lines', 'an unproved declaration is passed over', '($_ (Unproved $n (check:kind $goal) (check:name $goal)))', '($_ (check:lines $more $n $source))'),
    ('lean_check', 'check:lines', 'a line that cannot be read is passed over', '($_ (Refused $n $line))))))))', '($_ (check:lines $more $n $source))))))))'),
    ('lean_check', 'check:file', 'a file that cannot be read is empty', '(Unread $path $why)', '(Lines ())'),
    ('lean_check', 'check:replay', 'old witnesses are kept', '($_none (remove-atom &check:written (Line $_i $_text)))', '($_none ())'),
    ('lean_kernel', 'kernel:quotient', 'a record of the quotient may be said twice', '(() (collapse (kernel:at "quot" $kind)))', '($_twice ())'),
    ('lean_kernel', 'kernel:derive Sort', 'the first level is not looked at', '($_l (kernel:do HasParam $l)) ($_m', '($_m'),
    ('lean_kernel', 'kernel:derive Sort', 'the second level is not looked at', ' ($_m (kernel:do HasParam $m))', ''),
    ('lean_kernel', 'kernel:derive Const', 'the first levels are not looked at', '(($_ls (kernel:each HasParam $ls)) ($_ms', '(($_ms'),
    ('lean_kernel', 'kernel:derive Const', 'the second levels are not looked at', ' ($_ms (kernel:each HasParam $ms))', ''),
    ('lean_kernel', 'kernel:derive Equation', 'the levels are not looked at', '(($_ls (kernel:each HasParam $ls))\n          ($c', '(($c'),
    ('lean_kernel', 'kernel:quotient', 'a part before the quotient', '(let true (kernel:do Installed Quotient) Stored)', 'Stored'),
    ('lean_kernel', 'kernel:quotient', 'a refused record is remembered', """(() (get-state &kernel:claims))
          (() (collapse (kernel:at "quot" $kind)))""", """(() (collapse (kernel:at "quot" $kind)))
          ($_once (add-atom &kernel:file (At "quot" $kind $c))) (() (get-state &kernel:claims))"""),
    ('lean_kernel', 'kernel:quotient', 'the quotient is not said to be accepted', '(let $_facts (kernel:declare (kernel:quotient-facts)) Accepted)', '(let $_facts (kernel:declare (kernel:quotient-facts)) Stored)'),
    ('lean_kernel', 'kernel:answer Laws', 'the truth values are not asked for', '(if (== $f None) (kernel:every Standard (("Bool" "true") ("Bool" "false")))', '(if (== $f None) true'),
]


def others(name, text):
    """The faults of OTHER_FAULTS in this text."""
    found = []
    for file, function, what, old, new in OTHER_FAULTS:
        if file == name:
            assert text.count(old) == 1, (function, what, text.count(old))
            found.append((text[:text.index(old)].count('\n') + 1, function, what, text.replace(old, new)))
    return found


class Conditions(Faults):
    """The text without one of its conditions."""

    def start(self, head, body):
        self.pattern(head, set(), 'head', constants=False)
        self.walk(body, set(variables(head)))

    def fresh(self):
        self.count += 1
        return '$_other%d' % self.count

    def pattern(self, p, bound, where, constants=True, top=True):
        """A variable that is bound already and a constant ask for equality."""
        if isinstance(p, str):
            if is_variable(p):
                if p in bound and p != '$_':
                    self.add(p, self.fresh(), f'{where}: {p} may be another')
                bound.add(p)
            elif constants and not top:
                self.add(p, self.fresh(), f'{where}: {p} may be another')
        elif not p:
            if constants and not top:
                self.add(p, self.fresh(), f'{where}: () may be another')
        else:
            for i, x in enumerate(p):
                if i or not isinstance(x, str) or is_variable(x):
                    self.pattern(x, bound, where, constants, False)

    def binding(self, p, e, bound):
        vs = variables(p)
        if isinstance(p, str) and not is_variable(p) or isinstance(p, list) and not p:
            t = p if isinstance(p, str) else '()'
            self.add(e, t, f'no condition {t} = {self.shown(e, 70)}')
        elif isinstance(p, list) and vs and all(v.startswith('$_') for v in vs):
            # nothing of it is used: it is there for its form
            self.found.append((p.line, self.name, f'no condition {self.shown(p)} = {self.shown(e, 70)}',
                               self.text[:p.start] + self.fresh() + ' ()' + self.text[e.end:]))
        else:
            self.pattern(p, set(bound), self.shown(e, 70))

    def walk(self, e, bound):
        if isinstance(e, str) or not e:
            return
        h = e[0]
        if h == 'let' and len(e) == 4:
            self.walk(e[2], bound)
            self.binding(e[1], e[2], bound)
            self.walk(e[3], bound | set(variables(e[1])))
        elif h == 'let*' and len(e) == 3:
            b = set(bound)
            for q in e[1]:
                self.walk(q[1], b)
                self.binding(q[0], q[1], b)
                b |= set(variables(q[0]))
            self.walk(e[2], b)
        elif h == 'case' and len(e) == 3:
            self.walk(e[1], bound)
            for q in e[2]:
                self.pattern(q[0], set(bound), 'case', constants=False)
                self.walk(q[1], bound | set(variables(q[0])))
                if isinstance(q[1], list) and q[1] == ['empty'] and q is not e[2][-1]:
                    self.add(q, '', f'case {self.shown(e[1], 50)}: {self.shown(q[0], 30)} is let through')
        elif h == 'if' and len(e) == 4:
            c, a, b = e[1:]
            for x, y in ((a, b), (b, a)):
                if isinstance(x, list) and x == ['empty']:
                    self.add(e, self.source(y), f'no condition {self.shown(c, 70)}')
            if b == 'false':
                self.add(e, self.source(a), f'not asked: {self.shown(c, 70)}')
                if a != 'true':
                    self.add(a, 'true', f'not asked: {self.shown(a, 70)}')
            elif a == 'false':
                self.add(e, self.source(b), f'not asked: not {self.shown(c, 70)}')
                if b != 'true':
                    self.add(b, 'true', f'not asked: {self.shown(b, 70)}')
            for x in e[1:]:
                self.walk(x, bound)
        elif h != 'match':
            for x in e:
                self.walk(x, bound)


class Changes(Faults):
    """The text with something computed a little differently."""

    def start(self, _head, body):
        self.visit(body)

    def visit(self, e):
        if isinstance(e, str) or not e or e[0] == 'quote':
            return
        h = e[0] if isinstance(e[0], str) else None
        short = self.shown(e)
        if h in ('kernel:join', 'kernel:append', 'kernel:larger', 'kernel:either') and len(e) == 3:
            self.add(e, self.source(e[1]), f'{short}: only the first')
            self.add(e, self.source(e[2]), f'{short}: only the second')
        elif h == 'Proved' and len(e) == 5 and self.name.startswith('kernel:derive') and isinstance(e[1], str):
            self.add(e[1], '()', f'{short}: rests on nothing')
        elif h == 'cons' and len(e) == 3 and isinstance(e[1], list) and e[1] and e[1][0] == 'Free':
            self.add(e, self.source(e[2]), f'{short}: without the first')
            self.add(e, '(' + self.source(e[1]) + ')', f'{short}: only the first')
        elif h in ('<', '<='):
            self.add(e[0], '<=' if h == '<' else '<', f'{short}: the other comparison')
        elif h in ('+', '-') and len(e) == 3:
            self.add(e, self.source(e[1]), f'{short}: only the first')
            if h == '+' and self.source(e[2]) != '1':
                self.add(e, self.source(e[2]), f'{short}: only the second')
        elif h == 'Succ' and len(e) == 2:
            self.add(e, self.source(e[1]), f'{short}: the level itself')
        elif h == 'IMax' and len(e) == 3:
            self.add(e[0], 'Max', f'{short}: Max')
        elif h == 'kernel:image' and len(e) == 3:
            self.add(e, self.source(e[2]), f'{short}: not done')
        elif h == 'kernel:sort-of':
            self.add(e, 'Zero', f'{short}: no sort is asked for')
        elif h == 'remove-atom' and len(e) == 3 or h == 'change-state!' and self.name == 'kernel:start':
            self.add(e, 'true', f'{short}: not done')
        for x in e:
            self.visit(x)


# ---- Running.
def repeated_call(head, body):
    """Flag direct recursion on unchanged arguments or an undrained queue.

    Case analysis can give the same input a new name. Only a variable
    pattern for the whole scrutinee is an alias. Matching a constructor
    and recursing on one field is a different call.
    """
    def subst(e, aliases):
        if isinstance(e, str):
            return aliases.get(e, e)
        return [subst(part, aliases) for part in e]

    def visit(e, aliases):
        if not isinstance(e, list) or not e or e[0] == 'quote':
            return False
        if e[0] == 'case' and len(e) == 3:
            source = subst(e[1], aliases)
            for pattern, branch in e[2]:
                inner = aliases
                if is_variable(pattern) and pattern != '$_' and pattern not in bound:
                    inner = {**aliases, pattern: source}
                if visit(branch, inner):
                    return True
            return visit(e[1], aliases)
        if e[0] == 'let' and len(e) == 4:
            return visit(e[2], aliases) or visit(e[3], aliases)
        if e[0] == 'let*' and len(e) == 3:
            inner = dict(aliases)
            for pattern, rhs in e[1]:
                if visit(rhs, inner):
                    return True
                # Appending to the tail retains the entire pending queue.
                # A call must consume a prefix or change another argument
                # such as the set of already discovered containers.
                if (is_variable(pattern) and pattern not in bound and isinstance(rhs, list)
                        and len(rhs) == 3 and rhs[0] == 'kernel:append'
                        and is_variable(rhs[1]) and rhs[1] in bound):
                    inner[pattern] = rhs[1]
            return visit(e[2], inner)
        if e[0] == head[0] and subst(e, aliases) == head:
            return True
        return any(visit(part, aliases) for part in e)

    bound = set(variables(head))
    return isinstance(head, list) and head and '$_' not in bound and visit(body, {})


def fixed_guard(head, body):
    """Report a recursive let whose numeric comparison never changes.

    A changing accumulator is insufficient if the variables in the
    comparison are passed back unchanged. Restrict this source check to
    an immediate recursive demand in the branch of a pure comparison.
    """
    if not (isinstance(head, list) and all(is_variable(x) for x in head[1:])
            and isinstance(body, list) and len(body) == 4 and body[0] == 'if'):
        return False
    guard = body[1]
    if not (isinstance(guard, list) and len(guard) == 3 and guard[0] in ('<', '<=')
            and all(is_variable(x) and x in head[1:] for x in guard[1:])):
        return False
    for branch in body[2:]:
        if not (isinstance(branch, list) and len(branch) == 4 and branch[0] == 'let'):
            continue
        call = branch[2]
        if (isinstance(call, list) and len(call) == len(head) and call[0] == head[0]
                and all(call[head.index(x)] == x for x in guard[1:])):
            return True
    return False


def recursion_issues(text):
    """Report source violations separately from verdict differences."""
    return [q.line for q in parse(text)
            if isinstance(q, list) and len(q) == 3 and q[0] == '=' and (repeated_call(q[1], q[2]) or fixed_guard(q[1], q[2]))]


def unbound_uses(path, source):
    """Apply the kernel's existing lexical check to mutated patterns."""
    from check_lean_text import Check, File, Walk
    file, report = File(Path(path), source), Check()
    for head, body in file.equations:
        Walk(file, head, body, {}, report)
    return report.counts.get('unbound variables', 0)


MINIMUM = {
    'lean_kernel_bytes': 50, 'lean_kernel_permissions': 63,
    'lean_kernel_numeric_inputs': 40, 'lean_kernel_parameter_binding': 4,
    'lean_kernel_universe_names': 22, 'lean_kernel_parameter_scope': 10,
    'lean_kernel_admission': 17, 'lean_kernel_restart': 8, 'lean_check_messages': 35,
    'lean_kernel_axioms': 1, 'lean_kernel_blocks': 104, 'lean_kernel_declarations': 76, 'lean_kernel_deferred': 22,
    'lean_kernel_forged': 49, 'lean_kernel_lets': 1, 'lean_kernel_levels': 13,
    'lean_kernel_library': 84, 'lean_kernel_literals': 271, 'lean_kernel_nested': 1,
    'lean_kernel_numbers': 967, 'lean_kernel_records': 43, 'lean_kernel_refutations': 149, 'lean_kernel_rules': 93,
    'lean_kernel_scopes': 29, 'lean_kernel_small': 1, 'lean_kernel_structures': 68,
    'lean_kernel_terms': 506, 'lean_kernel_warm': 18, 'lean_check_boundary': 77,
    'lean_check_reading': 81, 'lean_search_data': 15,
}


def checked(command, **more):
    return subprocess.run([str(x) for x in command], capture_output=True, text=True, check=True, **more)


def test_files(root, start='lean_kernel'):
    paths = sorted(p for p in (root / TESTS).glob(start + '_*.metta') if p.name != 'lean_kernel_writer.metta')
    missing = {n for n in MINIMUM if n.startswith(start + '_')} - {p.stem for p in paths}
    if missing:
        raise ValueError(f'missing suites {sorted(missing)}')
    return paths


def result(out, name):
    """Distinguish a reported counterexample from an incomplete test."""
    summaries = re.findall(r'^\(Summary \S+ right (\d+) wrong (\d+)\)$', out, re.M)
    if len(summaries) != 1:
        raise ValueError(f'{name} produced {len(summaries)} summaries')
    right, wrong = map(int, summaries[0])
    if right + wrong < MINIMUM.get(name, 1):
        raise ValueError(f'{name} reported only {right + wrong} tests')
    if wrong:
        w = re.search(r'^\(Wrong (.{1,120})', out, re.M)
        return right, w.group(1) if w else 'wrong'
    return right, None


def run_test(cetta, root, path, seconds=None):
    p = checked([cetta, '--lang', 'petta', path.relative_to(root)], cwd=root, timeout=seconds)
    return result(p.stdout, path.stem)


def some_files(cetta, folder):
    """What the tests need: an engine beside its own library, and all that the tests read."""
    shutil.copy2(cetta, folder / 'cetta')
    shutil.copytree(ROOT / 'lib', folder / 'lib')
    shutil.copytree(HERE, folder / TESTS)


def broken(cetta, jobs, only, timeout):
    """Faults in the driver are to be noticed by its own tests. Those in the kernel may also be noticed by these, after the
    tests of the kernel: whether a file begins with nothing is asked there."""
    ok = True
    for name, starts, same_result in (('lean_kernel', ('lean_kernel', 'lean_check'), SAME_RESULT), ('lean_check', ('lean_check',), SAME_RESULT_DRIVER)):
        if only and only != name:
            continue
        path = f'lib/{name}.metta'
        text = (ROOT / path).read_text()
        conditions, changes = Conditions(text).found, Changes(text).found + others(name, text)
        print(f'{name}: {len(conditions)} without a condition, {len(changes)} with a change', flush=True)
        left = []
        repeated = recursion_issues(text)
        if repeated:
            raise ValueError(f'{path} fails the recursion check on lines {repeated}')
        if unbound_uses(path, text):
            raise ValueError(f'{path} uses unbound variables before mutation')
        with tempfile.TemporaryDirectory() as t:
            roots = queue.Queue()
            for k in range(jobs):
                (Path(t) / str(k)).mkdir()
                some_files(cetta, Path(t) / str(k))
                roots.put(Path(t) / str(k))
            right = {}
            for start in starts:
                for p in test_files(Path(t) / '0', start):
                    count, wrong = run_test(Path(t) / '0' / 'cetta', Path(t) / '0', p, timeout)
                    if wrong:
                        raise ValueError(f'{p.name} failed before mutation: {wrong}')
                    right[p.name] = count

            def noticed(fault):
                if recursion_issues(fault[3]):
                    return 'static recursion check', []
                if unbound_uses(path, fault[3]):
                    return 'static scope check', []
                root = roots.get()
                try:
                    (root / path).write_text(fault[3])
                    incomplete = []
                    suites = [p for s in starts for p in test_files(root, s)]
                    # Probe fresh state and isolated messages before a bad
                    # initialization can abort an entire document.
                    first = ('lean_kernel_restart', 'lean_check_messages', 'lean_kernel_numeric_inputs')
                    suites.sort(key=lambda p: first.index(p.stem) if p.stem in first else len(first))
                    for p in suites:
                        try:
                            n, wrong = run_test(root / 'cetta', root, p, timeout)
                        except (subprocess.SubprocessError, ValueError) as exc:
                            incomplete.append(f'{p.name} ({exc})')
                            continue
                        if wrong:
                            return 'counterexample', incomplete
                        if n != right[p.name]:
                            incomplete.append(f'{p.name} changed test count to {n}')
                    return None, incomplete
                finally:
                    roots.put(root)

            faults = conditions + changes
            totals = {}
            with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
                for fault, (seen, incomplete) in zip(faults, pool.map(noticed, faults)):
                    line, function, what, _ = fault
                    if incomplete:
                        print(f'line {line} {function}: {what}, {len(incomplete)} incomplete, first {incomplete[0]}', flush=True)
                    if not seen:
                        if incomplete:
                            seen = 'inconclusive'
                        elif (function, what) in same_result:
                            seen = 'same result'
                        else:
                            seen = 'not noticed'
                    if seen != 'counterexample':
                        print(f'{seen}: line {line}, {function}: {what}', flush=True)
                    totals[seen] = totals.get(seen, 0) + 1
                    if seen in ('inconclusive', 'not noticed'):
                        left.append(fault)
        print(f'{name}: {len(faults)} mutations, {totals}', flush=True)
        ok = ok and not left
    return ok


def on_the_model(cetta, pettarun):
    """The same answers from the model of MeTTa, message by message. It runs the files of the kernel as they are."""
    ok = True
    for name in RECORDED:
        said = [re.fullmatch(r'!\(again (.*)\)', l) for l in (HERE / f'data/{name}.metta').read_text().splitlines()]
        requests = ['(kernel:start)'] + [f'(kernel:hear {m.group(1)})' for m in said if m] + ['(kernel:hear End)']
        with tempfile.TemporaryDirectory() as t:
            t = Path(t)
            (t / 'requests').write_text('\n'.join(requests) + '\n')
            (t / 'requests.metta').write_text(''.join(f'!{r}\n' for r in requests))
            kernel, *libraries, laws, axioms = (ROOT / f for f in files())
            replies = checked([cetta, '--lang', 'petta', kernel, t / 'requests.metta'], cwd=ROOT).stdout.splitlines()
            startup = ['true'] * (len(libraries) + 2)
            if replies[:len(startup)] != startup:
                raise ValueError(f'{name}: kernel imports failed')
            a = replies[len(startup):]
            b = checked([pettarun, 'requests', t / 'requests', 100000000, laws, axioms, kernel],
                        cwd=ROOT).stdout.splitlines()
        b = [re.sub(r'\bFalse\b', 'false', re.sub(r'\bTrue\b', 'true', l)) for l in b]
        equal = sum(x == y for x, y in zip(a, b))
        print(f'{name}: {len(requests)} messages, {equal} equal answers', flush=True)
        ok = ok and equal == len(requests) == len(a) == len(b)
    return driver_on_the_model(cetta, pettarun) and ok


def protocol():
    """The protocol of the driver, as it stands in its file: the part under this heading."""
    text = (ROOT / 'lib/lean_check.metta').read_text()
    start = text.index('; ---- The protocol.')
    return text[start:text.index('\n; ---- ', start) + 1]


FIRST = '(JsonObject ((JsonPair "meta" (JsonObject ((JsonPair "format" (JsonObject ((JsonPair "version" "3.1.0")))))))))'


def driver_on_the_model(cetta, pettarun):
    """The verdict of check:verdict on a file, and on what is left of it when something is missing or said twice. The protocol
    is taken from the driver as it is, and tests/lean/decoded.metta gives the three functions that stand for the world outside."""
    ok = True
    decoded = HERE.parent / 'decoded.metta'
    for name in ['small', 'axioms', 'blocks', 'lets']:
        said = [m.group(1) for m in (re.fullmatch(r'!\(again (.*)\)', l) for l in (HERE / f'data/{name}.metta').read_text().splitlines()) if m]
        records = [FIRST] + [x[len('(Record '):-1] for x in said if x.startswith('(Record ')]
        steps = [x for x in said if not x.startswith('(Record ')]
        half, some = len(records) // 2, len(steps) // 2
        runs = [(records, steps), (records[:1], steps), (records[:half], steps), (records[:half] + records[half + 1:], steps),
                (records[:half + 1] + records[half:], steps), (records, steps[:some]), (records, steps[:some] + steps[some + 1:]),
                (records, steps[:some + 1] + steps[some:]), (records, steps[:some] + ['End'] + steps[some:]),
                (records, steps[:some] + ['(Record (JsonObject ((JsonPair "in" 99999) (JsonPair "num" (JsonObject ((JsonPair "i" 1) (JsonPair "pre" 0)))))))'] + steps[some:])]
        requests = [f'(check:verdict ({" ".join(r)}) (Says ({" ".join(w)})))' for r, w in runs]
        with tempfile.TemporaryDirectory() as t:
            t = Path(t)
            (t / 'requests').write_text('\n'.join(requests) + '\n')
            (t / 'run.metta').write_text(''.join(f'!(println! {r})\n' for r in requests))
            (t / 'protocol.metta').write_text(protocol())
            kernel, *_, laws, axioms = (ROOT / f for f in files())
            a = checked([cetta, '--lang', 'petta', '--no-results', kernel, t / 'protocol.metta', decoded, t / 'run.metta'], cwd=ROOT).stdout.splitlines()
            b = checked([pettarun, 'requests', t / 'requests', 100000000, laws, axioms, kernel, t / 'protocol.metta', decoded],
                        cwd=ROOT).stdout.splitlines()
        a, b = ([re.sub(r'\bFalse\b', 'false', re.sub(r'\bTrue\b', 'true', l)) for l in x] for x in (a, b))
        equal = sum(x == y for x, y in zip(a, b))
        good = sum(x.startswith('(Verified') for x in a)
        print(f'{name}: {len(runs)} runs of the driver, {equal} equal verdicts, {good} verified', flush=True)
        ok = ok and equal == len(runs) == len(a) == len(b) and 0 < good < len(runs)
    return ok


def verdict(cetta, program):
    p = subprocess.run([cetta, '--lang', 'petta', '--no-results', '-e', program], capture_output=True, text=True, errors='replace', cwd=ROOT)
    return p.stdout.splitlines() or [p.stderr.strip()[-200:]], p.returncode


def release_round_trips(cetta):
    """Check a proof stream again in a fresh process, then change its theorem."""
    # P : Prop, p : P, pCopy : P := p. Exactly P and p are assumptions.
    records = [
        {"in": 1, "str": {"pre": 0, "str": "P"}},
        {"ie": 0, "sort": 0},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"in": 2, "str": {"pre": 0, "str": "p"}},
        {"ie": 1, "const": {"name": 1, "us": []}},
        {"axiom": {"name": 2, "levelParams": [], "type": 1, "isUnsafe": False}},
        {"ie": 2, "const": {"name": 2, "us": []}},
        {"in": 3, "str": {"pre": 0, "str": "pCopy"}},
        {"thm": {"all": [3], "name": 3, "levelParams": [], "type": 1, "value": 2}},
    ]
    expected = '(Verified 3 (Assuming (("P") ("p"))))'
    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder) / 'declarations.ndjson'
        proof = Path(folder) / 'proofs'
        export = json.dumps(str(source))
        witness = json.dumps(str(proof))
        search = f'!(import! &self "lib/lean_search.metta") !(search:main {export} 155000 true)'
        replay = f'!(import! &self "lib/lean_check.metta") !(check:main {export} {witness})'
        for release, fmt in (('4.36.0', '3.1.0'), ('4.37.0', '3.1.0'),
                             ('4.37.1', '3.1.0'), ('4.38.0-rc1', '3.2.0')):
            header = {"meta": {"format": {"version": fmt}, "lean": {"version": release}}}
            def write(rows):
                source.write_text(''.join(json.dumps(row) + '\n' for row in [header, *rows]))
            write(records)
            lines, status = verdict(cetta, search)
            if status != 0 or lines[-1] != expected:
                raise ValueError(f'{release} search: {status}, {lines[-1]}')
            proof.write_text('\n'.join(lines) + '\n')
            if verdict(cetta, replay) != ([expected], 0):
                raise ValueError(f'{release}: correct proof failed replay')
            changed = {"thm": dict(records[-1]["thm"], value=1)}
            write([*records[:-1], changed])
            if verdict(cetta, replay) != (['(Unproved 2 "thm" ("pCopy"))'], 2):
                raise ValueError(f'{release}: stale proof did not stop at pCopy')
            print(f'{release}: exact assumptions and replay, changed theorem unproved', flush=True)


def check_export(cetta, path, timeout, work):
    """Return a verdict only after a second PeTTa process reproduces it without the finder."""
    source = json.dumps(str(path.resolve(strict=True)), ensure_ascii=False)
    with tempfile.TemporaryDirectory() as folder:
        proof = Path(folder) / 'witnesses'
        search = f'!(import! &self "lib/lean_search.metta") !(search:main {source} {work} true)'
        command = [cetta, '--lang', 'petta', '--no-results', '-e']
        with proof.open('wb') as stream:
            result = subprocess.run([*command, search], cwd=ROOT, timeout=timeout, stdout=stream)
        previous = last = b''
        with proof.open('rb') as stream:
            for line in stream:
                previous, last = last, line.rstrip(b'\r\n')
        message = last.decode('utf-8', errors='replace')
        if result.returncode == 0 and re.fullmatch(rb'\(Verified [1-9][0-9]*(?: \(Assuming .+\))?\)', last):
            outcome = 'Verified'
        elif result.returncode == 1 and re.fullmatch(
                rb'\(Refused [0-9]+ (?:End|InvalidUtf8|\(InvalidUtf8 [0-9]+\)|".*")\)', last):
            outcome = 'Refused'
        elif result.returncode == 2 and re.fullmatch(rb'\(Unproved [0-9]+ "[^"]+" .+\)', last):
            outcome = 'Unproved'
        else:
            return 'Error', f'incomplete search (exit {result.returncode}): {message[:200]}', None

        witness = json.dumps(str(proof), ensure_ascii=False)
        replay = f'!(import! &self "lib/lean_check.metta") !(check:main {source} {witness})'
        checked = subprocess.run([*command, replay], cwd=ROOT, timeout=timeout, stdout=subprocess.PIPE)
        if checked.returncode != result.returncode or checked.stdout.splitlines() != [last]:
            return 'Error', f'replay differed: {message[:200]} vs {checked.stdout[-200:]!r}', None
        # Only the finder reports the phase. It cannot certify a refusal.
        phase = None
        if outcome == 'Unproved':
            stopped = re.fullmatch(rb'\(Stopped "([a-z-]+)"\)', previous)
            phase = stopped[1].decode() if stopped else 'unreported'
            if stopped:
                message += ' ' + previous.decode()
        return outcome, message, phase


def exports(cetta, paths, timeout, require_refusal=False, procedural=None, require_procedural=False):
    counts = {True: Counter(), False: Counter()}
    phases = {True: Counter(), False: Counter()}
    matched = procedure = 0
    for path, expected, work in paths:
        try:
            outcome, message, phase = check_export(cetta, path, timeout, work)
        except subprocess.TimeoutExpired:
            outcome, message, phase = 'Timeout', 'timed out', None
        counts[expected][outcome] += 1
        if phase:
            phases[expected][phase] += 1
        ok = outcome == ('Verified' if expected else 'Refused')
        matched += int(ok)
        if procedural is not None:
            agrees = outcome == ('Verified' if procedural[path] else 'Refused')
            procedure += int(agrees)
            if not agrees:
                print(f'PROCEDURE {path.name} expected {"Verified" if procedural[path] else "Refused"}, got {outcome}')
        label = 'OPEN' if outcome == 'Unproved' else ('PASS' if ok else 'FAIL')
        print(f'{label} {path} (work {work}): {message}', flush=True)
    for expected, category in ((True, 'Positive'), (False, 'Negative')):
        if counts[expected]:
            print(category, ', '.join(f'{name}={counts[expected][name]}'
                                      for name in ('Verified', 'Refused', 'Unproved', 'Timeout', 'Error')))
        if phases[expected]:
            print(category, 'search stops', ', '.join(f'{name}={n}' for name, n in sorted(phases[expected].items())))
    print(f'{matched}/{len(paths)} explicit verdicts matched and replayed')
    if procedural is not None:
        print(f'{procedure}/{len(paths)} recorded procedural verdicts matched and replayed')
        if require_procedural and procedure != len(paths):
            return False
    if not require_refusal and counts[False]['Unproved']:
        print('The nonacceptance check allows open negative cases. Use --require-refusal for explicit decisions.')
        return matched + counts[False]['Unproved'] == len(paths)
    return matched == len(paths)


def arena_cases(folder, work, extra):
    """Resolve all allowances before starting any search, independently of the expected verdict."""
    allowances = {}
    for name, value in extra:
        path = Path(name)
        if path.is_absolute() or '..' in path.parts or path in allowances:
            raise ValueError(f'expected a unique relative Arena path: {name}')
        amount = int(value)
        if amount <= work:
            raise ValueError(f'--work-for must increase the default allowance of {work}: {name}')
        allowances[path] = amount
    cases = []
    for path in sorted(folder.rglob('*.ndjson')):
        relative = path.relative_to(folder)
        label = relative.parts[0]
        if label not in ('good', 'bad'):
            raise ValueError(f'unknown Arena category: {path}')
        cases.append((path, label == 'good', allowances.pop(relative, work)))
    if allowances:
        raise ValueError(f'unknown Arena input: {next(iter(allowances))}')
    if len({expected for _, expected, _ in cases}) != 2:
        raise ValueError('expected nonempty good and bad Arena directories')
    return cases


def editions(cetta, timeout, work, contract):
    """Report both contracts on identical bytes, with a fresh evidence reader.

    The native and generated proof gates use version_cases(derivable=True).
    An edition's deterministic search can miss a valid derivation.
    """
    sys.path.insert(0, str(ROOT / 'tests' / 'lean'))
    from check_kernel import version_cases

    with tempfile.TemporaryDirectory() as folder:
        paths, procedural = [], {}
        cases = zip(version_cases(derivable=True), version_cases(), strict=True)
        for i, ((label, data, good), (title, raw, expected)) in enumerate(cases):
            if (title, raw) != (label, data):
                raise ValueError(f'procedure and derivability inputs differ for {label}')
            path = Path(folder) / f'{i:03d}.ndjson'
            path.write_bytes(data)
            print(f'{path.name} {label}')
            procedural[path] = expected
            paths.append((path, good, work))
        if {expected for _, expected, _ in paths} != {False, True}:
            raise ValueError('expected positive and negative edition controls')
        print('Checking derivability with independent replay')
        return exports(cetta, paths, timeout, require_refusal=True, procedural=procedural,
                       require_procedural=contract == 'stock')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('cetta', type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--editions', nargs='?', choices=('derivable', 'stock'), const='derivable',
                      help='check derivability and report procedural agreement, requiring both for stock')
    mode.add_argument('--arena', type=Path, help='directory containing good/ and bad/ export suites')
    mode.add_argument('--broken', nargs='?', const='', choices=['', 'lean_kernel', 'lean_check'])
    mode.add_argument('--model', type=Path, metavar='PETTARUN')
    mode.add_argument('--export', nargs='+', type=Path, metavar='FILE')
    parser.add_argument('--require-refusal', action='store_true',
                        help='fail --arena on any Unproved negative, even when replay agrees')
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--timeout', type=float, help='seconds per individual test process')
    parser.add_argument('--work', type=int, help='search allowance per question for --export or --arena (default 155000)')
    parser.add_argument('--work-for', nargs=2, action='append', metavar=('CASE', 'N'), default=[],
                        help='raise the allowance to N for one path relative to --arena (repeatable)')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    if args.timeout is not None and not 0 < args.timeout < float('inf'):
        parser.error('--timeout must be positive and finite')
    if args.work is not None and (args.work < 1 or not (args.arena or args.export or args.editions)):
        parser.error('--work requires a positive integer and --export, --arena or --editions')
    if args.work_for and not args.arena:
        parser.error('--work-for requires --arena')
    if args.require_refusal and not args.arena:
        parser.error('--require-refusal requires --arena')
    work = args.work or 155000
    cetta = args.cetta.resolve(strict=True)
    if args.broken is not None:
        return not broken(cetta, args.jobs, args.broken, args.timeout)
    if args.model:
        return not on_the_model(cetta, args.model.resolve(strict=True))
    if args.editions:
        return not editions(cetta, args.timeout, work, args.editions)
    if args.arena:
        try:
            cases = arena_cases(args.arena, work, args.work_for)
        except ValueError as exc:
            parser.error(str(exc))
        return not exports(cetta, cases, args.timeout, args.require_refusal)
    if args.export:
        return not exports(cetta, [(f, True, work) for f in args.export], args.timeout)
    release_round_trips(cetta)
    for name in ('lean_kernel', 'lean_check'):
        repeated = recursion_issues((ROOT / 'lib' / f'{name}.metta').read_text())
        if repeated:
            raise ValueError(f'{name} fails the recursion check on lines {repeated}')
    good = True
    for p in [*test_files(ROOT), *test_files(ROOT, 'lean_check'), *test_files(ROOT, 'lean_search')]:
        n, wrong = run_test(cetta, ROOT, p, args.timeout)
        good = good and wrong is None
        print(f'{p.stem}: {n} right' + (f', WRONG: {wrong}' if wrong else ''), flush=True)
    return not good


if __name__ == '__main__':
    sys.exit(main())
