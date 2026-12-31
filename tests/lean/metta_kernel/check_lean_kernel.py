"""Tests of the Lean kernel in MeTTa, lib/lean_kernel.metta, and of its driver, lib/lean_check.metta.

    check_lean_kernel.py CETTA                     all tests: lean_kernel_*.metta, lean_check_*.metta, lean_search_*.metta
    check_lean_kernel.py CETTA --editions          require derivability decisions and also show procedural agreement
    check_lean_kernel.py CETTA --editions stock    additionally require the recorded procedural verdicts
    check_lean_kernel.py CETTA --editions release  check release policy declines and historical conversion paths
    check_lean_kernel.py CETTA --broken            check each mutation by a counterexample, a source check or an explicit equivalence control
    check_lean_kernel.py CETTA --model PETTARUN    recorded messages to the kernel, and whole runs of the driver, on the model of
                                                   MeTTa and on CeTTa
    check_lean_kernel.py CETTA --arena DIR         require good/ verification, bad/ rejection and either/ decisions after replay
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
# These changes are equivalent at their unique occurrence.
SAME_RESULT = {
    # The identifier of a ground lookup is already fixed. Both readers
    # repeat it in their match and result templates. Rechecking it in
    # the caller makes no further restriction.
    ('kernel:byte-library', '(kernel:constant $pack): $pack may be another'),
    ('kernel:byte-library', '(kernel:inductive $pack): $pack may be another'),
    ('kernel:byte-library', '(kernel:constant $ctor): $ctor may be another'),
    ('kernel:larger', '(< $a $b): the other comparison'),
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
}
SAME_RESULT_DRIVER = {
    # check:version matches the original header against the same singleton
    # "meta" pattern before check:header can select a format.
    ('check:header', '$header: "meta" may be another'),
    # A single call to parse yields at most one result.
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
    ('lean_kernel', 'kernel:bad-node', 'byte literal with an absent owner goes unnoticed',
     '((Bytes $_xs) (kernel:do MissingSymbol ByteArray))', '((Bytes $_xs) false)'),
    ('lean_kernel', 'kernel:bad-node', 'all byte literals are impossible',
     '((Bytes $_xs) (kernel:do MissingSymbol ByteArray))', '((Bytes $_xs) true)'),
    ('lean_kernel', 'kernel:eliminator-apart', 'any fixed value counts as a postulate',
     '(kernel:postulated $postulate)', '(kernel:fixed-head $postulate)'),
    ('lean_kernel', 'kernel:visible-field', 'the literal has no formation check',
     '($_nat (kernel:numeral-form $n))) true)))))', '($_nat 0)) true)))))'),
    ('lean_kernel', 'kernel:rigid-data', 'any fixed type counts as a postulate',
     '(kernel:postulated $c))))))', '(kernel:fixed-head $c))))))'),
    ('lean_kernel', 'kernel:inversion', 'a numeral has a type without its definition',
     '(let $_checked (kernel:numeral-form $n) (kernel:meaning () Nat))', '(kernel:meaning () Nat)'),
    ('lean_kernel', 'kernel:remember-opaque', 'an ordinary opaque becomes rigid by default',
     '(Pair (OpaqueByDeclaration $_policy) (Value "opaque"', '(Pair $_policy (Value "opaque"'),
    ('lean_kernel', 'kernel:remember-opaque', 'a transparent definition is sealed',
     '(Value "opaque" (Constant $c () $type) $_value $_claims)',
     '(Value $_kind (Constant $c () $type) $_value $_claims)'),
    ('lean_kernel', 'kernel:axiom-policy', 'the arithmetic mode can authorize extra assumptions',
     '((OpaqueByDeclaration $p) $p)', '((OpaqueByDeclaration $p) "open")'),
    ('lean_kernel', 'kernel:unreserved-form', 'a reserved projection owner is allowed',
     '((Proj $c $_index) (== (kernel:auxiliary-name $c) false))', '((Proj $c $_index) true)'),
    ('lean_kernel', 'kernel:facts Value', 'a revised proof has a delta equation',
     '(if (== $kind "thm") (kernel:declares) (== $kind "opaque"))', '(== $kind "opaque")'),
    ('lean_kernel', 'kernel:permission', 'sealed admits library axioms',
     '("sealed" (Barred $c))', '("sealed" Allow)'),
    ('lean_kernel', 'kernel:permission', 'standard admits additional axioms',
     '((cons $_constant (cons (Assumption $c) ())) (Barred $c))',
     '((cons $_constant (cons (Assumption $c) ())) Allow)'),
    ('lean_check', 'check:after', 'an untrusted witness widens the policy',
     '((Proof $_type $_value $_lets) (kernel:hear-with $policy $witness))',
     '((Proof $_type $_value $_lets) (kernel:hear $witness))'),
    ('lean_check', 'check:lines', 'decline counted as rejection',
     '(Declined $n (AxiomPolicy (check:spelled $c)))', '(Invalid $n $line)'),
    ('lean_kernel', 'kernel:derive Substitute', 'use the left side twice',
     '(kernel:image $put $x) (kernel:image $put $y) (kernel:image $put $t)',
     '(kernel:image $put $x) (kernel:image $put $x) (kernel:image $put $t)'),
    ('lean_kernel', 'kernel:derive Substitute', 'keep the result type open',
     '(kernel:image $put $y) (kernel:image $put $t))))',
     '(kernel:image $put $y) $t)))'),
    ('lean_kernel', 'kernel:discharge', 'lose the scope of the inputs',
     '(InstanceOf $outer $put $xs $es)))',
     '(InstanceOf $u $put $xs $es)))'),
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
    ('lean_check', 'check:with-policy', 'the kernel is not started', '(let $_ (kernel:start)', '(let $_ ()'),
    ('lean_check', 'check:header', 'the version is ignored', '(check:version $header)', '"3.1.0"'),
    ('lean_check', 'check:with-policy', 'a header skips later records', '(if (== $more ()) (check:empty-export)', '(if true (check:empty-export)'),
    ('lean_check', 'check:empty-export', 'the empty result skips kernel closure', '(case (collapse (kernel:hear End))\n     (((cons (Assuming ()', '(case ((Assuming ()))\n     (((cons (Assuming ()'),
    ('lean_check', 'check:empty-export', 'a zero count hides assumptions', '(cons (Assuming ()) ()) (Verified 0)', '(cons (Assuming $_ids) ()) (Verified 0)'),
    ('lean_check', 'check:end', 'a table with no declaration is verified', '(if (== $n 0) (Invalid 0 End)', '(if false (Invalid 0 End)'),
    ('lean_check', 'check:end', 'the assumptions are not named', '($_ (Invalid $n End))))))', '($_ (Invalid $n End))))))\n(= (kernel:hear End) (Assuming ()))'),
    ('lean_check', 'check:after', 'a record is taken from the source', '((Types $_lines) (kernel:hear', '((Record $_r) (let $_n (kernel:hear-with $policy $witness) $goal)) ((Types $_lines) (kernel:hear'),
    ('lean_check', 'check:after', 'the end is taken from the source', '((Types $_lines) (kernel:hear', '(End (let $_n (kernel:hear End) $goal)) ((Types $_lines) (kernel:hear'),
    ('lean_check', 'check:after', 'anything else is passed over', '((Proof $_type $_value $_lets) (kernel:hear-with $policy $witness))', '((Proof $_type $_value $_lets) (kernel:hear-with $policy $witness)) ($_else $goal)'),
    ('lean_check', 'check:after', 'a step need not be answered',
     '(let $line (kernel:only (collapse (kernel:hear-with $policy $witness)))',
     '(let $line (collapse (kernel:hear-with $policy $witness))'),
    ('lean_kernel', 'kernel:only', 'take the first of several replies',
     '(= (kernel:only (cons $x ())) $x)', '(= (kernel:only (cons $x $_more)) $x)'),
    ('lean_check', 'check:after', 'an unanswered licence is ignored',
     '(let (cons $_licence ()) (collapse (kernel:hear-with $policy $witness)) $goal)',
     '(let $_licence (collapse (kernel:hear-with $policy $witness)) $goal)'),
    ('lean_check', 'check:proof', 'a source may have several answers', '(kernel:only (collapse (witness:next $source $goal)))', '(witness:next $source $goal)'),
    ('lean_check', 'check:lines', 'an unproved declaration is passed over', '($_ (Unproved $n (check:kind $goal) (check:name $goal)))', '($_ (check:lines $policy $more $n $source))'),
    ('lean_check', 'check:lines', 'a line that cannot be read is passed over', '($_ (Invalid $n $line))))))))', '($_ (check:lines $policy $more $n $source))))))))'),
    ('lean_check', 'check:file', 'a file that cannot be read is empty', '(Unread $path $why)', '(Lines ())'),
    ('lean_check', 'check:replay-with', 'old witnesses are kept', '($_none (remove-atom &check:written (Line $_i $_text)))', '($_none ())'),
    ('lean_kernel', 'kernel:quotient', 'a record of the quotient may be said twice', '(() (collapse (kernel:at "quot" $kind)))', '($_twice ())'),
    ('lean_kernel', 'kernel:derive Sort', 'the first level is not looked at', '($_l (kernel:do HasParam $l)) ($_m', '($_m'),
    ('lean_kernel', 'kernel:derive Sort', 'the second level is not looked at', ' ($_m (kernel:do HasParam $m))', ''),
    ('lean_kernel', 'kernel:derive Const', 'the first levels are not looked at', '(($_ls (kernel:each HasParam $ls)) ($_ms', '(($_ms'),
    ('lean_kernel', 'kernel:derive Const', 'the second levels are not looked at', ' ($_ms (kernel:each HasParam $ms))', ''),
    ('lean_kernel', 'kernel:derive Equation', 'the levels are not looked at', '(($_ls (kernel:each HasParam $ls))\n          ($c', '(($c'),
    ('lean_kernel', 'kernel:quotient', 'a part before the quotient', '(let true (kernel:do Installed Quotient) Stored)', 'Stored'),
    ('lean_kernel', 'kernel:quotient', 'an invalid record is remembered', """(() (get-state &kernel:claims))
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
    a direct recursive call in the value or tail of a single binding.
    """
    if not (isinstance(head, list) and all(is_variable(x) for x in head[1:])
            and isinstance(body, list) and len(body) == 4 and body[0] == 'if'):
        return False
    guard = body[1]
    if not (isinstance(guard, list) and len(guard) == 3 and guard[0] in ('<', '<=', '==')
            and all(isinstance(x, str) and (x in head[1:] or x.isdecimal()) for x in guard[1:])):
        return False
    indices = [head.index(x) for x in guard[1:] if x in head[1:]]
    if not indices:
        return False
    for branch in body[2:]:
        if not (isinstance(branch, list) and len(branch) == 4 and branch[0] == 'let'):
            continue
        pattern, value, tail = branch[1:]
        # A binding can update an unrelated accumulator while retaining
        # the very same loop counter in the tail call.
        candidates = [value]
        if is_variable(pattern) and pattern not in head[1:]:
            candidates.append(tail)
        for call in candidates:
            if (isinstance(call, list) and len(call) == len(head) and call[0] == head[0]
                    and all(call[i] == head[i] for i in indices)):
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
    'lean_kernel_enumeration': 29, 'lean_kernel_data_observations': 23,
    'lean_kernel_headers': 63, 'lean_kernel_bytes': 65, 'lean_kernel_permissions': 67,
    'lean_kernel_numeric_inputs': 55, 'lean_kernel_parameter_binding': 4,
    'lean_kernel_universe_names': 22, 'lean_kernel_parameter_scope': 10,
    'lean_kernel_admission': 17, 'lean_kernel_restart': 8, 'lean_check_messages': 49, 'lean_check_policy': 36,
    'lean_kernel_axioms': 1, 'lean_kernel_blocks': 123, 'lean_kernel_declarations': 121, 'lean_kernel_deferred': 22,
    'lean_kernel_forged': 49, 'lean_kernel_lets': 1, 'lean_kernel_levels': 16,
    'lean_kernel_library': 84, 'lean_kernel_literals': 483, 'lean_kernel_neutral': 86, 'lean_kernel_nested': 1,
    'lean_kernel_numbers': 967, 'lean_kernel_records': 43, 'lean_kernel_refutations': 315, 'lean_kernel_rules': 93,
    'lean_kernel_scopes': 29, 'lean_kernel_small': 1, 'lean_kernel_structures': 88,
    'lean_kernel_terms': 506, 'lean_kernel_waiting': 70, 'lean_kernel_warm': 18, 'lean_check_boundary': 88,
    'lean_check_reading': 81, 'lean_search_data': 42,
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
            right, sources = {}, {}
            for start in starts:
                for p in test_files(Path(t) / '0', start):
                    count, wrong = run_test(Path(t) / '0' / 'cetta', Path(t) / '0', p, timeout)
                    if wrong:
                        raise ValueError(f'{p.name} failed before mutation: {wrong}')
                    right[p.name] = count
                    sources[p.name] = p.read_text()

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
                    # Run direct exercises before general proofs. Every remaining
                    # suite still has to run if no counterexample is found.
                    fn, _, case = fault[1].partition(' ')
                    def priority(p):
                        if p.stem in first:
                            return first.index(p.stem)
                        body = sources[p.name]
                        if case and '(' + case in body:
                            return len(first)
                        return len(first) + (1 if '(' + fn + ' ' in body else 2)
                    suites.sort(key=priority)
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
            # A second check with identical text may occur in a different
            # context. It needs its own observation before being classified.
            occurrences = Counter((function, what) for _, function, what, _ in faults)
            for key in sorted(same_result):
                if occurrences[key] != 1:
                    raise ValueError(f'{name} has {occurrences[key]} sites for {key}')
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
                    if seen == 'counterexample' and (function, what) in same_result:
                        raise ValueError(f'{name} line {line}: a test distinguishes {function}: {what}')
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


def verdict(cetta, program, timeout=None, *, text=None):
    p = subprocess.run([cetta, '--lang', 'petta', '--no-results', '-e', program], capture_output=True,
                       timeout=timeout, text=True, input=text, errors='replace', cwd=ROOT)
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
        read = f'!(import! &self "lib/lean_replay.metta") !(stream-check:main-with "open" {export})'
        for release, fmt in (('4.36.0', '3.1.0'), ('4.37.0', '3.1.0'),
                             ('4.37.1', '3.1.0'), ('4.38.0-rc1', '3.2.0'),
                             ('4.38.0-rc2', '3.1.0'), ('4.38.0-rc2', '3.2.0')):
            header = {"meta": {"format": {"version": fmt}, "lean": {"version": release}}}
            def write(rows):
                source.write_text(''.join(json.dumps(row) + '\n' for row in [header, *rows]))
            write([])
            outcome, message, _ = check_export(cetta, source, None, 155000)
            if (outcome, message) != ('Verified', '(Verified 0)'):
                raise ValueError(f'{release}: header-only export failed replay: {message}')
            write(records)
            lines, status = verdict(cetta, search)
            if status != 0 or lines[-1] != expected:
                raise ValueError(f'{release} search: {status}, {lines[-1]}')
            proof.write_text('\n'.join(lines) + '\n')
            if verdict(cetta, replay) != ([expected], 0):
                raise ValueError(f'{release}: correct proof failed replay')
            messages = '\n'.join(lines[:-1])
            for ending in ('', '\n', '\r\n'):
                if verdict(cetta, read, text=messages + ending) != ([expected], 0):
                    raise ValueError(f'{release}: transcript with ending {ending!r} failed')
            for invalid in (lines[:-2], lines[:-1] + [lines[0]], list(reversed(lines[:-1]))):
                reply, code = verdict(cetta, read, text='\n'.join(invalid) + '\n')
                if code == 0 or len(reply) != 1 or reply[0].startswith('(Verified '):
                    raise ValueError(f'{release}: incomplete, extended or reversed stream: {reply}')
            changed = {"thm": dict(records[-1]["thm"], value=1)}
            write([*records[:-1], changed])
            invalid, code = verdict(cetta, replay)
            if code != 1 or len(invalid) != 1 or not invalid[0].startswith('(Invalid 2 '):
                raise ValueError(f'{release}: using the proposition as its proof escaped rejection')
            lines, status = verdict(cetta, search)
            if status != 1 or lines[-1:] != invalid:
                raise ValueError(f'{release}: fresh search disagrees on the invalid body')
            proof.write_text('\n'.join(lines) + '\n')
            if verdict(cetta, replay) != (invalid, 1):
                raise ValueError(f'{release}: rejection failed replay')

            # Two legitimate authors give different proofs of the same P.
            # The first author's evidence can only establish the original term.
            prefix = [*records[:-1],
                      {"in": 4, "str": {"pre": 0, "str": "q"}},
                      {"axiom": {"name": 4, "levelParams": [], "type": 1, "isUnsafe": False}},
                      {"ie": 3, "const": {"name": 4, "us": []}}]
            both = '(Verified 4 (Assuming (("P") ("p") ("q"))))'
            for body in (2, 3):
                write([*prefix, {"thm": dict(records[-1]["thm"], value=body)}])
                if body == 3 and verdict(cetta, replay) != (['(Unproved 3 "thm" ("pCopy"))'], 2):
                    raise ValueError(f'{release}: stale evidence misclassified the alternative proof')
                lines, status = verdict(cetta, search)
                if status != 0 or lines[-1:] != [both]:
                    raise ValueError(f'{release}: valid alternative failed at body {body}')
                proof.write_text('\n'.join(lines) + '\n')
                if verdict(cetta, replay) != ([both], 0):
                    raise ValueError(f'{release}: own evidence for body {body} failed replay')
            print(f'{release}: exact assumptions, wrong body invalid, new proof needs its own evidence', flush=True)


def opaque_round_trips(cetta, timeout):
    """Reuse the two searches in the opposite receiving mode. Preserve the open goal on extra axioms."""
    sys.path.insert(0, str(ROOT / 'tests' / 'lean'))
    from check_kernel import diagnosis_cases

    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder) / 'opaque.ndjson'
        path = json.dumps(str(source))
        modes = ('"open"', '(OpaqueByDeclaration "open")')
        kinds = Counter()
        for label, article, expected, _ in diagnosis_cases():
            if expected != 'declined' or not label.endswith(' preserves decline'):
                continue
            source.write_bytes(article)
            rows = list(map(json.loads, article.splitlines()))
            opaque = any('opaque' in row for row in rows)
            count = sum(bool(set(row) & {'inductive', 'def', 'axiom', 'opaque'}) for row in rows[:-1])
            name = rows[-1]['thm']['name']
            title, = [r['str']['str'] for r in rows if r.get('in') == name and r['str']['pre'] == 0]
            unproved = f'(Unproved {count} "thm" ({json.dumps(title)}))'
            refused = f'(Refused {count} {json.dumps(article.decode().splitlines()[-1])})'
            kinds['opaque' if opaque else 'axiom'] += 1
            claims, evidence = [], []
            for i, policy in enumerate(modes):
                search = f'!(import! &self "lib/lean_search.metta") !(search:main-with {policy} {path} 155000 true)'
                lines, status = verdict(cetta, search, timeout)
                code, claim = (1, refused) if i and opaque else (2, unproved)
                if (status, lines[-1]) != (code, claim):
                    raise ValueError(f'{label} under {policy}: {status}, {lines[-1]}')
                claims.append(([lines[-1]], code))
                end = -2 if len(lines) > 1 and lines[-2].startswith('(Stopped ') else -1
                evidence.append('\n'.join(lines[:end]) + '\n')
            for i, policy in enumerate(modes):
                read = f'!(import! &self "lib/lean_replay.metta") !(stream-check:main-with {policy} {path})'
                if verdict(cetta, read, timeout, text=evidence[1-i]) != claims[i]:
                    raise ValueError(f'{label}: the receiving policy must decide the replay')
        if kinds != {'opaque': 5, 'axiom': 3}:
            raise ValueError(f'incomplete opacity controls: {kinds}')
        print('five opaque operations and three axioms distinguished in both receiving modes', flush=True)


def observation_answer(rows, good):
    """Derive both the verdict and the position before the last claim from the input."""
    from conversion_paths import declaration_count
    records = [json.loads(row) for row in rows]
    if not declaration_count(records[-1:]):
        raise ValueError('expected a final declaration')
    prefix = declaration_count(records[:-1])
    if good:
        return 0, rf'\(Verified {prefix + 1}(?: \(Assuming .+\))?\)', prefix
    return 1, re.escape(f'(Refused {prefix} {json.dumps(rows[-1])})'), prefix


def observation_round_trips(cetta, timeout):
    """Use the same exports as the computed checker. Replay in a new reader."""
    files = HERE.parent / 'computed_kernel' / 'files'
    with tempfile.TemporaryDirectory() as folder:
        source, witness = (Path(folder) / f for f in ('input.ndjson', 'steps'))
        raw, proof = json.dumps(str(source)), json.dumps(str(witness))
        search = f'!(import! &self "lib/lean_search.metta") !(search:main {raw} 155000 true)'
        replay = f'!(import! &self "lib/lean_check.metta") !(check:main {raw} {proof})'

        def round_trip(data, status, expected):
            source.write_text('\n'.join(data) + '\n')
            lines, code = verdict(cetta, search, timeout)
            if code != status or not re.fullmatch(expected, lines[-1]):
                raise ValueError(f'wrong verdict {code}, {lines[-1]}')
            witness.write_text('\n'.join(lines) + '\n')
            if verdict(cetta, replay, timeout) != ([lines[-1]], code):
                raise ValueError('independent replay disagrees')
            return lines

        # Reconstruct a closed argument from reversed indices. Separately,
        # the file's Nat.shiftLeft multiplies by three at each step. The
        # exact measurements must come from that definition.
        sys.path.insert(0, str(ROOT / 'tests' / 'lean'))
        from check_kernel import Counting, changed_shift, indexed_fields, two_proofs

        def function_inputs():
            for good in (True, False):
                b = Counting()
                two_proofs(b, 3, good)
                yield 'proofs or numbers under one function', b.encode(), good

        def projected_inputs():
            for slot in range(3):
                for good in (True, False):
                    b = Counting()
                    domain = b.arrow(b.nat, b.nat, b.nat, b.nat)
                    before, after = [b.lit(7)] * slot, [b.lit(7)] * (2 - slot)
                    b.claim((domain,), b.nat, lambda f: b.call(f, *before, b.to(2), *after),
                            lambda f: b.call(f, *before, b.to(2 if good else 3), *after))
                    yield f'argument {slot} of three', b.encode(), good

            # The last argument has the type named by the first. Choosing
            # the middle Nat argument must keep the actual dependent binders.
            for good in (True, False):
                b = Counting()
                domain = b.every(b.kind, body=lambda a: b.arrow(b.nat, a, b.nat))
                b.claim((domain,), b.nat, lambda f: b.call(f, b.nat, b.to(2), b.lit(7)),
                        lambda f: b.call(f, b.nat, b.to(2 if good else 3), b.lit(7)))
                yield 'dependent function argument', b.encode(), good

        for generate, form, name, total in ((indexed_fields, 'AtInputs', 'observe', 4),
                                            (changed_shift, 'Exact', 'value2', 9),
                                            (function_inputs, 'AtInputs', 'claim', 9),
                                            (projected_inputs, 'AtInputs', 'claim', 8)):
            for label, article, good in generate():
                data = article.decode().splitlines()
                if good:
                    round_trip(data, 0, re.escape(f'(Verified {total})'))
                    continue
                lines = round_trip(data, 1, r'\(Refused [1-9]\d* ".*"\)')
                _, n, row = lines[-1][1:-1].split(' ', 2)
                observation = r'\(AtInputs \(\d+\) \d+\)' if form == 'AtInputs' else r'\(Exact \d+\)'
                apart = re.fullmatch(rf'\(Apart ({observation}) ({observation})\)', lines[-2])
                if json.loads(row) not in data or not apart:
                    raise ValueError(f'{label}: missing {form} observation of the original declaration')
                # Neither a missing measurement nor the second one repeated
                # at the first endpoint is evidence against this declaration.
                altered = [[], [f'(Apart {apart[2]} {apart[2]})']]
                if form == 'AtInputs':
                    x, left = re.findall(r'\d+', apart[1])
                    y, right = re.findall(r'\d+', apart[2])
                    if x != y or left == right:
                        raise ValueError(f'{label}: expected two measurements on one input')
                    # Both measurements have type Nat. Neither can replace
                    # the original function or indexed constructor argument.
                    altered.append([f'(Apart (AtInputs ({left}) {left}) (AtInputs ({left}) {right}))'])
                for tail in altered:
                    witness.write_text('\n'.join(lines[:-2] + tail) + '\n')
                    if verdict(cetta, replay, timeout) != ([f'(Unproved {n} "thm" ("{name}"))'], 2):
                        raise ValueError(f'{label}: incomplete or repeated measurement misclassified')
            print(f'{generate.__name__}: replayed positive, negative and altered evidence', flush=True)

        # A bad application in a discarded argument is still a fault.
        # The same syntax under a valued let can instead expose a product.
        # Preserve every supplied assertion, including the ones whose
        # declaration asks for an equation under a fresh binder.
        from test_neutral_and_prop_args import (
            blocked_method_controls, diagnostic_spine_controls, fixed_call_controls, product_position_controls,
            guarded_maximum_controls, proof_argument_controls,
        )
        from check_kernel import product_endpoint_controls, undefined_operation_cases, variable_cases

        def check_row(blob, good, *, withdraw=None):
            rows = blob.decode().splitlines()
            status, expected, prefix = observation_answer(rows, good)
            lines = round_trip(rows, status, expected)
            if good and withdraw is not None:
                label, name = withdraw
                assumptions = any('axiom' in json.loads(row) for row in rows)
                if len(lines) < 2 or not lines[-2].startswith('(Proof ') or ('(Assuming ' in lines[-1]) != assumptions:
                    raise ValueError(f'{label}: missing proof or incorrect assumption status')
                kind = next(iter(json.loads(rows[-1])))
                witness.write_text('\n'.join(lines[:-2]) + '\n')
                omitted = f'(Unproved {prefix} "{kind}" ("{name}"))'
                reply = verdict(cetta, replay, timeout)
                if reply != ([omitted], 2):
                    raise ValueError(f'{label}: expected {omitted} after withdrawing the proof, got {reply}')
            return lines

        # A blocked method can return a record with observable data.
        # An ignored argument, a converted method and a proof-only
        # change at the same field do not establish a difference.
        for generate, size in ((blocked_method_controls, 8), (fixed_call_controls, 9)):
            calls = list(generate())
            if len(calls) != size or sum(bad for _, _, bad in calls) != 3:
                raise ValueError(f'incomplete controls for {generate.__name__}')
            for label, blob, bad in calls:
                lines = check_row(blob, not bad)
                if generate is fixed_call_controls and not bad and '(Assuming ' not in lines[-1]:
                    raise ValueError(f'{label} lost a declaration assumption')
        print('blocked methods and calls with observable results replayed', flush=True)

        # A local proof and its presentation at a constructor may be
        # interchangeable. Dropping the final proof must not turn
        # their equality into a refutation, even under another call.
        from check_kernel import waiting_for_proof_cases
        from observable_calls import proof_presentations, recursive_proof_observations
        presentations = list(proof_presentations())
        if len(presentations) != 22 or sum(bad for _, _, bad in presentations) != 12:
            raise ValueError('incomplete applications of the nested selectors')
        selectors = list(recursive_proof_observations())
        if len(selectors) != 4 or sum(bad for _, _, bad in selectors) != 2:
            raise ValueError('incomplete controls for the local data returned by a method')
        for label, blob, bad in presentations + selectors:
            check_row(blob, not bad, withdraw=(label, 'example'))
        # A local proof and its explicit introduction support the same
        # result. Neither an unlicensed argument nor a different universe
        # is a substitute. Remove the last proof from every good proposal.
        for generate, name, size in [(proof_argument_controls, 'observe', 8),
                                     (guarded_maximum_controls, 'UniverseTest', 5)]:
            batch = list(generate())
            if len(batch) != size:
                raise ValueError(f'incomplete controls for {name}')
            for label, blob, bad, _ in batch:
                check_row(blob, not bad, withdraw=(label, name))
        print('nested selectors, proof arguments and guarded maxima replayed', flush=True)

        waiting = list(waiting_for_proof_cases())
        if len(waiting) != 208:
            raise ValueError('incomplete controls for calls on proofs')
        differences = 0
        for label, blob, stock in waiting:
            # Stock 4.37 misses these supplied witnesses. The receiving
            # checker can verify the same term by another derivation.
            direct = label.startswith('a constructor and its value ') and label.endswith(' in 4.37')
            if direct:
                if stock:
                    raise ValueError(f'{label}: expected a difference on the original witness')
                differences += 1
            check_row(blob, stock or direct, withdraw=(label, 'test'))
        if differences != 13:
            raise ValueError('missing a release-specific witness comparison')
        mixed = list(waiting_for_proof_cases(mixed=True))
        if len(mixed) != 156 or sum(good for _, _, good in mixed) != 104:
            raise ValueError('incomplete controls for the same and different input indices')
        for label, blob, good in mixed:
            check_row(blob, good, withdraw=(label, 'test'))
        print('applications to proof arguments and omitted witnesses replayed', flush=True)

        # The host can reduce a primitive by name. With no admitted
        # equation in the file, the default reader must leave this
        # application open, including under another eliminator.
        operations = list(undefined_operation_cases())
        if len(operations) != 52 or sum(good for _, _, good in operations) != 26:
            raise ValueError('incomplete controls for undefined operations')
        for label, blob, _ in operations:
            lines = round_trip(blob.decode().splitlines(), 2, re.escape('(Unproved 5 "thm" ("test"))'))
            if lines[-2] != '(Stopped "value")':
                raise ValueError(f'{label} stopped before the comparison of the actual value')
        print('unlicensed operations left open in the receiving checker', flush=True)

        controls = list(diagnostic_spine_controls())
        if len(controls) != 40 or sum(bad for _, _, bad in controls) != 20:
            raise ValueError('incomplete application and projection controls')
        for label, blob, bad in controls:
            lines = check_row(blob, not bad)
            if label == 'row-proof-0-1-0':
                # Both neutral calls agree through the same eta
                # constructor, even where an older conversion misses it.
                if not all(any(row.startswith(f'(Step ({rule} ') for row in lines)
                           for rule in ('Rebuild', 'Irrelevant')):
                    raise ValueError('missing eta or proof irrelevance in the neutral comparison')
                witness.write_text('\n'.join(lines[:-2]) + '\n')
                if verdict(cetta, replay, timeout) != (['(Unproved 4 "thm" ("example"))'], 2):
                    raise ValueError('the proof of agreement cannot be omitted')
        for label, blob, outcome, _ in variable_cases():
            check_row(blob, outcome == 'accepted')
        print('applications, observable fields and local projections replayed', flush=True)

        # The third reflexivity point can disagree with the target
        # while the statement itself is true. Keep those roles distinct.
        for label, blob, good, _ in product_endpoint_controls():
            lines = check_row(blob, good)
            if good:
                continue
            which = 'Statement' if 'statement' in label else 'Witness'
            apart = re.fullmatch(rf'\(Apart \(Product {which} (\d+) (\d+) (\d+) (\d+)\) '
                                 r'\(Endpoint (\d+) (\d+)\)\)', lines[-2])
            if not apart:
                raise ValueError(f'{label} needs an observation at the correct endpoint')
            opposite = 'Witness' if which == 'Statement' else 'Statement'
            altered = [[], [lines[-2].replace(which, opposite)]]
            for i in range(1, 7):
                start, end = apart.span(i)
                altered.append([lines[-2][:start] + str(len(lines) + 1) + lines[-2][end:]])
            for tail in altered:
                witness.write_text('\n'.join(lines[:-2] + tail) + '\n')
                if verdict(cetta, replay, timeout) != (['(Unproved 4 "thm" ("example"))'], 2):
                    raise ValueError(f'{label} incomplete or misdirected product evidence')
        print('positive, altered and out-of-range product evidence replayed', flush=True)

        from product_controls import rec_lit, wrapped_products

        for controls in (rec_lit, wrapped_products):
            for label, blob, role in controls():
                lines = check_row(blob, not role)
                if role and not lines[-2].startswith(f'(Apart (Product {role} '):
                    raise ValueError(f'{label} needs the actual operation and the correct endpoint')
        print('numeral instances, methods and transparent reflexivity replayed', flush=True)
        for generate, invalid in ((rec_lit, (-1, 6, True, 7.5)), (product_position_controls, (-1, 0, 5, 6, True, 7.5))):
            for index in invalid:
                try:
                    list(generate(index))
                except ValueError:
                    continue
                raise ValueError(f'{generate.__name__} accepted the invalid index {index!r}')
        for index in (7, 2**36 + 6, 2**64 + 6):
            positions = list(product_position_controls(index))
            if len(positions) != 21 or sum(row[2] for row in positions) != 2:
                raise ValueError('incomplete comparisons of the two indices and the submitted proof')
            for label, blob, good, _ in positions:
                lines = check_row(blob, good)
                if not good and not lines[-2].startswith('(Apart '):
                    raise ValueError(f'{label} needs explicit evidence of the difference')
        print('three sizes of the index, including ignored arguments, replayed', flush=True)

        # A checked Quot type makes its other constants available, even
        # when this export omits their individual descriptors. An explicit
        # descriptor still has to follow its owner and match its signature.
        import quotient_controls as quot

        prefix = (quot.EQ_PREFIX + quot.QUOT_TYPE_SYNTAX + quot.QUOT_CTOR_SYNTAX +
                  quot.QUOT_LIFT_SYNTAX + quot.QUOT_IND_SYNTAX)
        owner = quot.QUOT_TYPE_DECL
        for part, levels in ((quot.QUOT_CTOR_DECL, [2]), (quot.QUOT_LIFT_DECL, [2, 3]),
                             (quot.QUOT_IND_DECL, [2])):
            fields = json.loads(part)['quot']
            use = [json.dumps({'ie': 200, 'const': {'name': fields['name'], 'us': levels}}),
                   json.dumps({'in': 300, 'str': {'pre': 0, 'str': 'witness'}}),
                   json.dumps({'def': {'name': 300, 'all': [300], 'levelParams': fields['levelParams'],
                                       'type': fields['type'], 'value': 200, 'safety': 'safe', 'hints': 'opaque'}})]
            messages = [round_trip(prefix + [owner] + after, 0, r'\(Verified 3\)')
                        for after in (use, [part] + use, use + [part])]
            if messages[0] != messages[1] or messages[0] != messages[2]:
                raise ValueError(f'quotient {fields["kind"]}: redundant descriptor changed the proof')
            forged = json.dumps({'quot': {**fields, 'type': 3}})
            for records, n, bad in (([part, owner] + use, 1, part), (use + [owner], 1, use[-1]),
                                    ([owner] + use + [forged], 3, forged)):
                round_trip(prefix + records, 1, re.escape(f'(Refused {n} {json.dumps(bad)})'))
        print('implicit quotient parts, early use and changed descriptors replayed', flush=True)

        # These historical files postulate String, Char and List. Their
        # list comparison reads Unicode scalars, including embedded zero.
        from literal_operations import string_case

        for text, codes, other, good in (('é', [233], None, True), ('é', [195, 169], None, False),
                                         ('a\0b', [97, 0, 98], None, True), ('a\0b', [], 'a\0c', False)):
            data = string_case(text, codes, other).decode().splitlines()
            if good:
                round_trip(data, 0, r'\(Verified 10 \(Assuming .+\)\)')
            else:
                round_trip(data, 1, re.escape(f'(Refused 9 {json.dumps(data[-1])})'))

        # Storing an unused literal makes no demand on the byte library.
        from check_kernel import blocks, declared_records

        article = blocks.Library()
        article.axiom('OtherType', blocks.TYPE)
        byte = article._expr(('bytes', '00'), {'byteArrayVal': '00'})
        data = declared_records(article).decode().splitlines()
        round_trip(data, 0, re.escape('(Verified 1 (Assuming (("OtherType"))))'))
        article.add_def('mismatch', article.term(blocks.const('OtherType')), byte)
        data = declared_records(article).decode().splitlines()
        round_trip(data, 1, re.escape(f'(Refused 1 {json.dumps(data[-1])})'))
        print('postulated character lists and byte literal requirements replayed', flush=True)

        fibers = (files / 'fibers.ndjson').read_text().splitlines()
        round_trip(fibers, 0, r'\(Verified 15\)')
        terms = [json.loads(row)['thm'] for row in fibers if '"thm"' in row]
        last = terms[-1]
        if len(terms) != 5 or last['value'] == terms[0]['value']:
            raise ValueError('expected a different proof in the final declaration')
        wrong = {'thm': dict(last, value=terms[0]['value'])}
        row = json.dumps(wrong, separators=(',', ':'))
        result = round_trip([*fibers[:-1], row], 1, re.escape(f'(Invalid 14 {json.dumps(row)})'))
        if not result[-2].startswith('(Apart (Fiber '):
            raise ValueError('missing observation at the proposed argument')
        source.write_text('\n'.join(fibers) + '\n')
        if verdict(cetta, replay, timeout) != (['(Unproved 14 "thm" ("Fibers" "other"))'], 2):
            raise ValueError('the observation must identify the exact proof body')
        print('fibers: proof, incompatible identity and stale observation distinguished', flush=True)

        # The export supplies the decrease lemma as an assumption and
        # omits the smaller lemmas on which its usual proof depends.
        data = (files / 'arithmetic.ndjson').read_text().splitlines()[:2655]
        if '"div_rec_lemma"' in '\n'.join(data) or 'thm' not in json.loads(data[-1]):
            raise ValueError('expected the arithmetic prefix through by_remainder_of_power')
        lines = round_trip(data, 0, r'\(Verified \d+ \(Assuming .*"div_rec_fuel_lemma".*\)\)')
        for name in ('div', 'modCore', 'modWrap'):
            [index] = [i for i, line in enumerate(lines) if line.startswith(f'(Laws {name} ')]
            # Keep the operation and every role except the last equation.
            broken = lines.copy()
            broken[index], n = re.subn(r' \d+\)\)$', '))', lines[index])
            if n != 1:
                raise ValueError('unexpected arithmetic evidence')
            witness.write_text('\n'.join(broken) + '\n')
            reply, status = verdict(cetta, replay, timeout)
            if status != 2 or len(reply) != 1 or not reply[0].startswith('(Unproved '):
                raise ValueError(f'{name}: an incomplete family requires a missing-proof verdict')
        print('arithmetic: division and remainder replayed, three incomplete families declined', flush=True)


def evaluator_fault(diagnostics):
    return re.search(rb'^\s*(?:error:|fatal(?:\s|:)|\[fatal error|segmentation fault|aborted|received fatal signal)',
                     diagnostics or b'', re.IGNORECASE | re.MULTILINE) is not None


def exhausted(status, line):
    """The host ran out of resources before it produced a decision."""
    return status == 3 and bool(re.fullmatch(
        rb'\(Failed (?:\(Resource [a-z_]+\)|\(Evaluator "\(resource_error [a-z_]+\)"\))\)', line))


def header_only(path):
    """A zero count requires one recognized header and no second record."""
    with path.open('rb') as f:
        line = f.readline()
        if f.read(1):
            return False
    try:
        record = json.loads(line.decode('utf-8'))
    except (ValueError, RecursionError):
        return False
    return (isinstance(record, dict) and list(record) == ['meta'] and
            isinstance(record['meta'], dict) and isinstance(record['meta'].get('format'), dict) and
            record['meta']['format'].get('version') in ('3.1.0', '3.2.0'))


def check_export(cetta, path, timeout, work, *, release=False):
    """Return a verdict only after a second PeTTa process reproduces it without the finder."""
    source = json.dumps(str(path.resolve(strict=True)), ensure_ascii=False)
    with tempfile.TemporaryDirectory() as folder:
        proof = Path(folder) / 'witnesses'
        policy = '(ByRelease "open")' if release else '"open"'
        method = f'search:main-with {policy}' if release else 'search:main'
        search = f'!(import! &self "lib/lean_search.metta") !({method} {source} {work} true)'
        command = [cetta, '--lang', 'petta', '--no-results', '-e']
        with proof.open('wb') as stream:
            result = subprocess.run([*command, search], cwd=ROOT, timeout=timeout, stdout=stream,
                                    stderr=subprocess.PIPE)
        if evaluator_fault(result.stderr):
            return 'Error', 'evaluator fault during search', None
        previous = last = b''
        previous_at = last_at = end = 0
        with proof.open('rb') as stream:
            for line in stream:
                previous_at, last_at, end = last_at, end, end + len(line)
                previous, last = last, line.rstrip(b'\r\n')
        message = last.decode('utf-8', errors='replace')
        if exhausted(result.returncode, last):
            return 'Resource', message, None
        if result.returncode == 0 and last == b'(Verified 0)' and header_only(path):
            outcome = 'Verified'
        elif result.returncode == 0 and re.fullmatch(rb'\(Verified [1-9][0-9]*(?: \(Assuming .+\))?\)', last):
            outcome = 'Verified'
        elif result.returncode == 1 and re.fullmatch(
                rb'\(Invalid [0-9]+ (?:End|InvalidUtf8|\(InvalidUtf8 [0-9]+\)|".*")\)', last):
            outcome = 'Invalid'
        elif result.returncode == 2 and re.fullmatch(rb'\(Unproved [0-9]+ "[^"]+" .+\)', last):
            outcome = 'Unproved'
        elif release and result.returncode == 2 and re.fullmatch(
                rb'\(Declined [0-9]+ \(Conversion (?:PowerCount|PowerSize|ShiftSize|ProofMajor|PartialConstructor)\)\)', last):
            outcome = 'Declined'
        else:
            return 'Error', f'incomplete search (exit {result.returncode}): {message[:200]}', None

        # Only the messages belong to the receiving checker. The final
        # diagnosis and any search phase belong to the producing process.
        stopped = outcome == 'Unproved' and re.fullmatch(rb'\(Stopped "([a-z-]+)"\)', previous)
        replay = f'!(import! &self "lib/lean_replay.metta") !(stream-check:main-with {policy} {source})'
        with proof.open('r+b') as stream:
            stream.truncate(previous_at if stopped else last_at)
            checked = subprocess.run([*command, replay], cwd=ROOT, timeout=timeout, stdin=stream,
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if evaluator_fault(checked.stderr):
            return 'Error', 'evaluator fault during replay', None
        reply = checked.stdout.splitlines()
        if len(reply) == 1 and exhausted(checked.returncode, reply[0]):
            return 'Resource', f'replay failed: {reply[0]!r}', None
        if checked.returncode != result.returncode or reply != [last]:
            return 'Error', f'replay differed: {message[:200]} vs {checked.stdout[-200:]!r}', None
        # Only the finder reports the phase. It cannot certify a rejection.
        phase = None
        if outcome == 'Unproved':
            phase = stopped[1].decode() if stopped else 'unreported'
            if stopped:
                message += ' ' + previous.decode()
        return outcome, message, phase


def exports(cetta, paths, timeout, *, procedural=None, require_procedural=False):
    counts = {True: Counter(), False: Counter(), None: Counter()}
    phases = {True: Counter(), False: Counter(), None: Counter()}
    matched = procedure = 0
    for path, expected, work in paths:
        try:
            outcome, message, phase = check_export(cetta, path, timeout, work)
        except subprocess.TimeoutExpired:
            outcome, message, phase = 'Timeout', 'timed out', None
        counts[expected][outcome] += 1
        if phase:
            phases[expected][phase] += 1
        ok = (outcome in ('Verified', 'Invalid') if expected is None
              else outcome == ('Verified' if expected else 'Invalid'))
        matched += int(ok)
        if procedural is not None:
            agrees = outcome == ('Verified' if procedural[path] else 'Invalid')
            procedure += int(agrees)
            if not agrees:
                print(f'PROCEDURE {path.name} expected {"Verified" if procedural[path] else "Invalid"}, got {outcome}')
        label = 'OPEN' if outcome == 'Unproved' else ('PASS' if ok else 'FAIL')
        print(f'{label} {path} (work {work}): {message}', flush=True)
    for expected, category in ((True, 'Positive'), (False, 'Negative'), (None, 'Either')):
        if counts[expected]:
            print(category, ', '.join(f'{name}={counts[expected][name]}'
                                      for name in ('Verified', 'Invalid', 'Unproved', 'Resource', 'Timeout', 'Error')))
        if phases[expected]:
            print(category, 'search stops', ', '.join(f'{name}={n}' for name, n in sorted(phases[expected].items())))
    print(f'{matched}/{len(paths)} explicit verdicts matched and replayed')
    if procedural is not None:
        print(f'{procedure}/{len(paths)} recorded procedural verdicts matched and replayed')
        if require_procedural and procedure != len(paths):
            return False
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
        if label not in ('good', 'bad', 'either'):
            raise ValueError(f'unknown Arena category: {path}')
        expected = None if label == 'either' else label == 'good'
        cases.append((path, expected, allowances.pop(relative, work)))
    if allowances:
        raise ValueError(f'unknown Arena input: {next(iter(allowances))}')
    if not {True, False}.issubset(expected for _, expected, _ in cases):
        raise ValueError('expected nonempty good and bad Arena directories')
    return cases


def family_round_trips(cetta, timeout):
    """Share the family, proof irrelevance, eta and beta controls across the Lean checkers."""
    sys.path.insert(0, str(ROOT / 'tests' / 'lean'))
    from check_kernel import conversion_cases, local_and_inductive_families

    with tempfile.TemporaryDirectory() as folder:
        paths = []
        cases = list(local_and_inductive_families())
        cases.extend((label, document.encode(), good) for label, document, good in conversion_cases())
        for i, (label, data, good) in enumerate(cases):
            path = Path(folder) / f'family-{i}.ndjson'
            path.write_bytes(data)
            print(f'{path.name} {label}')
            paths.append((path, good, 155000))
        if len(paths) != 14 or sum(good for _, good, _ in paths) != 7:
            raise ValueError('incomplete local family controls')
        return exports(cetta, paths, timeout)


def conversion_policy(cetta, paths, procedural, timeout):
    """Some logically valid witnesses use conversions outside the selected release procedure."""
    counts = Counter()
    ok = True
    for path, derivable, work in paths:
        expected = 'Verified' if procedural[path] else ('Declined' if derivable else 'Refused')
        try:
            outcome, message, _ = check_export(cetta, path, timeout, work, release=True)
        except subprocess.TimeoutExpired:
            outcome, message = 'Timeout', 'no complete transcript'
        counts[outcome] += 1
        matches = outcome == expected
        if outcome == 'Declined':
            matches &= bool(re.fullmatch(r'\(Declined [1-9]\d* \(Conversion (?:ProofMajor|PartialConstructor)\)\)', message))
        print(path.name, 'expected', expected, 'got', message, flush=True)
        ok &= matches
    print('Release conversion observations', dict(counts))
    return ok and all(counts[k] for k in ('Verified', 'Refused', 'Declined'))


def historical_comparisons(cetta, folder, work, timeout):
    """Keep alternative proofs on the same expression table, including explicit transports."""
    from conversion_paths import cases, stock_accepts

    for release in ('4.36.0', '4.37.0', '4.37.1'):
        requests, expected = [], {}
        for case in cases(release):
            path = folder / f'{release}-{case.family}-{case.claim}-{case.proof}.ndjson'
            if path in expected:
                raise ValueError(f'duplicate comparison {path.name}')
            path.write_bytes(case.data)
            requests.append((path, case.claim != 'wrong', work))
            expected[path] = stock_accepts(release, case)
        if len(requests) != 194:
            raise ValueError(f'incomplete conversion inventory for {release}')
        print(f'Checking {release} conversion paths with independent replay')
        if not conversion_policy(cetta, requests, expected, timeout):
            return False
    return True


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
        if contract == 'release':
            return (conversion_policy(cetta, paths, procedural, timeout) and
                    historical_comparisons(cetta, Path(folder), work, timeout))
        print('Checking derivability with independent replay')
        return exports(cetta, paths, timeout, procedural=procedural,
                       require_procedural=contract == 'stock')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('cetta', type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--editions', nargs='?', choices=('derivable', 'stock', 'release'), const='derivable',
                      help='check derivability, require full stock agreement, or check release policy declines')
    mode.add_argument('--arena', type=Path, help='directory containing good/, bad/ and optional either/ export suites')
    mode.add_argument('--broken', nargs='?', const='', choices=['', 'lean_kernel', 'lean_check'])
    mode.add_argument('--model', type=Path, metavar='PETTARUN')
    mode.add_argument('--export', nargs='+', type=Path, metavar='FILE')
    parser.add_argument('--require-rejection', action='store_true',
                        help='explicitly request the mandatory rejection check on bad/ inputs')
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
    if args.require_rejection and not args.arena:
        parser.error('--require-rejection requires --arena')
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
        return not exports(cetta, cases, args.timeout)
    if args.export:
        return not exports(cetta, [(f, True, work) for f in args.export], args.timeout)
    import check_binder_reads
    check_binder_reads.verify(cetta)
    if not family_round_trips(cetta, args.timeout):
        return 1
    release_round_trips(cetta)
    opaque_round_trips(cetta, args.timeout)
    observation_round_trips(cetta, args.timeout)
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
