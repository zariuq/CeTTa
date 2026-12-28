"""Rewrite the family declarations of a .module file in ways that cannot change an answer, and compare the answers.

usage: check_family_rewriting.py ENGINE OUT SEEDS WORKERS [FILE...]

Each rewriting works on tokens. Definitions, bound names, questions and families get other names, a bound name takes the
name of a definition that its scope does not use, definitions change their order, a use is replaced by an alias or by the
body of the definition, a closed subexpression becomes a definition, and spaces and comments change. Constructors, sorts,
rules and theories get other names in the whole file, and the names in the answer are read back.
"""
import json
import os
import random
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from guest_derivations import forms as read_forms

C = Path(__file__).resolve().parents[2]
FILES = ['examples/IndexedVisits.module', 'examples/TwoVisits.module', 'examples/LinkedVisits.module', 'examples/PermissionRows.module',
         'examples/StepOrPath.module', 'examples/EffectiveGrowth.module', 'examples/FlatGrowth.module', 'tests/tcalc/family_conditions.module',
         'tests/tcalc/sparse_offers.module']
TOKEN = re.compile(r'--[^\n]*|"(?:\\.|[^"\\])*"|«[^»]*»|[A-Za-z_][A-Za-z0-9_\']*|\d+|\s+|~>\*|~>|\|-|.', re.S)
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*\Z")


def tokens(text):
    return TOKEN.findall(text)


def blank(t):
    return t.isspace() or t.startswith('--')


class Family:
    """The statements of one family: a list of (kind, name, body tokens)."""

    def __init__(self, name, body):
        self.name, self.items = name, []
        depth, current = 0, []
        for t in body:
            if blank(t):
                current.append(' ')
                continue
            if t in '([{': depth += 1
            if t in ')]}': depth -= 1
            if t == ';' and depth == 0:
                self.add(current); current = []
            else:
                current.append(t)
        assert not [t for t in current if t != ' '], current

    def add(self, ts):
        ts = [t for t in ts if t != ' ']
        kind = 'def'
        if ts[0] == 'ask': kind, ts = 'ask', ts[1:]
        assert NAME.match(ts[0]) and ts[1] == '=', ts[:6]
        self.items.append([kind, ts[0], ts[2:]])

    def defs(self):
        return [n for k, n, _ in self.items if k == 'def']

    def text(self, r=None):
        out = [f'Family {self.name} {{']
        for kind, name, body in self.items:
            out.append('  ' + ('ask ' if kind == 'ask' else '') + name + ' = ' + layout(body, r) + ';')
            if r and r.random() < .3: out.append('  -- ' + r.choice(['x = 1;', 'ask', '"', '}', 'each[i] (', '«']))
        return '\n'.join(out + ['}'])


def layout(body, r):
    if r is None: return ' '.join(body) if False else join(body)
    gaps = ['', '', '', ' ', '\n    ', '  -- (;\n ']
    out = []
    for a, b in zip(body, body[1:] + ['']):
        out.append(a)
        need = bool(re.match(r"[A-Za-z0-9_']", b[:1] or ' ')) and bool(re.search(r"[A-Za-z0-9_']\Z", a))
        g = r.choice(gaps)
        # `^x.` and `free` stay as they are written
        if a in '^@' or b in ('.',) or a == '.': g = ''
        out.append(g if g or not need else ' ')
    return ''.join(out)


def join(body):
    out = []
    for a, b in zip(body, body[1:] + ['']):
        out.append(a)
        if re.match(r"[A-Za-z0-9_']", b[:1] or ' ') and re.search(r"[A-Za-z0-9_']\Z", a): out.append(' ')
    return ''.join(out)


def split(text):
    """The file as pieces: plain text and families."""
    ts, pieces, plain, i = tokens(text), [], [], 0
    while i < len(ts):
        if ts[i] == 'Family':
            j = i + 1
            while blank(ts[j]): j += 1
            name = ts[j]
            while ts[j] != '{': j += 1
            depth, k = 1, j + 1
            while depth:
                depth += (ts[k] == '{') - (ts[k] == '}')
                k += 1
            pieces += [''.join(plain), Family(name, ts[j + 1:k - 1])]; plain = []; i = k
        else:
            plain.append(ts[i]); i += 1
    return pieces + [''.join(plain)]


def scopes(body):
    """For each token position the set of bound names around it, and the binders as (position of the name, first and last position of the scope)."""
    close, stack, end = {}, [], {}
    for i, t in enumerate(body):
        if t in ('(', '[', '{'): stack.append(i)
        if t in (')', ']', '}'): close[stack.pop()] = i
    def scope_end(i):
        depth = 0
        for j in range(i, len(body)):
            if body[j] in ('(', '[', '{'): depth += 1
            if body[j] in (')', ']', '}'):
                if depth == 0: return j
                depth -= 1
            if body[j] == ',' and depth == 0: return j
        return len(body)
    binders = []
    for i, t in enumerate(body):
        if t == 'each' and body[i + 1] == '[' and body[i + 3] == ']': binders.append((i + 2, i + 4, scope_end(i + 4)))
        if t == '^' and i + 2 < len(body) and NAME.match(body[i + 1]) and body[i + 2] == '.': binders.append((i + 1, i + 3, scope_end(i + 3)))
    around = [set() for _ in body]
    for p, a, b in binders:
        for j in range(a, b): around[j].add(body[p])
    return binders, around


def uses(body, name):
    """Positions where `name` refers to a definition of the family."""
    binders, around = scopes(body)
    skip = {p for p, _, _ in binders}
    return [i for i, t in enumerate(body) if t == name and i not in skip and name not in around[i]
            and not (i + 1 < len(body) and body[i + 1] == '(' )]


def free_names(body, known):
    return {n for n in known if uses(body, n)}


KEYWORDS = {'ask', 'each', 'free', 'by', 'declared', 'step', 'yes', 'no', 'as', 'all'}


def rename_definitions(f, r):
    names = {n: f'{r.choice("abstuvw")}{r.randrange(100, 999)}_{n}' for n in f.defs()}
    for item in f.items:
        marks = [(i, names[n]) for n in names for i in uses(item[2], n)]
        for i, new in marks: item[2][i] = new
        if item[0] == 'def': item[1] = names[item[1]]


def rename_bound(f, r, shadow):
    """Other bound names; with `shadow`, the name of a definition that the scope does not mention."""
    for item in f.items:
        body = item[2]
        for p, a, b in scopes(body)[0]:
            old = body[p]
            inner = {body[q] for q, x, y in scopes(body)[0] if a <= q < b}
            if old in inner: continue
            if shadow:
                pool = [n for n in f.defs() if n not in body[a:b] and n not in inner and n not in KEYWORDS]
                if not pool: continue
                new = r.choice(pool)
            else:
                new = f'k{r.randrange(100, 999)}'
                if new in body: continue
            for j in range(a, b):
                if body[j] == old and not (body[j - 1] == '^' and body[j + 1] == '.') : body[j] = new
            body[p] = new


def reorder(f, r):
    """Any order in which a definition stands before its uses."""
    known, items, out = set(f.defs()), list(f.items), []
    # A later definition of the same name would change the meaning.
    if len(known) != len(f.defs()): return
    needs = {id(x): free_names(x[2], known) for x in items}
    placed = set()
    while items:
        ready = [x for x in items if needs[id(x)] <= placed]
        x = r.choice(ready)
        items.remove(x); out.append(x)
        if x[0] == 'def': placed.add(x[1])
    f.items = out


def places(f):
    """All uses of definitions: (item index, position, name)."""
    return [(k, i, n) for k, item in enumerate(f.items) for n in f.defs() for i in uses(item[2], n)]


def alias(f, r):
    for _ in range(3):
        at = places(f)
        if not at: return
        k, i, n = r.choice(at)
        new = f'alias{r.randrange(1000, 9999)}'
        f.items[k][2][i] = new
        f.items.insert(k, ['def', new, [n]])


def inline(f, r):
    for _ in range(3):
        at = places(f)
        if not at: return
        k, i, n = r.choice(at)
        body = next(x[2] for x in f.items if x[0] == 'def' and x[1] == n)
        around = scopes(f.items[k][2])[1][i]
        if around & set(body) or len(body) > 400: continue
        # a listing `each[i] e` reaches to the end of its argument, as it does in its own definition
        f.items[k][2][i:i + 1] = body


def extract(f, r):
    for _ in range(3):
        k = r.randrange(len(f.items))
        body = f.items[k][2]
        binders, around = scopes(body)
        starts = [i for i, t in enumerate(body) if NAME.match(t) and i + 1 < len(body) and body[i + 1] == '(' and i > 0 and body[i - 1] in '(,' and not around[i]]
        if not starts: continue
        i = r.choice(starts); depth, j = 0, i + 1
        while True:
            depth += (body[j] in ('(', '[', '{')) - (body[j] in (')', ']', '}'))
            j += 1
            if depth == 0: break
        new = f'part{r.randrange(1000, 9999)}'
        part = body[i:j]
        f.items.insert(k, ['def', new, part])
        body[i:j] = [new]


def unused(f, r):
    defs = [x for x in f.items if x[0] == 'def']
    for x in r.sample(defs, min(2, len(defs))):
        f.items.insert(f.items.index(x) + 1, ['def', f'spare{r.randrange(1000, 9999)}', list(x[2])])


def names_of_theories(text):
    """Constructors, sorts, rules and theories that the file declares itself, outside the families."""
    plain = ''.join(p for p in split(text) if isinstance(p, str))
    plain = re.sub(r'--[^\n]*', '', plain)
    found = set(re.findall(r'\bTheory\s+([A-Z]\w*)', plain)) | set(re.findall(r'(?:^|[{;])\s*([A-Z]\w*)\s*[.:]\s', plain, re.M))
    for block in re.findall(r'\bTypes\s*\{([^}]*)\}', plain): found |= set(re.findall(r'[A-Z]\w*', block))
    return sorted(found - {'Type', 'Family', 'Theory', 'Module', 'Terms', 'Types', 'Rewrites', 'Equations', 'Judgments', 'Inferences', 'Inductives'})


def rename_theories(text, r):
    names = {n: f'{r.choice("KLMQR")}{n[::-1].lower()}{r.randrange(10, 99)}' for n in names_of_theories(text)}
    out = []
    for t in tokens(text):
        out.append(t if t.startswith('--') else re.sub(r"(?<![\w'])[A-Z]\w*", lambda m: names.get(m.group(0), m.group(0)), t))
    return ''.join(out), {v: k for k, v in names.items()}


def asks(text):
    return [(f.name, n) for f in split(text) if isinstance(f, Family) for k, n, _ in f.items if k == 'ask']


KINDS = ['definitions', 'bound', 'shadow', 'order', 'alias', 'inline', 'extract', 'unused', 'layout', 'theories', 'asks', 'all']


def rewrite(text, kind, seed):
    r = random.Random(f'{kind}{seed}')
    back = {}
    if kind in ('theories', 'all'): text, back = rename_theories(text, r)
    pieces = split(text); question = {}
    for f in pieces:
        if not isinstance(f, Family): continue
        old = f.name
        chosen = KINDS[:-2] if kind == 'all' else [kind]
        r2 = random.Random(f'{kind}{seed}{old}')
        for k in chosen:
            if k == 'order': reorder(f, r2)
            if k == 'alias': alias(f, r2)
            if k == 'inline': inline(f, r2)
            if k == 'extract': extract(f, r2)
            if k == 'unused': unused(f, r2)
            if k == 'bound': rename_bound(f, r2, False)
            if k == 'shadow': rename_bound(f, r2, True)
        if 'definitions' in chosen: rename_definitions(f, r2)
        if kind in ('asks', 'all'):
            f.name = 'Fam' + str(r2.randrange(100, 999)) + old
            for item in f.items:
                if item[0] == 'ask': new = f'q{r2.randrange(100, 999)}{item[1]}'; question[old, item[1]] = (f.name, new); item[1] = new
        else:
            for item in f.items:
                if item[0] == 'ask': question[old, item[1]] = (f.name, item[1])
    r3 = random.Random(f'layout{seed}')
    out = ''.join(p if isinstance(p, str) else p.text(r3 if kind in ('layout', 'all') else None) for p in pieces)
    return out, question, back


def run(engine, path, wanted, out, unit, high):
    forms = [f'!(gslt:run-family {json.dumps(str(path))} "{a}" "{b}" LNil (rounds 0 {high} {unit}))' for a, b in wanted]
    text = '!(import! &self "lib/tcalc_gslt_family.metta")\n' + '\n'.join(forms) + '\n'
    started = time.time()
    p = subprocess.run([engine, '--lang', 'petta', '-e', text], cwd=C, capture_output=True, text=True, timeout=LIMIT)
    lines = p.stdout.splitlines()
    out.write_text('\n'.join(lines[1:]) + '\n' + p.stderr)
    if p.returncode or lines[:1] != ['true'] or len(lines) != 1 + len(forms):
        raise ValueError(f"{path}: expected import and {len(forms)} answers, got {len(lines)} lines, exit {p.returncode}: {p.stderr[-300:]}")
    return lines[1:], round(time.time() - started), p.stderr[-300:]


def read_back(line, back, path):
    """Compare lexical scope, proof order, and every occurrence of every covered edge."""
    def visit(t, scope):
        if isinstance(t, str):
            if t in scope:
                return ('bound', scope.index(t))
            return re.sub(r"[A-Za-z_][\w']*", lambda m: back.get(m[0], m[0]), t)
        if len(t) == 2 and isinstance(t[0], str) and t[0].endswith('.') and NAME.fullmatch(t[0][:-1]):
            return ('binder', visit(t[1], (t[0][:-1], *scope)))
        if len(t) == 3 and t[:2] == ('stage', json.dumps(str(path))):
            return ('stage', None, visit(t[2], scope))
        if len(t) == 2 and t[0] == 'coverage':
            edges, rows = [], t[1]
            while isinstance(rows, tuple) and len(rows) == 3 and rows[0] == 'LCons':
                edges.append(visit(rows[1], scope))
                rows = rows[2]
            if rows != 'LNil':
                raise ValueError(f"incomplete coverage list {rows!r}")
            return ('coverage', tuple(sorted(edges, key=repr)))
        return tuple(visit(x, scope) for x in t)

    [answer] = read_forms(line)
    if not isinstance(answer, tuple) or len(answer) < 2 or answer[0] not in ('Ok', 'not-yet'):
        raise ValueError(f"unrecognized answer {line[:160]}")
    return visit(answer, ())


def controls():
    def read(x):
        return read_back('(Ok ' + x + ')', {}, 'current.module')
    assert read('(x. (y. x))') == read('(a. (b. a))')
    assert read('(x. (y. x))') != read('(a. (a. a))')
    assert read('(x. free)') != read('(x. x)')
    assert read('(stage "current.module" "Base")') != read('(stage "other.module" "Base")')
    orders = ['(LCons a (LCons b LNil))', '(LCons b (LCons a LNil))', '(LCons b LNil)']
    a, b, shorter = [read('(coverage ' + x + ')') for x in orders]
    assert a == b and a != shorter and a != read('(coverage (LCons a (LCons a (LCons b LNil))))')
    assert read(orders[0]) != read(orders[1])


LIMIT = float(os.environ['LIMIT']) if 'LIMIT' in os.environ else None
if __name__ == '__main__':
    controls()
    engine, out, seeds, workers = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), int(sys.argv[3]), int(sys.argv[4])
    files = sys.argv[5:] or FILES; kinds = os.environ.get('KINDS', ' '.join(KINDS)).split()
    unit, high = int(os.environ.get('UNIT', '12000')), int(os.environ.get('HIGH', '3'))
    out.mkdir(parents=True, exist_ok=True)
    # A rewritten file lies beside the originals of its imports.
    base, jobs = {}, []
    for file in files:
        source = (C / file).read_text(); place = out / Path(file).stem; place.mkdir(exist_ok=True)
        for x in (C / file).parent.glob('*.module'):
            if not (place / x.name).exists(): (place / x.name).symlink_to(x)
        jobs.append((file, None, 0, source, {q: q for q in asks(source)}, {}))
        for kind in kinds:
            for seed in range(1, seeds + 1):
                text, question, back = rewrite(source, kind, seed)
                if text != source: jobs.append((file, kind, seed, text, question, back))

    def one(job):
        file, kind, seed, text, question, back = job
        place = out / Path(file).stem
        path = place / (f'{kind}{seed}.module' if kind else 'original.module')
        path.write_text(text)
        answers, took, note = run(engine, path, list(question.values()), path.with_suffix('.out'), unit, high)
        return file, kind, seed, {q: read_back(a, back, path) for q, a in zip(question, answers, strict=True)}, took, note

    with ThreadPoolExecutor(workers) as pool: results = list(pool.map(one, jobs))
    first = {r[0]: r for r in results if r[1] is None}
    bad = total = 0
    for file, r in first.items():
        print(file, r[4], 's', {('.'.join(q)): a[0] for q, a in r[3].items()}, r[5][:200].replace('\n', ' '))
    for file, kind, seed, answers, took, note in results:
        if kind is None: continue
        if set(answers) != set(first[file][3]):
            raise ValueError(f"{file}: changed question inventory")
        for q, a in answers.items():
            total += 1; expected = first[file][3][q]
            if a != expected:
                bad += 1; print('DIFFERENT', file, kind, seed, '.'.join(q), took, 's\n   was', repr(expected)[:260], '\n   now', repr(a)[:260], '\n  ', note[:200].replace('\n', ' '))
    print('answers compared', total, 'different', bad)
    sys.exit(int(bool(bad) or not total))
