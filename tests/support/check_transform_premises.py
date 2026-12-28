"""Random rules with a let premise against a model that tries every firing order.

usage: check_transform_premises.py ENGINE petta|he FIRST COUNT PERFILE OUT

The model knows nothing about the engine. A visit is one match of the stored
prefix, listed at entry. It asks the premise once, matches the rest of the
rule in the store of that moment, and then fires its candidates one by one.
A candidate fires if its reads and takes are stored and its premise still
gives the same value. The engine may visit in any order, so its result has to
be one of the results the model finds.
"""
import itertools
import random
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

engine, lang, first, count, per_file, out = (
    sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), Path(sys.argv[6]))
out.mkdir(parents=True, exist_ok=True)

# Premises: name -> (arity, MeTTa body for PeTTa, for HE, Python reading of the store)
def rows(store, head, *known):
    for atom, n in store.items():
        if atom[0] == head and len(atom) > len(known) and atom[1:1 + len(known)] == known:
            for _ in range(n):
                yield atom[1 + len(known):]

PREMISES = {
    'next': (0, '(match S (job $y) $y)', None, lambda s: [a[0] for a in rows(s, 'job')]),
    'allowed': (0, '(match S (ok $y) $y)', None, lambda s: [a[0] for a in rows(s, 'ok')]),
    'partner': (1, '(match S (pair $x $y) $y)', None, lambda s, x: [a[0] for a in rows(s, 'pair', x)]),
    'count': (0, '(length (collapse (match S (job $y) $y)))',
              '(let $all (collapse (match S (job $y) $y)) (size-atom $all))', lambda s: [len(list(rows(s, 'job')))]),
    'unused': (1, '(if (== (collapse (match S (used $x) yes)) ()) free (empty))',
               '(let $all (collapse (match S (used $x) yes)) (if (== $all ()) free (empty)))',
               lambda s, x: [] if list(rows(s, 'used', x)) else ['free']),
    'either': (0, '(superpose (1 2))', None, lambda s: [1, 2]),
    'marked': (0, '(match S (mark) yes)', None, lambda s: ['yes' for _ in rows(s, 'mark')]),
    'both': (1, '(let $a (partner $x) (match S (ok $a) $a))', None,
             lambda s, x: [a for (a,) in rows(s, 'pair', x) for _ in rows(s, 'ok', a)]),
}
HEADS = {'job': 1, 'ok': 1, 'pair': 2, 'mark': 0, 'used': 1, 'done': 2}


def generate(seed):
    r = random.Random(seed)
    store = Counter()
    for _ in range(r.randint(1, 4)):
        store['job', r.randint(1, 3)] += 1
    for _ in range(r.randint(0, 3)):
        store['ok', r.randint(1, 3)] += 1
    for _ in range(r.randint(0, 3)):
        store['pair', r.randint(1, 3), r.randint(1, 3)] += 1
    for _ in range(r.randint(0, 2)):
        store['mark',] += 1
    if r.random() < .3:
        store['used', r.randint(1, 3)] += 1
    bound = []
    sources = []
    if r.random() < .6:                      # a stored prefix
        head = r.choice(('job', 'ok'))
        sources.append((r.choice(('read', 'take')), (head, '$x')))
        bound.append('$x')
    name = r.choice([n for n, p in PREMISES.items() if p[0] <= len(bound)])
    sources.append(('let', '$p', name, tuple(bound[:PREMISES[name][0]])))
    bound.append('$p')
    for _ in range(r.randint(0, 2)):         # the rest depends on both
        head = r.choice(('job', 'ok', 'pair', 'mark'))
        args = []
        for i in range(HEADS[head]):
            if r.random() < .7:
                args.append(r.choice(bound))
            else:
                args.append(f'$v{len(sources)}{i}')
        bound += [a for a in args if a not in bound]
        sources.append((r.choice(('read', 'take', 'take')), (head, *args)))
    x = bound[0]
    template = r.choice([('done', x, '$p'), ('done', x, '$p'), ('used', x), ('job', 3)])
    published = r.random() < .5
    # Every firing has to take something, else a published rule never ends.
    if not any(s[0] == 'take' for s in sources):
        sources.append(('take', ('job', r.choice(bound) if r.random() < .5 else '$last')))
    return store, sources, template, published


def substitute(pattern, env):
    return tuple(env.get(a, a) if isinstance(a, str) else a for a in pattern)


def matches(store, pattern, env):
    pattern = substitute(pattern, env)
    for atom, n in list(store.items()):
        if n <= 0 or atom[0] != pattern[0] or len(atom) != len(pattern):
            continue
        new = dict(env)
        for p, a in zip(pattern[1:], atom[1:]):
            if isinstance(p, str) and p.startswith('$'):
                if new.setdefault(p, a) != a:
                    break
            elif p != a:
                break
        else:
            for _ in range(n):
                yield new, atom


def candidates(store, sources, env, footprint):
    """All complete matches of the remaining sources in this store."""
    if not sources:
        yield env, footprint
        return
    head, *rest = sources
    if head[0] == 'let':
        _, var, name, args = head
        values = PREMISES[name][3](store, *(env[a] for a in args))
        for value in values:
            yield from candidates(store, rest, {**env, var: value},
                                  footprint + [('asked', name, tuple(env[a] for a in args), value)])
        return
    mode, pattern = head
    taken = Counter(f[1] for f in footprint if f[0] == 'take')
    for new, atom in matches(store, pattern, env):
        yield from candidates(store, rest, new, footprint + [(mode, atom)])


def holds(store, footprint):
    takes = Counter(f[1] for f in footprint if f[0] == 'take')
    reads = {f[1] for f in footprint if f[0] == 'read'}
    for atom, n in takes.items():
        if store[atom] < n + (atom in reads):
            return False
    if any(store[atom] < 1 for atom in reads):
        return False
    return all(f[3] in PREMISES[f[1]][3](store, *f[2]) for f in footprint if f[0] == 'asked')


def outcomes(store, sources, template, published):
    """Every (answers, final store) over all orders of visits and candidates."""
    split = next(i for i, s in enumerate(sources) if s[0] == 'let')
    prefix, rest = sources[:split], sources[split:]
    visits = list(candidates(store, prefix, {}, []))
    found, seen = set(), set()

    def key(s):
        return frozenset((a, n) for a, n in s.items() if n > 0)

    def fire_all(s, group, answers, left):
        # Once the visit has asked its question, each candidate needs
        # only its footprint and result. Two orders with the same bag of
        # pending candidates, answers and store have the same futures.
        # Keep every copy. A skipped candidate consumes just its own turn.
        pending = Counter((tuple(fp), substitute(template, env)) for env, fp in group)
        seen_orders = set()

        def visit(current, given):
            state = (key(current), given, frozenset(pending.items()))
            if state in seen_orders:
                return
            seen_orders.add(state)
            enabled = {c for c in pending if holds(current, c[0])}
            if not enabled:
                step(current, given, left)
                return
            for candidate in tuple(pending):
                fp, made = candidate
                pending[candidate] -= 1
                if not pending[candidate]:
                    del pending[candidate]
                if candidate in enabled:
                    t = Counter(current)
                    t.subtract(f[1] for f in fp if f[0] == 'take')
                    if published:
                        t[made] += 1
                    visit(t, tuple(sorted(given + (made,), key=str)))
                else:
                    visit(current, given)
                pending[candidate] += 1

        visit(s, answers)

    def step(s, answers, left):
        state = (key(s), answers, tuple(sorted(map(repr, left))))
        if state in seen:
            return
        seen.add(state)
        if not left:
            found.add((answers, key(s)))
            return
        tried = set()
        for i, (env, fp) in enumerate(left):
            if repr((env, fp)) in tried:
                continue
            tried.add(repr((env, fp)))
            others = left[:i] + left[i + 1:]
            # A visit whose prefix has gone asks nothing.
            group = [c for c in candidates(s, rest, env, fp)] if holds(s, fp) else []
            fire_all(s, group, answers, others)

    step(Counter(store), (), visits)
    return found


def show(atom):
    return '(' + ' '.join(map(str, atom)) + ')'


def program(k, case):
    store, sources, template, published = case
    s = f'&s{k}'
    lines = [f'!(bind! {s} (new-space))']
    lines += [f'!(add-atom {s} {show(a)})' for a, n in store.items() for _ in range(n)]
    used = {x[2] for x in sources if x[0] == 'let'}
    if 'both' in used:
        used.add('partner')
    for name in sorted(used):
        arity, petta, he, _ = PREMISES[name]
        body = (he if lang == 'he' and he else petta).replace('S', s).replace('(partner ', f'(partner{k} ')
        lines.append(f'(= ({" ".join([name + str(k), *["$x"][:arity]])}) {body})')
    parts = []
    for src in sources:
        if src[0] == 'let':
            parts.append(f'(let {src[1]} ({" ".join([src[2] + str(k), *src[3]])}))')
        else:
            parts.append(show(src[1]) if src[0] == 'read' else f'(take {show(src[1])})')
    # The commas belong to the rule, the head keeps the answers data.
    rule = f'(, {" ".join(parts)})'
    call = f'(transform {s} {rule} {show(template)}{" " + s if published else ""})'
    lines.append(f'!(answers{k} (collapse {call}))')
    lines.append(f'!(left{k} (collapse (get-atoms {s})))')
    return '\n'.join(lines)


def read(text):
    tokens = re.findall(r'[()]|[^\s()]+', text)
    stack = [[]]
    for t in tokens:
        if t == '(':
            stack.append([])
        elif t == ')':
            done = tuple(stack.pop())
            stack[-1].append(done)
        else:
            stack[-1].append(int(t) if re.fullmatch(r'-?\d+', t) else t)
    return stack[0][0] if stack[0] else None


bad = skipped = checked = several = fired = 0
seeds = list(range(first, first + count))
for start in range(0, len(seeds), per_file):
    batch = []
    for k in seeds[start:start + per_file]:
        case = generate(k)
        try:
            batch.append((k, case, outcomes(*case)))
        except (OverflowError, RecursionError):
            skipped += 1
    text = '!(import! &self (library lib_transform))\n' + '\n'.join(program(k, c) for k, c, _ in batch) + '\n'
    path = out / f'{lang}{start + first}.metta'
    path.write_text(text)
    try:
        p = subprocess.run([engine, '--lang', lang, str(path)], capture_output=True, text=True, timeout=120)
        lines = p.stdout.splitlines()
    except subprocess.TimeoutExpired:
        print('TIME LIMIT', path)
        bad += len(batch)
        continue
    values = {}
    for line in lines:
        if lang == 'he' and line.startswith('['):
            line = line[1:-1]
        m = re.match(r'\((answers|left)(\d+) ', line)
        if m:
            values[m[1], int(m[2])] = read(line)[1]
    for k, case, expected in batch:
        checked += 1
        several += len(expected) > 1
        if ('answers', k) not in values or ('left', k) not in values:
            bad += 1
            print('NO ANSWER', k, path, p.stderr[-200:])
            continue
        answers, left = values['answers', k], values['left', k]
        published = case[3]
        fired += len(answers)
        got = (len(answers) if published else tuple(sorted(answers, key=str)),
               frozenset(Counter(left).items()))
        possible = {(len(a) if published else a, s) for a, s in expected}
        if got not in possible:
            bad += 1
            print('WRONG', k, path, '\n ', program(k, case).splitlines()[-2], '\n  engine', got,
                  '\n  model ', sorted(possible, key=str)[:3], len(possible))
print(f'{lang}: {checked} rules, {fired} firings, {several} with several possible results, '
      f'{skipped} too large for the model, {bad} wrong')
sys.exit(bad > 0 or skipped > 0 or fired == 0)
