"""Generate small theories and an extension of each. Where bs:validate-cover-hop accepts the extension, every state of the
old theory must have the same successors in both.

usage: check_random_growth.py ENGINE LANG FIRST_SEED COUNT WORKERS OUT
"""
import json
import os
import random
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

engine, lang, first, count, workers, out = sys.argv[1], sys.argv[2], *map(int, sys.argv[3:6]), Path(sys.argv[6]).resolve()
out.mkdir(parents=True, exist_ok=True)
root = Path(__file__).resolve().parents[2]
BATCH = 4

KINDS = {'HashBag': ('{', '}'), 'HashSet': ('#{', '}'), 'Vec': ('[', ']')}


def theory(rng):
    """constructors: name -> (parameters, result sort, written options); a parameter is a sort or (kind, sort)"""
    cons = {'A': ([], 'T', ''), 'B': ([], 'T', '')}
    sorts = ['T']
    if rng.random() < .3:
        sorts.append('U')
        cons['Cu'] = ([], 'U', '')
    if rng.random() < .6:
        cons['W'] = ([rng.choice(sorts)], 'T', '')
    if rng.random() < .3:
        cons['P'] = ([rng.choice(sorts), 'T'], rng.choice(sorts), '')
    if rng.random() < .65:
        for name, kind in (('Bag', 'HashBag'), ('Set', 'HashSet'), ('Seq', 'Vec')):
            if rng.random() < .5:
                opts = ''
                x = rng.random()
                if x < .25:
                    opts = 'bare'
                elif x < .33:
                    opts = 'bare, flatten'
                elif x < .38:
                    opts = 'bare, flatten, unit "A"'
                cons[name] = ([(kind, 'T')], 'T', opts)
    return sorts, cons


def show_constructor(name, params, sort, opts):
    parts, words = [], [f'"{name.lower()}("']
    for i, p in enumerate(params):
        v = f'x{i}'
        parts.append(f'{v}:{p}' if isinstance(p, str) else f'{v}:{p[0]}({p[1]})')
        words.append(v if isinstance(p, str) else f'{v} sep(",")')
        if i + 1 < len(params):
            words.append('";"')
    words.append('")"')
    return f'{name} . {", ".join(parts)} |- {" ".join(words)} : {sort}' + (f' ![{opts}]' if opts else '') + ';'


def pattern(rng, cons, sort, depth, vars_, new):
    """a pattern of the sort; variables from vars_ (name -> type) or, on the left side, new ones"""
    usable = [v for v, t in vars_.items() if t == sort]
    if (depth == 0 or rng.random() < .4) and (new or usable):
        if new and (not usable or rng.random() < .85):
            v = f'v{len(vars_)}'
            vars_[v] = sort
            return v
        return rng.choice(usable)
    options = [c for c, (ps, s, _) in cons.items() if s == sort and (depth or not ps)]
    if not options:
        return rng.choice(usable) if usable else None
    c = rng.choice(options)
    return headed(rng, cons, c, depth, vars_, new)


def headed(rng, cons, c, depth, vars_, new):
    args = []
    for p in cons[c][0]:
        if isinstance(p, str):
            a = pattern(rng, cons, p, max(depth - 1, 0), vars_, new)
        else:
            a = collection(rng, cons, p, max(depth - 1, 0), vars_, new)
        if a is None:
            return None
        args.append(a)
    return f'"{c}"({", ".join(args)})'


def collection(rng, cons, p, depth, vars_, new):
    kind, elem = p
    a, b = KINDS[kind]
    members = [pattern(rng, cons, elem, depth, vars_, new) for _ in range(rng.choice((0, 1, 1, 2)))]
    if None in members:
        return None
    rests = [v for v, t in vars_.items() if t == p]
    if new and rng.random() < .6:
        v = f'r{len(vars_)}'
        vars_[v] = p
        members.append('...' + v)
    elif not new and rests and rng.random() < .7:
        members.append('...' + rng.choice(rests))
    return f'{a}{", ".join(members)}{b}'


def rule(rng, cons, number, loose):
    for _ in range(30):
        vars_ = {}
        heads = [c for c in cons if cons[c][1] == 'T']
        left = headed(rng, cons, rng.choice(heads), 1, vars_, True)
        if left is None:
            continue
        scope = dict(vars_)
        if loose:
            scope['free'] = 'T'
        right = pattern(rng, cons, 'T', 1, scope, False)
        if right is None or right == left:
            continue
        used = [v for v in scope if re.search(rf'\b{v}\b', left + ' ' + right)]
        context = ', '.join(f'{v}:{t}' if isinstance(t, str) else f'{v}:{t[0]}({t[1]})' for v, t in scope.items() if v in used)
        return f'R{number} . {context} |- {left} ~> {right};', left, right
    return None


def states(cons, limit, rng):
    by = {'T': [], 'U': []}
    for c, (ps, s, _) in cons.items():
        if not ps:
            by[s].append((c,))
    for _ in range(2):
        more = {'T': [], 'U': []}
        for c, (ps, s, _) in cons.items():
            if not ps:
                continue
            if len(ps) == 1 and not isinstance(ps[0], str):
                pool = by[ps[0][1]]
                more[s].append((c,))
                for x in rng.sample(pool, min(3, len(pool))):
                    more[s].append((c, x))
                    y = rng.choice(pool)
                    more[s].append((c, x, y))
            else:
                for _ in range(3):
                    if all(by[p] for p in ps):
                        more[s].append((c, *(rng.choice(by[p]) for p in ps)))
        for s in by:
            by[s] += [t for t in more[s] if t not in by[s]]
    pick = by['T']
    return pick if len(pick) <= limit else rng.sample(pick, limit)


def term(t):
    return '("' + t[0] + '"' + ''.join(' ' + term(x) for x in t[1:]) + ')'


def make(seed):
    rng = random.Random(seed)
    sorts, cons = theory(rng)
    rules = [r for r in (rule(rng, cons, i, rng.random() < .08) for i in range(rng.choice((1, 2, 2, 3)))) if r]
    equation = ''
    if rng.random() < .15:
        r = rule(rng, cons, 9, False)
        if r:
            equation = f'Equations {{ E{r[0][1:].replace("~>", "=")} }}'
    new_sorts, grown = [], []
    kinds = []
    for i in range(rng.choice((1, 1, 2))):
        name = f'N{i}'
        x = rng.random()
        if x < .2 and 'V' not in new_sorts:
            new_sorts.append('V')
        sort = rng.choice(new_sorts) if new_sorts and rng.random() < .7 else rng.choice(sorts)
        every = sorts + new_sorts
        y = rng.random()
        if y < .3:
            ps, opts = [], ''
        elif y < .5:
            ps, opts = [rng.choice(every) for _ in range(rng.choice((1, 2)))], ''
        else:
            ps = [(rng.choice(list(KINDS)), rng.choice(every))]
            opts = rng.choice(('', '', 'bare', 'bare', 'bare, flatten', 'bare, flatten, unit "A"', 'bare, unit "A"', 'bare, flatten, unit "N9"'))
            if 'N9' in opts:
                grown.append(show_constructor('N9', [], sort, ''))
        kinds.append(opts or ('plain' if ps else 'constant'))
        grown.append(show_constructor(name, ps, sort, opts))
    extra = ''
    if rng.random() < .1:
        r = rule(rng, cons, 7, False)
        if r:
            extra = f'Rewrites {{ X{r[0]} }}'
    text = (f'Module Fuzz{seed} {{\n  Theory Old() {{\n    Types {{ {" ".join(s + ";" for s in sorts)} }}\n    Terms {{\n'
            + ''.join('      ' + show_constructor(c, *v) + '\n' for c, v in cons.items())
            + f'    }}\n    {equation}\n    Rewrites {{ {" ".join(r[0] for r in rules)} }}\n  }}\n'
            f'  Theory Grown() {{\n    Old()\n    ' + (f'Types {{ {" ".join(s + ";" for s in new_sorts)} }}\n    ' if new_sorts else '')
            + f'Terms {{ {" ".join(grown)} }}\n    {extra}\n  }}\n  theory Old()\n}}\n')
    return text, states(cons, 10, rng), {'kinds': kinds, 'equation': bool(equation), 'extra': bool(extra), 'collections': sum(bool(v[0]) and not isinstance(v[0][0], str) for v in cons.values())}


HEAD = '''!(import! &self "LIB/tcalc_gslt_family.metta")
(= (one $c) (case $c ((() none-at-all) (($x) $x) ($m (several $m)))))
(= (stage-of $file $name) (one (collapse (gslt:compile-probe-stage (stage $file $name) LNil))))
(= (hop $file) (one (collapse (bs:validate-cover-hop (stage $file "Old") (to (stage $file "Grown") (interpret (sorts) (operators) (judgments))) LNil (gslt:stage-allowance 30000 presentation)))))
(= (verdict $x) (case $x (((Ok $_) accepted) ((gslt:refused $why $_2) refused) ($other (other $other)))))
(: ask (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (ask $n $k $sp0 $p0 $p1 $prof $x)
   (case (one (collapse (gslt:form-probe-point $sp0 "T" $x $prof)))
     (((Ok (StagePoint $_ (Object $s) $c))
       (println! (MOVES $n $k (one (collapse (bs:moves $p0 $prof (point $s $c))))
                              (one (collapse (bs:moves $p1 $prof (point $s $c)))))))
      ($bad (println! (UNFORMED $n $k $bad))))))
(: walk (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (walk $n $k $sp0 $p0 $p1 $prof ()) done)
'''


def program(cases, folder):
    text = [HEAD.replace('LIB', str(root / 'lib'))]
    for seed, source, points, _ in cases:
        file = folder / f'{seed}.module'
        file.write_text(source)
        f = json.dumps(str(file))
        asks = '\n'.join(f'        ($a{k} (ask {seed} {k} $sp0 $p0 $p1 $prof {term(p)}))' for k, p in enumerate(points))
        text.append(f'''!(let $v (verdict (hop {f}))
   (let $_ (println! (VERDICT {seed} $v))
     (if (== $v accepted)
         (let* (($prof (gslt:stage-profile 30000 presentation))
                ((Ok $sp0) (stage-of {f} "Old")) ((Ok $sp1) (stage-of {f} "Grown"))
                ((StageProgram $u0 $w0 $p0) $sp0) ((StageProgram $u1 $w1 $p1) $sp1)
{asks})
           done)
         done)))''')
    file = folder / f'{cases[0][0]}.metta'
    file.write_text('\n'.join(text) + '\n')
    return file


def read(text):
    """atoms of one line"""
    stack = [[]]
    for tok in re.findall(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()]+', text):
        if tok == '(':
            stack.append([])
        elif tok == ')':
            t = tuple(stack.pop())
            stack[-1].append(t)
        else:
            stack[-1].append(tok)
    return stack[0]


def items(x):
    out = []
    while isinstance(x, tuple) and len(x) == 3 and x[0] == 'LCons':
        out.append(x[1])
        x = x[2]
    return out if x == 'LNil' else None


def canon(x, kind=None):
    """members of a bag in any order, of a set once"""
    if not isinstance(x, tuple):
        return x
    if len(x) >= 3 and x[0] == 'coll':
        members = items(x[2])
        if members is not None:
            m = [canon(y) for y in members]
            if x[1] == 'bag':
                m.sort(key=repr)
            elif x[1] == 'set':
                m = sorted(set(m), key=repr)
            return ('coll', x[1], tuple(m), *x[3:])
    return tuple(canon(y) for y in x)


def run(batch):
    folder = out / 'work'
    folder.mkdir(exist_ok=True)
    cases = [(s, *make(s)) for s in batch]
    file = program(cases, folder)
    try:
        r = subprocess.run([engine, '--lang', lang, str(file)], capture_output=True, text=True, timeout=400, cwd=root)
        text = r.stdout
    except subprocess.TimeoutExpired as e:
        text = (e.stdout or b'').decode(errors='replace')
    verdicts, moves, unformed = {}, {}, Counter()
    for line in text.splitlines():
        if line.startswith('(VERDICT '):
            _, n, v = read(line)[0]
            verdicts[int(n)] = v
        elif line.startswith('(MOVES '):
            _, n, k, a, b = read(line)[0]
            moves.setdefault(int(n), {})[int(k)] = (a, b)
        elif line.startswith('(UNFORMED '):
            unformed[int(read(line)[0][1])] += 1
    result = []
    for seed, source, points, info in cases:
        v = verdicts.get(seed, 'silent')
        bad = []
        for k, (a, b) in moves.get(seed, {}).items():
            xs = items(a[1]) if isinstance(a, tuple) and a[0] == 'Ok' else None
            ys = items(b[1]) if isinstance(b, tuple) and b[0] == 'Ok' else None
            if xs is None or ys is None:
                bad.append((k, 'unanswered', str(a)[:200], str(b)[:200]))
            elif {repr(canon(x)) for x in xs} != {repr(canon(y)) for y in ys}:
                bad.append((k, term(points[k]), sorted({repr(canon(x)) for x in xs})[:4], sorted({repr(canon(y)) for y in ys})[:4]))
        result.append((seed, v if isinstance(v, str) else repr(v)[:200], len(moves.get(seed, {})), unformed[seed], bad, info))
    return result


batches = [range(s, min(s + BATCH, first + count)) for s in range(first, first + count, BATCH)]
total, ledger = Counter(), []
with ThreadPoolExecutor(workers) as pool:
    for rows in pool.map(run, batches):
        for seed, v, asked, unformed, bad, info in rows:
            total[v[:30]] += 1
            total['points asked'] += asked
            total['points not formed'] += unformed
            if v == 'accepted':
                for k in info['kinds']:
                    total[f'accepted with {k}'] += 1
                total['accepted with equation'] += info['equation']
                total['accepted with collections'] += bool(info['collections'])
            ledger.append((seed, v, asked, unformed, bad, info))
            for b in bad:
                print('DIFFERENT', seed, b)
(out / 'ledger.json').write_text(json.dumps(ledger, indent=0, default=str))
for k, n in sorted(total.items()):
    print(n, k)
