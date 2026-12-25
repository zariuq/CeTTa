"""Programs whose branches run in parallel (hyperpose) must answer as the same programs with the branches in turn (superpose).

usage: check_parallel_branches.py ENGINE LANG FIRST_SEED COUNT WORKERS OUT        LANG petta | he
A branch writes facts, equations and types, opens transactions and new spaces, rewrites, specializes and removes; each
writes under names of its own, so the order of the branches shows in no answer. What is printed is compared as a bag.
"""
import os
import random
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

engine, lang, first, count, workers, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), Path(sys.argv[6])
if not os.access(engine, os.X_OK):
    sys.exit('no engine at ' + engine)
out.mkdir(parents=True, exist_ok=True)
petta = lang == 'petta'
data = (lambda x: f'(quote {x})') if petta else (lambda x: x)

def seq(steps, last):
    """Run the steps in order for their effects, then give `last`."""
    text = last
    for s in reversed(steps):
        text = f'(let $v{random_name()} {s} {text})'
    return text

fresh = [0]
def random_name():
    fresh[0] += 1
    return fresh[0]

def branch(r, i):
    """One branch's expression, the questions asked afterwards, and what the program needs before."""
    n = r.choice([1, 1, 3, 12])
    k = f'b{i}'
    kind = r.choice(['facts', 'equations', 'types', 'space', 'spaceeq', 'txn', 'txneq', 'remove', 'fold', 'special', 'once', 'count',
                     'giveback', 'givebackeq', 'mixed', 'nested', 'call', 'rewrite'] + (['translated'] if petta else ['state']))
    before, after = [], []
    if kind == 'facts':
        e = seq([f'(add-atom &self (fact {k} {j}))' for j in range(n)], f'(done {k})')
        after = [f'!(match &self (fact {k} $x) (saw {k} $x))']
    elif kind == 'equations':
        e = seq([f'(add-atom &self (= (f{k}{j} $x) (+ $x {j})))' for j in range(n)], f'(done {k})')
        after = [f'!(f{k}{j} 100)' for j in range(n)]
    elif kind == 'types':
        e = seq([f'(add-atom &self (: t{k}{j} (-> Number Number)))' for j in range(n)] + [f'(add-atom &self (= (t{k}{j} $x) (* $x {j})))' for j in range(n)], f'(done {k})')
        after = [f'!(t{k}{j} 7)' for j in range(n)] + [f'!(get-type t{k}0)']
    elif kind == 'space':
        e = f'(let $s{i} (new-space) ' + seq([f'(add-atom $s{i} (in {k} {j}))' for j in range(n)], f'(match $s{i} (in $a $b) (got $a $b))') + ')'
    elif kind == 'spaceeq':
        e = f'(let $s{i} (new-space) ' + seq([f'(add-atom $s{i} (= (in{k} {j}) {j}))' for j in range(n)], f'(match $s{i} (= (in{k} $b) $c) (got $b $c))') + ')'
    elif kind == 'txn':
        e = '(transaction ' + seq([f'(add-atom &self (kept {k} {j}))' for j in range(n)], f'(done {k})') + ')'
        after = [f'!(match &self (kept {k} $x) (saw {k} $x))']
    elif kind == 'txneq':
        e = '(transaction ' + seq([f'(add-atom &self (= (g{k}{j} $x) (- $x {j})))' for j in range(n)], f'(done {k})') + ')'
        after = [f'!(g{k}{j} 50)' for j in range(n)]
    elif kind == 'remove':
        before = [f'(seed {k} {j})' for j in range(n + 1)]
        e = seq([f'(remove-atom &self (seed {k} {j}))' for j in range(n)], f'(done {k})')
        after = [f'!(match &self (seed {k} $x) (left {k} $x))']
    elif kind == 'fold':
        before = [f'(weight {k} {j})' for j in range(n)]
        e = f'(let $c{i} (collapse (match &self (weight {k} $w) $w)) (sum {k} (total $c{i})))'
        before += ['(= (total $l) (if (== $l ()) 0 (let $h (car-atom $l) (let $t (cdr-atom $l) (+ $h (total $t))))))']
    elif kind == 'special':
        before = ['(= (twice $f $x) ($f ($f $x)))', '(= (inc $x) (+ $x 1))', '(= (dbl $x) (* 2 $x))']
        e = f'(twice {r.choice(["inc", "dbl"])} {i})'
    elif kind == 'once':
        e = f'(once (superpose ({i} {i})))'
    elif kind == 'count':
        before = ['(= (count $n) (if (== $n 0) 0 (+ 1 (count (- $n 1)))))']
        e = f'(count {40 + i})'
    elif kind == 'giveback':
        e = f'(let $s{i} (new-space) ' + seq([f'(add-atom $s{i} (in {k} {j}))' for j in range(n)], f'(made $s{i})') + ')'
        after = ['MADE']
    elif kind == 'givebackeq':
        e = f'(let $s{i} (new-space) ' + seq([f'(add-atom $s{i} (= (m{k} $x) (n {j} $x)))' for j in range(n)], f'(made $s{i})') + ')'
        after = ['MADE']
    elif kind == 'mixed':
        e = seq([f'(add-atom &self (= (h{k} $x) (r $x {i})))', f'(add-atom &self (fact {k} 1))', f'(add-atom &self (: h{k} (-> Atom Atom)))'],
                f'(match &self (fact {k} $x) (inside {k} $x))')
        after = [f'!(h{k} 3)']
    elif kind == 'nested':
        e = f'(PAR ((+ {i} 1) (let $z{i} (add-atom &self (fact {k} 9)) (inner {k}))))'
        after = [f'!(match &self (fact {k} $x) (saw {k} $x))']
    elif kind == 'call':
        e = f'(let $z{i} (add-atom &self (= (c{k} $x) (+ $x {i}))) (c{k} 10))'
    elif kind == 'rewrite':
        before = [f'(job {k} {j})' for j in range(n)] + ['(= (plus1 $x) (+ $x 1))']
        e = f'(let $z{i} (transform (job {k} $x) (made {k} $x)) (done {k}))'
        after = [f'!(match &self (made {k} $x) (saw {k} $x))']
    elif kind == 'state':
        e = f'(let $st{i} (new-state 0) (let $z{i} (change-state! $st{i} {i}) (get-state $st{i})))'
    elif kind == 'translated':
        before = ['TRANSLATOR']
        e = seq([f'(add-atom &self (= (p{k}{j} $x) (tx:pair $x {j})))' for j in range(n)], f'(done {k})')
        after = [f'!(p{k}{j} 5)' for j in range(n)]
    return e, before, after

def program(seed, parallel):
    r = random.Random(seed)
    fresh[0] = 0
    parts = [branch(r, i) for i in range(1, r.choice([2, 2, 3, 4]) + 1)]
    before = []
    for _, b, _ in parts:
        before += [x for x in b if x not in before]
    lines = []
    if 'TRANSLATOR' in before:
        before.remove('TRANSLATOR')
        lines += ['(= (tx:pair $left $right) (quote (Pair $left $right)))', '!(add-translator-rule! tx:pair)']
    lines += before
    made = any('MADE' in a for _, _, a in parts)
    body = ' '.join(e for e, _, _ in parts).replace('(PAR ', '(hyperpose ' if parallel else '(superpose ')
    word = 'hyperpose' if parallel else 'superpose'
    if made:
        lines += [f'!(let $m ({word} ({body})) (case $m (((made $s) (match $s $y (held $y))) ($o $o))))']
    else:
        lines += [f'!({word} ({body}))']
    for _, _, a in parts:
        lines += [x for x in a if x != 'MADE']
    return '\n'.join(lines) + '\n'

def answers(text):
    text = re.sub(r'\$[A-Za-z_][\w#:~.\-]*', '$v', text)
    text = re.sub(r'0x[0-9a-f]+', '0x', text)
    if petta:
        return Counter(l.strip() for l in text.splitlines() if l.strip())
    c = Counter()
    for l in text.splitlines():
        depth, item = 0, ''
        for ch in l.strip().removeprefix('[').removesuffix(']'):
            depth += (ch == '(') - (ch == ')')
            if ch == ',' and depth == 0:
                c[item.strip()] += 1
                item = ''
            else:
                item += ch
        c[item.strip()] += 1
    return c

# hyperpose runs in HE's profile extended only.
options = ['--lang', lang, *(() if petta else ('--profile', 'extended'))]


def run(path):
    try:
        r = subprocess.run([engine, *options, str(path)], capture_output=True, text=True, errors='replace', timeout=60)
    except subprocess.TimeoutExpired:
        return 'no answer in time', '', ''
    return r.returncode, r.stdout, r.stderr

def one(seed):
    got = []
    for parallel in (True, False):
        p = out / f'{seed}{"p" if parallel else "s"}.metta'
        p.write_text(program(seed, parallel))
        got.append(run(p))
    (pc, po, pe), (sc, so, se) = got
    bad = ''
    if pc != sc or 'fatal' in pe or 'fatal' in po:
        bad = f'exit {pc} against {sc}: {(pe or po).strip()[-160:]}'
    elif answers(po) != answers(so):
        a, b = answers(po), answers(so)
        bad = f'only parallel {list((a - b).items())[:3]}  only in turn {list((b - a).items())[:3]}'
    elif not so.strip():
        bad = 'prints nothing'
    return seed, bad

bad = 0
with ThreadPoolExecutor(workers) as pool:
    for seed, why in pool.map(one, range(first, first + count)):
        if why:
            bad += 1
            if bad <= 25:
                print(seed, why[:330])
print(f'{lang}: {count} programs, {bad} differ')
sys.exit(bad > 0)
