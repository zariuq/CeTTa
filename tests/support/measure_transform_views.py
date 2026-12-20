"""Time a fresh maintained view, warm reads, and two base edits separately."""
import argparse
import json
import os
from pathlib import Path
import re
import statistics
import subprocess


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('binary', type=Path)
    p.add_argument('--edges', type=int, default=20)
    p.add_argument('--repetitions', type=int, default=5)
    args = p.parse_args()
    n = args.edges
    if n < 2 or args.repetitions < 1:
        p.error('need at least two edges and one trial')
    rules = '''((rule hop (read (edge $x $y)) (make (reach $x $y)))
                (rule join (read (reach $x $y) (edge $y $z)) (make (reach $x $z))))'''
    edges = ' '.join(f'($_ (add-atom $s (edge {i} {i+1})))' for i in range(n))
    indices = ' '.join(map(str, range(32)))
    reads = f'($answers (collapse (let $i (superpose ({indices})) (let (derived $key $body) (view:why $h (reach 0 {n})) (answer $i $key)))))'
    src = f'''!(import! &self (library lib_transform))
!(import! &self (library system))
!(let* (($s (new-space)) {edges}
    ($t0 (system:monotonic-ns)) ($h (view:open $s {rules})) ($t1 (system:monotonic-ns))
    {reads} ($t2 (system:monotonic-ns))
    ((removed $gone) (view:retract $h (edge 0 1))) ($t3 (system:monotonic-ns))
    ((added $back) (view:assert $h (edge 0 1))) ($t4 (system:monotonic-ns))
    ($routes (collapse (match $s (reach $x $y) found))))
  (measure (- $t1 $t0) (- $t2 $t1) (- $t3 $t2) (- $t4 $t3)
           (size-atom $gone) (size-atom $back) (size-atom $routes) (size-atom $answers)))'''
    trials = []
    for _ in range(args.repetitions):
        run = subprocess.run([args.binary.resolve(),'--lang','petta','--profile','extended','-e',src],
            capture_output=True,text=True,timeout=120,check=True,env=dict(os.environ,CETTA_SUPPORT_TRACE='1'))
        m = re.search(r'^\(measure (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)\)$',run.stdout,re.M)
        if not m or list(map(int,m.groups()[4:])) != [n+1,n+1,n*(n+1)//2,32]:
            raise AssertionError((run.stdout[-450:],run.stderr[-300:]))
        if 'view:retract answered' not in run.stderr or run.stderr.count('view:why answered') != 32:
            raise AssertionError('expected one maintained retraction and 32 maintained reads')
        trials.append(list(map(int,m.groups()[:4])))
    print(json.dumps(dict(edges=n,median_us=dict(zip(
        ['open','why_32','retract','assert'],[statistics.median(c)/1000 for c in zip(*trials)])),
        trials_ns=trials)))


if __name__ == '__main__':
    main()
