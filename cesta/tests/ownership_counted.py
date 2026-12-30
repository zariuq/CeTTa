"""Counted objects: owned shares, what is read from an object, and where paths meet.

Every accepted program runs and leaves no object behind. A refused program that can go
wrong at run time does so here: it leaks, or a sanitizer or a wrong value stops it."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
from corpus import WORKSPACE
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent

FIXTURES = ROOT / 'tests/ownership/counted'
HEADER = (FIXTURES / 'obj.h').read_text()
CONTRACT = (FIXTURES / 'obj.h.ownership').read_text()
LIBRARY = (FIXTURES / 'obj.c').read_text()
DRIVER = (FIXTURES / 'driver.inc').read_text()
CASES = json.loads((FIXTURES / 'cases.json').read_text())

# The rows contain the C body, ownership clauses and caller observation.
ACCEPTED = CASES['ACCEPTED']
# The endless loop leaves by its jumps alone. It has no recorded plan.
WITHOUT_PLAN = CASES['WITHOUT_PLAN']
LEAK, STOP, WRONG = 'leak', 'stopped', 'wrong value'
# Refusals additionally give a marked line, diagnostic and runtime outcome.
REFUSED = CASES['REFUSED']
CONTRACTS = CASES['CONTRACTS']


def nested(kind, depth):
    """DEPTH loops within each other, each with a name of its own that its rounds change."""
    body = ' (void)n;'
    for i in reversed(range(depth)):
        head, tail = ('do {', '} while (n--);') if kind == 'do' else ('while (n--) {', '}')
        body = (f' Obj *v{i} = small(0); {head} v{i} = first(p); if (is_small(v{i})) continue;{body}'
                f' if (n == {i}) break; {tail}')
    return f'void f(Lent p, int n) {{{body} }}'


def branches(depth):
    return 'Fresh f(Given x, int n) {' + ''.join(
        f' if (n == {i}) {{ Obj *y = leaf({i}); unref(x); x = y; }} else if (is_small(x)) n++;' for i in range(10*depth)) + ' return x; }'


# The memory of a check grows with the size of the program and not with the number of its paths.
GROWTH = {'nested while': (lambda n: nested('while', n), 5), 'nested do': (lambda n: nested('do', n), 4), 'branches': (branches, 8)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cesta', type=Path, default=ROOT / 'build/cesta')
    parser.add_argument('--case')
    parser.add_argument('--admit', action='store_true', help='let the Lean model judge the recorded plans')
    parser.add_argument('--lean-root', type=Path, default=WORKSPACE / 'Mettapedia/lean/mettapedia')
    args = parser.parse_args()
    cesta = args.cesta.resolve()
    chosen = lambda cases: {n: c for n, c in cases.items() if args.case in (None, n)}
    accepted, refused, contracts = chosen({**ACCEPTED, **WITHOUT_PLAN}), chosen(REFUSED), chosen(CONTRACTS)
    work = Path(tempfile.mkdtemp(prefix='ownership-counted-', dir=ROOT / 'build'))
    flags = ['-std=c11', '-Wall', '-Wextra', '-Wno-unused-value']
    sanitize = ['-g', '-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-pie', '-no-pie']

    def run(command, **options):
        return subprocess.run(list(map(str, command)), capture_output=True, text=True, **options)

    def entry(source):
        return re.search(r'^[A-Z][\w *]*\bf\([^)]*\)|^(?:int|void|size_t) f\([^)]*\)', source, re.M)[0]

    def unit(name, source, items):
        path = work / (name + '.c')
        path.write_text('#include "obj.h"\n' + source + '\n')
        path.with_name(path.name + '.ownership').write_text('(cesta ownership-unit/1 (check-all) ' + items + ')\n')
        return path

    def driver(name, source, text):
        return f'#define f f_{name}\n{entry(source)};\nstatic int run_{name}(void) {{ {text} }}\n#undef f\n'

    def check(job):
        cc, name, source, items = job
        path = unit(f'{name}-{cc}', source, items.replace('(function f ', f'(function f_{name} '))
        return run([cesta, 'cc', '--cc', cc, *flags, *sanitize[:-1], '-I', work, f'-Df=f_{name}', '-c', path,
                    '-o', path.with_suffix('.o')])

    try:
        (work / 'obj.h').write_text(HEADER)
        (work / 'obj.h.ownership').write_text(CONTRACT)
        (work / 'obj.c').write_text(LIBRARY)
        with ThreadPoolExecutor(4) as pool:
            for cc in ('gcc', 'clang'):
                jobs = [(cc, name, source, items) for name, (source, items, _) in accepted.items()]
                for job, result in zip(jobs, pool.map(check, jobs)):
                    assert result.returncode == 0, (cc, job[1], result.stderr[-2000:])
                if jobs:
                    main_unit = work / f'main-{cc}.c'
                    main_unit.write_text(DRIVER + ''.join(driver(n, s, d) for n, (s, _, d) in accepted.items()) +
                        'int main(void) {\n' + ''.join(
                            f'  if (!run_{n}() || live) {{ printf("{n}: %zu objects left\\n",live); return 1; }}\n' for n in accepted) +
                        '  return 0;\n}\n')
                    objects = [work / f'{n}-{cc}.o' for n in accepted]
                    result = run([cc, *flags, *sanitize, '-I', work, main_unit, work / 'obj.c', *objects, '-o', work / f'main-{cc}'])
                    assert result.returncode == 0, result.stderr[-4000:]
                    result = run([work / f'main-{cc}'])
                    assert result.returncode == 0, (cc, result.stdout, result.stderr[-3000:])
                jobs = [(cc, name, source, items) for name, (source, items, *_) in refused.items()]
                for job, result in zip(jobs, pool.map(check, jobs)):
                    name = job[1]
                    source, _, message, _, _ = refused[name]
                    line = 2 + source[:source.index('/*!*/')].count('\n')
                    place = f'{name}-{cc}.c:{line}: '
                    said = result.stderr.split('\n')[0]
                    assert result.returncode and place in said and message in said, (cc, name, line, said)
                jobs = [(cc, name, source, items) for name, (source, items, _) in contracts.items()]
                for job, result in zip(jobs, pool.map(check, jobs)):
                    name, said = job[1], result.stderr.split('\n')[0]
                    message = contracts[name][2].format(file=work / f'{name}-{cc}.c')
                    assert result.returncode and 'ownership' in said and message in said, (cc, name, said)

            def misbehave(item):
                name, (source, _, _, text, _) = item
                path = work / f'{name}-run.c'
                path.write_text(DRIVER + driver(name, source, text) + f'#define f f_{name}\n' + source +
                                f'\nint main(void) {{ if (!run_{name}()) return 3; return live ? 4 : 0; }}\n')
                built = run(['gcc', *flags, '-w', *sanitize, '-I', work, path, work / 'obj.c', '-o', path.with_suffix('')])
                assert built.returncode == 0, (name, built.stderr[-2000:])
                return run([path.with_suffix('')], env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=0'})   # the count tells
            wrong = {n: c for n, c in refused.items() if c[4]}
            for (name, case), result in zip(wrong.items(), pool.map(misbehave, wrong.items())):
                stopped = 'Sanitizer' in result.stderr or 'runtime error' in result.stderr or result.returncode < 0
                outcome = {3: WRONG, 4: LEAK}.get(result.returncode, STOP if stopped else str(result.returncode))
                assert outcome == case[4], (name, outcome, result.stderr[-1500:])
        def peak(name, source):
            path = unit(name, source, '')
            check = subprocess.Popen([str(cesta), 'cc', '--cc', 'gcc', '-std=c11', '-w', '-I', str(work), '-fsyntax-only', str(path)])
            _, status, usage = os.wait4(check.pid, 0)
            check.returncode = os.waitstatus_to_exitcode(status)
            assert check.returncode == 0, name
            return usage.ru_maxrss
        for name, (program, size) in (GROWTH if args.case is None else {}).items():
            once, twice = (peak(name.replace(' ', '_') + str(n), program(n)) for n in (size, 2*size))
            assert twice < 4*once, (name, once, twice)
        plans = {}
        for name, (source, items, _) in chosen(ACCEPTED).items():
            path = work / f'{name}.cesta'
            path.write_text('(cesta native-c/1 compact-c/2 (unit (ownership (check-all) ' + items + ') (native ' +
                            json.dumps('#include "obj.h"\n' + source) + ')))\n')
            plans[name] = path.with_suffix('.plan')
            result = run([cesta, 'export-c', path, '--std=c11', '-o', work / f'{name}-out.c', '--plan', plans[name], '--', '-I', work])
            assert result.returncode == 0, (name, result.stderr[-2000:])
        judged = admit(plans, work, args.lean_root.resolve()) if args.admit else 0
        print(f'counted objects: {len(accepted)} programs accepted and run without a leak, {len(refused)} refused at their line '
              f'({len(wrong)} go wrong when run), {len(contracts)} contracts refused; gcc and clang; {len(plans)} plans'
              + (f', {judged} functions admitted by the Lean model' if args.admit else ''))
    finally:
        shutil.rmtree(work)


def admit(plans, work, lean_root):
    """One file for all plans: the kernel evaluates the model's judgment of every function,
    and of the same function with one hand-over of a share left out."""
    import ownership_admission as model
    lines = ['import Mettapedia.Ownership.Admission', 'open Mettapedia.Ownership',
             'set_option maxRecDepth 200000', 'set_option maxHeartbeats 0']
    meaning, judged = {}, 0

    def decide(what, statement, value):
        lines.append(f'example : {statement} = {value} := by decide +kernel')
        meaning[len(lines)] = f'{what} is not {"admitted" if value == "true" else "refused"}'
    for name, plan in plans.items():
        record, = model.parse(plan.read_bytes())
        foreign, functions = model.module_parts(record)
        signatures = [(n, s) for n, s, _ in foreign] + [(str(f[1]), model.signature(f[2])) for f in functions]
        lines += [f'namespace {name}', 'def callables : List Callable := [' +
                  ', '.join(f'⟨{json.dumps(n)}, {s}⟩' for n, s in signatures) + ']']
        decide(name, 'callables.all (fun c => signatureValid c.signature)', 'true')
        for f in functions:
            decide(f'{name}: {f[1]}', f'admitFunction callables ({model.function(f)})', 'true')
            judged += 1
            changed = without_hand_over(f)
            if changed:
                decide(f'{name}: {f[1]} without a hand-over', f'admitFunction callables ({model.function(changed)})', 'false')
        lines.append(f'end {name}')
    source = work / 'Counted.lean'
    source.write_text('\n'.join(lines) + '\n')
    result = subprocess.run(['lake', 'env', 'lean', '-M', '8192', str(source)], cwd=lean_root, capture_output=True, text=True)
    output = result.stdout + result.stderr
    errors = [int(line) for line in re.findall(r'Counted\.lean:(\d+):\d+: error', output)]
    assert not errors, [meaning.get(line, output[:2000]) for line in errors]
    assert result.returncode == 0, output[-4000:]
    return judged


def without_hand_over(function):
    """The function whose first hand-over of a share is gone, or nothing if it has none."""
    import copy
    import ownership_admission as model
    changed = copy.deepcopy(function)
    pending = [changed[6]]
    while pending:
        node = pending.pop(0)
        for i, part in enumerate(node):
            if isinstance(part, list):
                if part and str(part[0]) in ('handoff', 'give', 'release'):
                    del node[i]
                    return changed
                pending.append(part)
    return None


if __name__ == '__main__':
    main()
