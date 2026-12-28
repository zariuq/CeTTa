"""Bounded closure against a finite-set oracle, through the public operation."""
import argparse
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile


RULES = '''((direct (read (edge $x $y)) (make (path $x $y)))
            (extend (read (path $x $y) (edge $y $z)) (make (path $x $z))))'''


def graph_case(edges, budgets):
    data = [f'(edge {a} {b})' for a, b in edges]
    steps = [f'($_ (add-atom $s {value}))' for value in data]
    answers, paths = [], set()
    for i, budget in enumerate(budgets):
        complete = False
        for _ in range(budget):
            more = set(edges) | {(x, z) for x, y in paths for v, z in edges if y == v}
            if more <= paths:
                complete = True
                break
            paths.update(more)
        steps.append(f'($r{i} (saturate $s {RULES} {budget}))')
        answers.append('complete' if complete else 'fuel-exhausted')
    actual = ' '.join(f'$r{i}' for i in range(len(budgets)))
    return (f'!(let* (($s (new-space)) {" ".join(steps)} ($atoms (collapse (get-atoms $s)))) '
            f'(result ({actual}) (collapse (match $s (path $a $b) (path $a $b))) (size-atom $atoms)))',
            (answers, sorted(paths), len(paths)+len(data)))


def presentation_reads(binary):
    """A hit is observable as the absence of another exact presentation scan."""
    for kind in ('closure','view'):
        for edit,expected in [('()', ['admitted']),
                ('(add-atom &self (= (other-library-head) ok))',['admitted']),
                ('(add-atom &self (=e a b))',['admitted','admitted']),
                ('directional',['admitted','refused']),
                ('head-alias',['admitted','refused']),
                ('redefine',['admitted','refused'])]:
            if kind == 'view':
                flag,marker = 'CETTA_SUPPORT_TRACE','[support] presentation'
                if edit=='redefine': edit='(add-atom &self (= (support:why $v $a) alternate))'
                if edit=='directional': edit='(add-atom &self (=% (view:why $v $a) alternate))'
                if edit=='head-alias': edit='(add-atom &self (=e support:why other-why))'
                src=f'''!(import! &self (library lib_transform))
!(let* (($s (new-space)) ($_ (add-atom $s (ground 1))) ($v (view:open $s ()))
        ($a (view:why $v (ground 1))) ($_ {edit}) ($b (view:why $v (ground 1))))
     (result $a $b))'''
            else:
                flag,marker = 'CETTA_TRANSFORM_TRACE','[transform] checked saturation presentation:'
                if edit=='redefine': edit='(add-atom &self (= (exec:emit $a $b) alternate))'
                if edit=='directional': edit='(add-atom &self (=% (exec:emit $a $b) alternate))'
                if edit=='head-alias': edit='(add-atom &self (=e exec:emit other-emit))'
                src=f'''!(import! &self (library lib_exec))
!(bind! &s (new-space))
!(exec:saturate &s ())
!{edit}
!(exec:saturate &s ())'''
            run=subprocess.run([binary,'--lang','petta','--profile','extended','-e',src],
                capture_output=True,text=True,timeout=30,env=dict(os.environ,**{flag:'1'}))
            seen=re.findall(re.escape(marker)+r' (admitted|refused)',run.stderr)
            if run.returncode or seen!=expected: raise AssertionError((kind,edit,seen,expected,run.stderr[-400:]))
    print('PASS scoped closure and view reads survive unrelated definitions and recheck aliases and overrides')


def linked_reads(binary):
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        (work / 'provider.metta').write_text('(initial fact)\n')
        for kind, dialects in [('closure', ('he', 'petta')), ('view', ('petta',))]:
            if kind == 'closure':
                library, setup = 'lib_exec', '!(bind! &trial (new-space))'
                query, watched = '!(exec:saturate &trial ())', '(exec:emit x y)'
                flag, marker = 'CETTA_TRANSFORM_TRACE', '[transform] checked saturation presentation:'
            else:
                library = 'lib_transform'
                flag, marker = 'CETTA_SUPPORT_TRACE', '[support] presentation'
            source = f'!(import! &self (library {library}))\n!(import! &self provider)\n!(import! &provider provider)\n'
            if kind == 'view':
                source += '''!(let* (($s (new-space)) ($_ (add-atom $s (seed a)))
                               ($v (view:open $s ())) ($before (view:why $v (seed a)))
                               ($_ (add-atom &provider (= (unrelated) new)))
                               ($still (view:why $v (seed a)))
                               ($_ (add-atom &provider (= (support:why $h $q) alternate)))
                               ($after (view:why $v (seed a)))) (result $before $still $after))'''
            else:
                source += (f'{setup}\n{query}\n!(add-atom &provider (= (unrelated) new))\n{query}\n'
                           f'!(add-atom &provider (= {watched} alternate))\n{query}\n')
            path = work / 'client.metta'
            path.write_text(source)
            for dialect in dialects:
                flags = ['--petta-linked-import'] if dialect == 'petta' else []
                run = subprocess.run([binary, '--lang', dialect, '--profile','extended', *flags, path],
                    cwd=work, text=True, capture_output=True, timeout=30, check=True,
                    env=dict(os.environ, **{flag:'1'}))
                seen = re.findall(re.escape(marker)+r' (admitted|refused)', run.stderr)
                assert seen == ['admitted','refused'], (kind, dialect, seen, run.stdout, run.stderr)
                if kind == 'view':
                    assert '[support] support:open answered' in run.stderr
                    reference = subprocess.run([binary, '--lang', dialect, '--profile','extended', *flags, path],
                        cwd=work, text=True, capture_output=True, timeout=30, check=True,
                        env=dict(os.environ, CETTA_SUPPORT_REFERENCE='1'))
                    assert run.stdout == reference.stdout and '(result (base) (base) ' in run.stdout, (run.stdout, reference.stdout)
    print('PASS linked module edits preserve disjoint preparation and invalidate consulted definitions')


def founded_witness(binary):
    source = '''!(import! &self (library lib_transform))
!(let* (($s (new-space)) ($_ (add-atom $s (seed a)))
        ($h (view:open $s ((circular (read (p $x)) (make (p $x)))
                           (basis (read (seed $x)) (make (p $x))))))
        ($why (view:why $h (p a)))
        ((removed $gone) (view:retract $h (seed a)))
        ($left (collapse (get-atoms $s))))
    (result $why $left))'''
    for mode in ('0','1'):
        p = subprocess.run([binary,'--lang','petta','--profile','extended','-e',source],
            timeout=30,check=True,text=True,capture_output=True,env=dict(os.environ,CETTA_SUPPORT_REFERENCE=mode))
        if p.stdout.splitlines()[-1:] != ['(result (derived basis ((seed a))) ())']:
            raise AssertionError((mode,p.stdout,p.stderr))
    print('PASS a cycle is neither a sufficient explanation nor a surviving source after retraction')


def view_import_identity(binary):
    load = '!(import! &self (library lib_support))'
    opened = '!(let $s (new-space) (let $view (view:open $s ()) opened))'
    visible = '(collapse (match &self (= (view:why $v $f) $body) visible))'
    for flags in ([], ['--petta-linked-import']):
        for installs in ([load, opened], [opened, load], [opened, opened]):
            source = '\n'.join(['!(import! &self (library lib_transform))',
                f'!(before {visible})', *installs,
                f'''!(let* (($s (new-space)) ($_ (add-atom $s (fact a))) ($v (view:open $s ()))
                           ($proofs (collapse (view:why $v (fact a)))))
                      (answer $proofs {visible}))'''])
            p = subprocess.run([binary, '--lang', 'petta', '--profile', 'extended', *flags, '-e', source],
                capture_output=True, text=True, timeout=30, check=True)
            lines = p.stdout.splitlines()
            assert '(before ())' in lines and [line for line in lines if line.startswith('(answer ')] == [
                '(answer ((base)) (visible))'], (flags, installs, lines[:12], p.stderr)
    print('PASS ordinary Transform does not load view equations; mixed imports and repeated opens expose them once')


def tcalc_clause_groups(binary):
    """The same named transforms for the calculus, which writes transform before each, and as data for both dialects."""
    rules = '''(start (make (seed b)) (make (seed a)))
       (join (make (pair $x $y)) (read (seed $x))
                  (make (witness $y)) (read (link $x $y)))
       (passive (read (pair $x $y)))'''
    expected = sorted(['(link a c)', '(seed b)', '(seed a)', '(pair a c)', '(witness c)'])
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / 'positive.tcalc'
        source.write_text('(step every) (space set) (link a c)\n' + re.sub(r'(?m)^( *)\((?=start|join|passive)', r'\1(transform ', rules), encoding='utf-8')
        run = subprocess.run([binary, '--lang', 'tcalc', source], capture_output=True,
                             text=True, timeout=30, check=True)
    outcomes = [line for line in run.stdout.splitlines() if line.startswith('(outcome ')]
    assert len(outcomes) == 1 and '(finished true)' in run.stdout, run.stdout
    assert sorted(re.findall(r'\([^()]+\)', outcomes[0])) == expected, outcomes
    for dialect in ('he', 'petta'):
        for mode in ('0', '1'):
            source = f'''!(import! &self lib_transform)
!(let* (($s (new-space)) ($_ (add-atom $s (link a c)))
        ($result (saturate $s ({rules}) 3)))
   (result $result (collapse (get-atoms $s))))'''
            run = subprocess.run([binary, '--lang', dialect, '--profile', 'extended', '-e', source],
                text=True, capture_output=True, timeout=30, check=True,
                env=dict(os.environ, CETTA_EXEC_SATURATION_REFERENCE=mode))
            line = run.stdout.splitlines()[-1].strip('[]')
            assert line.startswith('(result complete (') and sorted(re.findall(r'\([^()]+\)', line)) == expected, (dialect, line)
    for mode in ('0', '1'):
        source = f'''!(import! &self lib_transform)
!(let* (($s (new-space)) ($_ (add-atom $s (link a c))) ($v (view:open $s ({rules})))
        ($reason (view:why $v (witness c))) ($seed (view:why $v (seed b)))
        ((removed $lost) (view:retract $v (link a c))))
   (result $reason $seed (size-atom $lost) (size-atom (collapse (get-atoms $s)))))'''
        run = subprocess.run([binary, '--lang', 'petta', '--profile', 'extended', '-e', source],
            text=True, capture_output=True, timeout=30, check=True,
            env=dict(os.environ, CETTA_SUPPORT_REFERENCE=mode))
        assert run.stdout.splitlines()[-1] == '(result (derived join ((seed a) (link a c))) (derived start ()) 3 2)', (mode, run.stdout)
    print('PASS tcalc clause grouping, unconditional facts and witnesses through saturation and views')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    binary = parser.parse_args().binary.resolve()
    presentation_reads(binary)
    linked_reads(binary)
    view_import_identity(binary)
    founded_witness(binary)
    tcalc_clause_groups(binary)
    rng = random.Random(37)
    cases = [graph_case([(0,1),(0,1),(0,2),(1,3),(2,3)], budgets)
             for budgets in ([0], [1], [1,1], [2,1], [3])]
    cases += [graph_case([(rng.randrange(5),rng.randrange(5)) for _ in range(8)], [1,2,4])
              for _ in range(8)]
    cases += [
        ('''!(let* (($s (new-space))
          ($_ (add-atom $s (active (chosen (make (got $x)) (read (seed $x))))))
          ($_ (add-atom $s (inactive (other (make (unasked))))))
          ($_ (add-atom $s (seed a)))
          ($before (collapse (match $s (got $x) $x)))
          ($rules (collapse (match $s (active $r) $r)))
          ($done (saturate $s $rules 2)) ($after (collapse (match $s (got $x) $x)))
          ($unasked (collapse (match $s (unasked) found))))
          (if (== ($before $done $after $unasked) (() complete (a) ())) ok wrong))''', 'ok'),
        ('''!(let* (($s (new-space set))
          ($r (saturate $s ((seed (read) (make (n 0)))
                  (grow (read (n $x)) (make (n (next $x))))) 3))
          ($atoms (collapse (get-atoms $s)))
          ($one (collapse (match $s (n (next 0)) present)))
          ($two (collapse (match $s (n (next (next 0))) present)))
          ($three (collapse (match $s (n (next (next (next 0)))) present))))
          (if (== ($r (size-atom $atoms) $one $two $three)
                  (fuel-exhausted 3 (present) (present) ())) ok wrong))''', 'ok'),
    ]
    for dialect in ('he', 'petta'):
        for reference in (False, True):
            text = '!(import! &self lib_transform)\n!(import! &self seal)\n' + '\n'.join(src for src,_ in cases)
            p = subprocess.run([binary, '--lang', dialect, '--profile','extended','-e',text],
                capture_output=True, text=True, timeout=100,
                env=dict(os.environ,CETTA_EXEC_SATURATION_REFERENCE=str(int(reference))))
            got = p.stdout.splitlines()[-len(cases):]
            if p.returncode or len(got) != len(cases):
                raise AssertionError((dialect,reference,p.returncode,got,p.stderr[-500:]))
            for line, (_, expected) in zip(got,cases):
                result = line.removeprefix('[').removesuffix(']') if dialect=='he' else line
                if expected != 'ok':
                    found = re.fullmatch(r'\(result \(([^()]*)\) \(((?:\(path \d+ \d+\) ?)*)\) (\d+)\)',result)
                    if not found: raise AssertionError((dialect,reference,result))
                    result = (found[1].split(),sorted((int(x),int(y)) for x,y in re.findall(r'\(path (\d+) (\d+)\)',found[2])),int(found[3]))
                if result != expected: raise AssertionError((dialect,reference,result,expected))
            print(f'PASS {dialect}: {len(cases)} bounded closure controls, reference={reference}')
            for rule, reason in [('(bad (take (p)) (make (q)))','NotPositiveTransform'),
                                 ('(free (read) (make (unbound $y)))','NotPositiveTransform'),
                                 ('(free (make (unbound $z)) (read (p $x)) (read (q $y)))','NotPositiveTransform'),
                                 ('(absent (make (x)) (absent (missing)))','NotPositiveTransform'),
                                 ('(edits (read) (make (= (f) 0)))','NotPositiveTransform'),
                                 ('(sealed (read) (make (blocked)))','SealFault head-sealed')]:
                script = f'''!(import! &self lib_transform)
!(import! &self seal)
!(bind! &trial (new-space))
!(seal:seal-head &trial blocked owner)
!(collapse (catch (saturate &trial ((good (read) (make (allowed))) {rule}) 1)))
!(collapse (get-atoms &trial))'''
                p = subprocess.run([binary,'--lang',dialect,'--profile','extended','-e',script],
                    capture_output=True,text=True,timeout=30,env=dict(os.environ,CETTA_EXEC_SATURATION_REFERENCE=str(int(reference))))
                lines = p.stdout.splitlines()
                if p.returncode or len(lines)<2 or reason not in lines[-2] or lines[-1] != ('[()]' if dialect=='he' else '()'):
                    raise AssertionError((dialect,reason,p.stdout,p.stderr))
            for kind in ('queue', 'stack'):
                script = f'''!(import! &self lib_transform)
!(bind! &trial (new-space {kind})) !(add-atom &trial (seed a))
!(collapse (catch (saturate &trial ((seed (make (consequence)))) 1)))
!(collapse (get-atoms &trial))'''
                p = subprocess.run([binary, '--lang', dialect, '--profile','extended','-e',script],
                    capture_output=True,text=True,timeout=30,check=True,
                    env=dict(os.environ,CETTA_EXEC_SATURATION_REFERENCE=str(int(reference))))
                lines = p.stdout.splitlines()
                assert 'NotPositiveFactSpace' in lines[-2] and lines[-1].strip('[]') == '((seed a))', (dialect,kind,lines)


if __name__ == '__main__':
    main()
