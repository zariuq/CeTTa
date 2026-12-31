"""Generators and per-source options share the build/export dependency graph."""
from pathlib import Path
import hashlib
import os
import subprocess
import tempfile
import shutil
import time

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / 'build/cesta'
WORK = Path(tempfile.mkdtemp(prefix='generators-', dir=ROOT / 'build'))


def run(args, cwd=WORK, success=True, env=None):
    result = subprocess.run(list(map(str, args)), cwd=cwd, capture_output=True, text=True, env=env)
    assert (result.returncode == 0) == success, (args, result.returncode, result.stdout, result.stderr)
    return result


def build(success=True):
    return run([BINARY, 'build', '-j', '2', 'app'], success=success)


def main():
    (WORK / 'value.txt').write_text('7\n')
    (WORK / 'extra.txt').write_text('first\n')
    original_makefile = 'SENTINEL=the source Makefile is input data\nall:\n\t@false\n'
    (WORK / 'Makefile').write_text(original_makefile)
    script = '''from pathlib import Path
import sys
count=Path('runs'); count.write_text(str(int(count.read_text())+1) if count.exists() else '1')
value=int(Path('value.txt').read_text())
Path('gen/value.h').write_text('#define VALUE '+str(value)+'\\n')
if '--fail' in sys.argv: raise SystemExit(1)
Path('gen/value.c').write_text('#include "value.h"\\n#ifndef SPECIAL\\n#error source flags missing\\n#endif\\nint value(void){return VALUE+SPECIAL;}\\n')
'''
    (WORK / 'generate.py').write_text(script)
    (WORK / 'main.c').write_text('#include <stdio.h>\n#ifdef SPECIAL\n#error source flags leaked\n#endif\nint value(void); int main(void){printf("%d\\n",value());}\n')
    project = '''(cesta project/1 (compiler gcc) (out "out")
 (target data (kind generator) (inputs "generate.py" "value.txt" "Makefile")
   (outputs "gen/value.h" "gen/value.c") (command "python3" "generate.py"))
 (target app (flags "-std=c11" "-O2" "-Wall" "-Werror") (depends data)
   (compile-inputs "extra.txt")
   (sources "main.c") (source "gen/value.c" (define "SPECIAL=3") (include "gen")))
 (target unselected (kind generator) (outputs "unused") (command "false")))
'''
    (WORK / 'cesta.project').write_text(project)
    build()
    assert run([WORK / 'out/app/app']).stdout == '10\n'
    assert (WORK / 'runs').read_text() == '1'
    (WORK / 'extra.txt').write_text('second\n')
    assert 'app: 2 compiled' in build().stderr
    assert (WORK / 'runs').read_text() == '1'
    build()
    assert (WORK / 'runs').read_text() == '1'
    (WORK / 'value.txt').write_text('9\n')
    build()
    assert (WORK / 'runs').read_text() == '2'
    assert run([WORK / 'out/app/app']).stdout == '12\n'
    (WORK / 'gen/value.c').unlink()
    build()
    assert (WORK / 'runs').read_text() == '3'
    failed = project.replace('"generate.py"))', '"generate.py" "--fail"))')
    (WORK / 'cesta.project').write_text(failed)
    build(False); build(False)
    assert (WORK / 'runs').read_text() == '5', 'partial outputs must not become current'
    (WORK / 'cesta.project').write_text(project)
    build()
    reference = (WORK / 'out/app/app').read_bytes()
    run([BINARY, 'build', '--export-c', 'export', 'app'])
    assert (WORK / 'export/Makefile').read_text() == original_makefile
    assert (WORK / 'export/GNUmakefile').read_text().startswith('# Readable C exported by cesta build')
    run(['make', '-j2'], cwd=WORK / 'export')
    assert (WORK / 'export/out/app/app').read_bytes() == reference
    (WORK / 'export/value.txt').write_text('11\n')
    run(['make', '-j2'], cwd=WORK / 'export')
    assert run([WORK / 'export/out/app/app']).stdout == '14\n'
    (WORK / 'export/generate.py').write_text(script + '\nraise SystemExit(1)\n')
    run(['make', '-j2'], cwd=WORK / 'export', success=False)
    attempts = int((WORK / 'export/runs').read_text())
    run(['make', '-j2'], cwd=WORK / 'export', success=False)
    assert int((WORK / 'export/runs').read_text()) == attempts + 1
    for bad in (
        project.replace('(depends data)', '(depends data app)'),
        project.replace('(compile-inputs "extra.txt")', '(compile-inputs "missing.txt")'),
        project.replace('(outputs "unused")', '(outputs "gen/value.c")'),
        project.replace('(outputs "gen/value.h" "gen/value.c")', '(outputs "gen/value.h" "gen/missing.c")'),
        project.replace('(source "gen/value.c"', '(source "gen/value.c" (flags)) (source "gen/value.c"'),
    ):
        (WORK / 'cesta.project').write_text(bad)
        build(False)
    (WORK / 'GNUmakefile').write_text('reserved source input\n')
    (WORK / 'cesta.project').write_text(project.replace('"extra.txt"', '"GNUmakefile"'))
    refused = run([BINARY, 'build', '--export-c', 'collision', 'app'], success=False)
    assert 'export reserves GNUmakefile' in refused.stderr
    cache = WORK / 'cache'
    cache.mkdir()
    (cache / 'plain.c').write_text('int main(void){return 0;}\n')
    (cache / 'authored.cesta').write_text('(unit (fn int main (void) (return 0)))\n')
    (cache / 'cesta.project').write_text('''(cesta project/1 (compiler gcc) (out "out")
      (target plain (sources "plain.c")) (target authored (sources "authored.cesta")))''')
    for name in ('first-cesta', 'second-cesta'):
        shutil.copy2(BINARY, cache / name)
    run([cache / 'first-cesta', 'build'], cwd=cache)
    changed_tool = run([cache / 'second-cesta', 'build'], cwd=cache)
    assert 'plain: 0 compiled, 1 up to date' in changed_tool.stderr
    assert 'authored: 1 compiled, 0 up to date' in changed_tool.stderr
    census = run([cache / 'second-cesta', 'build', '--read-warnings', 'plain'], cwd=cache)
    assert 'plain: 1 compiled' in census.stderr and 'syntax and types admitted' in census.stderr

    # Content-addressed generator artifact cache across worktrees, tamper recovery,
    # hermetic input snapshot isolation, executable edits, concurrent locking,
    # CLI/env overrides, and negative refusals.
    ac_root = WORK / 'artifact-cache-suite'
    ac_root.mkdir()
    shared_cache = ac_root / 'shared-cache'
    ac_script = '''from pathlib import Path
import os
import sys
counter = os.environ.get('CESTA_TEST_COUNTER')
if counter:
    c = Path(counter)
    c.write_text(str(int(c.read_text()) + 1) if c.exists() else '1')
value = int(Path('value.txt').read_text())
Path('gen/value.h').write_text('#define VALUE ' + str(value) + '\\n')
if '--fail' in sys.argv:
    raise SystemExit(1)
Path('gen/value.c').write_text('#include "value.h"\\nint value(void){return VALUE+3;}\\n')
'''
    ac_main = '#include <stdio.h>\nint value(void);\nint main(void){printf("%d\\n", value());}\n'
    ac_project_cached = '''(cesta project/1 (compiler gcc) (out "out") (artifact-cache "../shared-cache")
 (target data (kind generator) (inputs "generate.py" "value.txt")
   (outputs "gen/value.h" "gen/value.c") (command "python3" "generate.py"))
 (target app (flags "-std=c11" "-O2" "-Wall" "-Werror") (depends data)
   (sources "main.c") (source "gen/value.c" (include "gen"))))
'''
    ac_project_plain = ac_project_cached.replace(' (artifact-cache "../shared-cache")', '')

    def seed_worktree(name, proj_text, val='7\n'):
        wt = ac_root / name
        wt.mkdir()
        (wt / 'generate.py').write_text(ac_script)
        (wt / 'value.txt').write_text(val)
        (wt / 'main.c').write_text(ac_main)
        (wt / 'cesta.project').write_text(proj_text)
        return wt

    def counter_env(path, extra=None):
        env = dict(os.environ)
        env['CESTA_TEST_COUNTER'] = str(path)
        if extra:
            env.update(extra)
        return env

    wt1 = seed_worktree('wt1', ac_project_cached)
    wt2 = seed_worktree('wt2', ac_project_cached)
    wt1_runs = ac_root / 'wt1-runs'
    wt2_runs = ac_root / 'wt2-runs'
    r1 = run([BINARY, 'build', 'app'], cwd=wt1, env=counter_env(wt1_runs))
    assert 'generated 2 outputs (cached ' in r1.stderr, r1.stderr
    assert wt1_runs.read_text() == '1'
    assert run([wt1 / 'out/app/app'], cwd=wt1).stdout == '10\n'

    # Worktree 2 hits the shared artifact cache without ever running generate.py.
    r2 = run([BINARY, 'build', 'app'], cwd=wt2, env=counter_env(wt2_runs))
    assert 'restored 2 outputs from artifact cache (' in r2.stderr, r2.stderr
    assert not wt2_runs.exists(), 'cache hit must not execute generator'
    assert run([wt2 / 'out/app/app'], cwd=wt2).stdout == '10\n'
    r2_again = run([BINARY, 'build', 'app'], cwd=wt2, env=counter_env(wt2_runs))
    assert 'data: generator up to date' in r2_again.stderr, r2_again.stderr
    assert not wt2_runs.exists()

    # Local output modification is detected by the content-keyed local stamp and restored.
    (wt2 / 'gen/value.h').write_text('#define VALUE 999\n')
    r2_fix_local = run([BINARY, 'build', 'app'], cwd=wt2, env=counter_env(wt2_runs))
    assert 'restored 2 outputs from artifact cache (' in r2_fix_local.stderr, r2_fix_local.stderr
    assert not wt2_runs.exists()
    assert run([wt2 / 'out/app/app'], cwd=wt2).stdout == '10\n'

    # Mutating an input misses without clobbering the first entry; switching back hits.
    (wt2 / 'value.txt').write_text('9\n')
    r2_mut = run([BINARY, 'build', 'app'], cwd=wt2, env=counter_env(wt2_runs))
    assert 'generated 2 outputs (cached ' in r2_mut.stderr, r2_mut.stderr
    assert wt2_runs.read_text() == '1'
    assert run([wt2 / 'out/app/app'], cwd=wt2).stdout == '12\n'
    identities = sorted(shared_cache.glob('*.identity'))
    assert len(identities) == 2, identities
    (wt2 / 'value.txt').write_text('7\n')
    r2_back = run([BINARY, 'build', 'app'], cwd=wt2, env=counter_env(wt2_runs))
    assert 'restored 2 outputs from artifact cache (' in r2_back.stderr, r2_back.stderr
    assert wt2_runs.read_text() == '1', 'reverting input must hit original cache entry'
    assert run([wt2 / 'out/app/app'], cwd=wt2).stdout == '10\n'

    # 1-byte tamper of a cached output is detected, refused, and repaired on rebuild.
    key1 = None
    for ident in identities:
        lines = ident.read_text().splitlines()
        cached_h = shared_cache / lines[0] / 'files/gen/value.h'
        if cached_h.read_text() == '#define VALUE 7\n':
            key1 = lines[0]
            break
    assert key1 is not None
    tampered = shared_cache / key1 / 'files/gen/value.h'
    tampered.write_text('#define VALUE 8\n')
    (wt1 / 'gen/value.h').unlink()
    r1_repair = run([BINARY, 'build', 'app'], cwd=wt1, env=counter_env(wt1_runs))
    assert 'generated 2 outputs (cached ' in r1_repair.stderr, r1_repair.stderr
    assert wt1_runs.read_text() == '2'
    assert run([wt1 / 'out/app/app'], cwd=wt1).stdout == '10\n'
    assert tampered.read_text() == '#define VALUE 7\n'

    # Symlink planted in cache is refused and repaired.
    decoy = ac_root / 'decoy.h'
    decoy.write_text('#define VALUE 99\n')
    tampered.unlink()
    tampered.symlink_to(decoy)
    (wt1 / 'gen/value.h').unlink()
    r1_sym = run([BINARY, 'build', 'app'], cwd=wt1, env=counter_env(wt1_runs))
    assert 'generated 2 outputs (cached ' in r1_sym.stderr, r1_sym.stderr
    assert wt1_runs.read_text() == '3'
    assert not tampered.is_symlink() and tampered.read_text() == '#define VALUE 7\n'
    (wt2 / 'gen/value.h').unlink()
    r2_repaired = run([BINARY, 'build', 'app'], cwd=wt2, env=counter_env(wt2_runs))
    assert 'restored 2 outputs from artifact cache (' in r2_repaired.stderr, r2_repaired.stderr
    assert wt2_runs.read_text() == '1'

    # Failing generator never pollutes the cache.
    wt_fail = seed_worktree('wt_fail', ac_project_cached.replace('"generate.py")', '"generate.py" "--fail")'), val='42\n')
    run([BINARY, 'build', 'app'], cwd=wt_fail, success=False)
    assert len(list(shared_cache.glob('*.identity'))) == 2

    # CLI --artifact-cache (relative with -C) and CESTA_ARTIFACT_CACHE env fallback both hit.
    wt3 = seed_worktree('wt3', ac_project_plain)
    wt3_runs = ac_root / 'wt3-runs'
    r3 = run([BINARY, 'build', '-C', 'wt3', '--artifact-cache', 'shared-cache', 'app'],
             cwd=ac_root, env=counter_env(wt3_runs))
    assert 'restored 2 outputs from artifact cache (' in r3.stderr, r3.stderr
    assert not wt3_runs.exists()
    wt4 = seed_worktree('wt4', ac_project_plain)
    wt4_runs = ac_root / 'wt4-runs'
    r4 = run([BINARY, 'build', '-C', 'wt4', 'app'],
             cwd=ac_root, env=counter_env(wt4_runs, {'CESTA_ARTIFACT_CACHE': 'shared-cache'}))
    assert 'restored 2 outputs from artifact cache (' in r4.stderr, r4.stderr
    assert not wt4_runs.exists()

    # Exported C project does not leak local artifact-cache configuration.
    run([BINARY, 'build', '--export-c', 'exported', 'app'], cwd=wt1, env=counter_env(wt1_runs))
    assert 'artifact-cache' not in (wt1 / 'exported/GNUmakefile').read_text()

    # Same-checkout executable edit (./emit.sh) invalidates warm local stamp even when inputs stay fixed.
    exe_root = ac_root / 'exe-change'
    exe_root.mkdir()
    exe_proj = '''(cesta project/1 (compiler gcc) (out "out") (artifact-cache "../exe-cache")
 (target data (kind generator) (inputs "value.txt")
   (outputs "gen/value.txt") (command "./emit.sh")))
'''
    ex1 = exe_root / 'existing'
    ex2 = exe_root / 'fresh'
    for d, body in ((ex1, 'printf "old\\n" > gen/value.txt'), (ex2, 'printf "new\\n" > gen/value.txt')):
        d.mkdir()
        (d / 'cesta.project').write_text(exe_proj)
        (d / 'value.txt').write_text('fixed\n')
        exe = d / 'emit.sh'
        exe.write_text('#!/bin/sh\nset -eu\n' + body + '\n')
        exe.chmod(0o755)
    assert 'generated 1 outputs (cached ' in run([BINARY, 'build', 'data'], cwd=ex1).stderr
    assert (ex1 / 'gen/value.txt').read_text().strip() == 'old'
    assert 'generator up to date' in run([BINARY, 'build', 'data'], cwd=ex1).stderr
    (ex1 / 'emit.sh').write_text('#!/bin/sh\nset -eu\nprintf "new\\n" > gen/value.txt\n')
    (ex1 / 'emit.sh').chmod(0o755)
    r_ex1_new = run([BINARY, 'build', 'data'], cwd=ex1)
    assert 'generated 1 outputs (cached ' in r_ex1_new.stderr, r_ex1_new.stderr
    assert (ex1 / 'gen/value.txt').read_text().strip() == 'new'
    r_ex2 = run([BINARY, 'build', 'data'], cwd=ex2)
    assert 'restored 1 outputs from artifact cache (' in r_ex2.stderr, r_ex2.stderr
    assert (ex2 / 'gen/value.txt').read_text().strip() == 'new'

    # Hermetic snapshot observation law: mid-run A->B AND A->B->A mutations cannot poison cache!
    snap_root = ac_root / 'snapshot-law'
    snap_root.mkdir()
    snap_proj = '''(cesta project/1 (compiler gcc) (out "out") (artifact-cache "../snap-cache")
 (target data (kind generator) (inputs "value.txt")
   (outputs "gen/value.txt") (command "./emit.sh")))
'''
    for case, revert_to_a in (('ab', False), ('aba', True)):
        cdir = snap_root / case
        cdir.mkdir()
        hold = cdir / 'hold'
        ready = cdir / 'ready'
        barrier_script = (
            '#!/bin/sh\nset -eu\n'
            f'if test -f "{hold}"; then\n'
            f'  touch "{ready}"\n'
            f'  while test -f "{hold}"; do sleep 0.02; done\n'
            'fi\n'
            'cat value.txt > gen/value.txt\n'
        )
        prod = cdir / 'producer'
        read = cdir / 'reader'
        for d in (prod, read):
            d.mkdir()
            (d / 'cesta.project').write_text(snap_proj)
            (d / 'value.txt').write_text('A\n')
            sh = d / 'emit.sh'
            sh.write_text(barrier_script)
            sh.chmod(0o755)
        hold.touch()
        proc = subprocess.Popen([str(BINARY), 'build', 'data'], cwd=prod,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        try:
            deadline = time.monotonic() + 6.0
            while not ready.exists():
                assert proc.poll() is None and time.monotonic() < deadline, 'barrier not reached'
                time.sleep(0.02)
            (prod / 'value.txt').write_text('B\n')
            if revert_to_a:
                time.sleep(0.03)
                (prod / 'value.txt').write_text('A\n')
        finally:
            hold.unlink()
        _, perr = proc.communicate(timeout=8)
        assert proc.returncode == 0, perr
        expected_prod = 'A' if revert_to_a else 'B'
        assert (prod / 'gen/value.txt').read_text().strip() == expected_prod, (case, expected_prod, perr)
        r_read = run([BINARY, 'build', 'data'], cwd=read)
        assert 'restored 1 outputs from artifact cache (' in r_read.stderr, (case, r_read.stderr)
        assert (read / 'gen/value.txt').read_text().strip() == 'A', (case, 'stale cache poisoned reader!')

    # Hermetic isolation: undeclared workspace files are invisible inside the cached snapshot sandbox.
    iso = ac_root / 'undeclared-isolation'
    iso.mkdir()
    (iso / 'secret.txt').write_text('ambient-secret\n')
    (iso / 'value.txt').write_text('A\n')
    iso_sh = iso / 'emit.sh'
    iso_sh.write_text('#!/bin/sh\nset -eu\ncat secret.txt > gen/value.txt\n')
    iso_sh.chmod(0o755)
    (iso / 'cesta.project').write_text('''(cesta project/1 (compiler gcc) (out "out") (artifact-cache "../iso-cache")
 (target data (kind generator) (inputs "value.txt")
   (outputs "gen/value.txt") (command "./emit.sh")))
''')
    run([BINARY, 'build', 'data'], cwd=iso, success=False)

    # Concurrent cold builds on the same key serialize under fcntl lock and execute once.
    race_cache = ac_root / 'race-cache'
    race_runs = ac_root / 'race-runs'
    race_script = '''from pathlib import Path
import os
import time
time.sleep(0.15)
count = Path(os.environ['CESTA_TEST_COUNTER'])
count.write_text(str(int(count.read_text()) + 1) if count.exists() else '1')
Path('gen/value.h').write_text('#define VALUE 7\\n')
Path('gen/value.c').write_text('#include "value.h"\\nint value(void){return VALUE+3;}\\n')
'''
    race_proj = ac_project_cached.replace('../shared-cache', '../race-cache')
    rw1 = seed_worktree('race1', race_proj)
    rw2 = seed_worktree('race2', race_proj)
    (rw1 / 'generate.py').write_text(race_script)
    (rw2 / 'generate.py').write_text(race_script)
    race_env = counter_env(race_runs)
    p1 = subprocess.Popen([str(BINARY), 'build', 'app'], cwd=rw1, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=race_env)
    p2 = subprocess.Popen([str(BINARY), 'build', 'app'], cwd=rw2, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=race_env)
    _, err1 = p1.communicate()
    _, err2 = p2.communicate()
    assert p1.returncode == 0 and p2.returncode == 0, (p1.returncode, err1, p2.returncode, err2)
    assert race_runs.read_text() == '1', (race_runs.read_text(), err1, err2)
    combined = [err1, err2]
    assert sum('generated 2 outputs (cached ' in e for e in combined) == 1, combined
    assert sum('restored 2 outputs from artifact cache (' in e for e in combined) == 1, combined
    assert run([rw1 / 'out/app/app'], cwd=rw1).stdout == '10\n'
    assert run([rw2 / 'out/app/app'], cwd=rw2).stdout == '10\n'

    # Negative refusals: empty cache path, artifact-cache on non-generator, escaping output/input/executable,
    # absolute declared input, relative PATH executable resolution, and output overwriting a declared input.
    bad_wt = seed_worktree('bad_wt', ac_project_plain)
    outside_abs = (ac_root / 'outside.txt').resolve()
    outside_abs.write_text('outside\n')
    run([BINARY, 'build', '--artifact-cache', '', 'app'], cwd=bad_wt, success=False)
    for bad_proj in (
        ac_project_cached.replace('../shared-cache', ''),
        ac_project_plain.replace('(sources "main.c")', '(artifact-cache "../shared-cache") (sources "main.c")'),
        ac_project_cached.replace('"gen/value.h"', '"../escape.h"'),
        ac_project_cached.replace('"value.txt"', '"../outside.txt"'),
        ac_project_cached.replace('"value.txt"', f'"{outside_abs}"'),
        ac_project_cached.replace('"gen/value.h"', '"value.txt"'),
    ):
        (bad_wt / 'cesta.project').write_text(bad_proj)
        run([BINARY, 'build', 'app'], cwd=bad_wt, success=False)

    # Relative PATH entries (named dir or empty leading/embedded ':') are refused fail-closed for cached generators;
    # absolute PATH entries execute the exact resolved binary via execv without re-searching PATH.
    path_root = ac_root / 'path-lookup'
    path_root.mkdir()
    fallback_dir = (path_root / 'fallback').resolve()
    fallback_dir.mkdir()
    tool_name = 'cesta_test_path_gen'
    (fallback_dir / tool_name).write_text('#!/bin/sh\nset -eu\nprintf "fallback\\n" > gen/value.txt\n')
    (fallback_dir / tool_name).chmod(0o755)
    path_proj_cached = f'''(cesta project/1 (compiler gcc) (out "out") (artifact-cache "../path-cache")
 (target data (kind generator) (inputs "value.txt")
   (outputs "gen/value.txt") (command "{tool_name}")))
'''
    path_proj_uncached = path_proj_cached.replace(' (artifact-cache "../path-cache")', '')
    pw_rel = path_root / 'rel'
    pw_rel.mkdir()
    (pw_rel / 'tools').mkdir()
    (pw_rel / 'tools' / tool_name).write_text('#!/bin/sh\nset -eu\nprintf "from-project\\n" > gen/value.txt\n')
    (pw_rel / 'tools' / tool_name).chmod(0o755)
    (pw_rel / tool_name).write_text('#!/bin/sh\nset -eu\nprintf "from-dot\\n" > gen/value.txt\n')
    (pw_rel / tool_name).chmod(0o755)
    (pw_rel / 'value.txt').write_text('A\n')
    (pw_rel / 'cesta.project').write_text(path_proj_uncached)
    rel_env = dict(os.environ, PATH=f'tools:{fallback_dir}:/usr/bin:/bin')
    run([BINARY, 'build', 'data'], cwd=pw_rel, env=rel_env)
    assert (pw_rel / 'gen/value.txt').read_text().strip() == 'from-project'
    (pw_rel / 'cesta.project').write_text(path_proj_cached)
    r_rel_bad = run([BINARY, 'build', 'data'], cwd=pw_rel, env=rel_env, success=False)
    assert 'relative PATH entry' in r_rel_bad.stderr, r_rel_bad.stderr
    empty_path_env = dict(os.environ, PATH=f':{fallback_dir}:/usr/bin:/bin')
    r_empty_bad = run([BINARY, 'build', 'data'], cwd=pw_rel, env=empty_path_env, success=False)
    assert 'relative PATH entry' in r_empty_bad.stderr, r_empty_bad.stderr
    abs_env = dict(os.environ, PATH=f'{fallback_dir}:/usr/bin:/bin')
    run([BINARY, 'build', 'data'], cwd=pw_rel, env=abs_env)
    assert (pw_rel / 'gen/value.txt').read_text().strip() == 'fallback'

    # Domain version isolation (cesta-artifact/2): pre-snapshot cesta-artifact/1 entries never match.
    mig_root = ac_root / 'v2-migration'
    mig_root.mkdir()
    mig_cache = mig_root / 'cache'
    mig_wt = mig_root / 'wt'
    mig_wt.mkdir()
    mig_exe = mig_wt / 'emit.sh'
    mig_exe_bytes = b'#!/bin/sh\nset -eu\ncat value.txt > gen/value.txt\n'
    mig_exe.write_bytes(mig_exe_bytes)
    mig_exe.chmod(0o755)
    (mig_wt / 'value.txt').write_bytes(b'A\n')
    (mig_wt / 'cesta.project').write_text('''(cesta project/1 (compiler gcc) (out "out") (artifact-cache "../cache")
 (target data (kind generator) (inputs "value.txt")
   (outputs "gen/value.txt") (command "./emit.sh")))
''')
    def field(tag, s):
        b = s.encode()
        return f'{tag}:{len(b)}:'.encode() + b + b'\n'
    exe_sha = hashlib.sha256(mig_exe_bytes).hexdigest()
    in_sha = hashlib.sha256(b'A\n').hexdigest()
    v1_key = hashlib.sha256(
        b'cesta-artifact/1\n' + field('exe-sha256', exe_sha) + field('arg', './emit.sh') +
        field('input-path', 'value.txt') + field('input-sha256', in_sha) +
        field('output-path', 'gen/value.txt')
    ).hexdigest()
    (mig_cache / v1_key / 'files/gen').mkdir(parents=True)
    poison = b'POISONED_V1\n'
    (mig_cache / v1_key / 'files/gen/value.txt').write_bytes(poison)
    (mig_cache / f'{v1_key}.identity').write_text(f'{v1_key}\n{hashlib.sha256(poison).hexdigest()} gen/value.txt\n')
    r_mig = run([BINARY, 'build', 'data'], cwd=mig_wt)
    assert 'generated 1 outputs (cached ' in r_mig.stderr, r_mig.stderr
    assert (mig_wt / 'gen/value.txt').read_text().strip() == 'A'

    print('project generators: ordering, selection, freshness, partial failures, source flags, workspace-snapshot artifact cache and regenerating C export passed')


if __name__ == '__main__':
    main()
