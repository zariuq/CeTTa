"""Exercise the named proof engines through ordinary retained MeTTa values."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_proof_engines import ENGINES, PAIRS, ROOT


def examples(project):
    source = json.dumps(str(project / 'metta/mm0/lean/arena/013_thmProof.ndjson'))
    yield 'lean', 'declaration', 2, f'''!(import! &self lib_lean)
!(lean:check-file {source} standard)''', [
        '(Checked (Root "thmProof") (Statement "dc5b30155fc53d8c") (Proof "98ca8eff19b7dfd0")',
        '(Declarations 2) (Axioms ())']
    yield 'hol', 'operation', 1, '''!(import! &self holkernel)
!(let $k (hol:kernel) (hol:sequent (hol:refl $k (v "x" (T "bool")))))''', [
        '(thm () (A (A (c "=" (T "fun" (T "bool") (T "fun" (T "bool") (T "bool")))) '
        '(v "x" (T "bool"))) (v "x" (T "bool"))))']
    # A refused load must preserve the destination. A successful load
    # must populate it exactly once.
    yield 'mm0', 'load', 2, '''!(import! &self mm0kernel)
!(let $th (mm0:theory)
   (let $bad (mm0:load-mmb $th "tests/mm0/fixtures/hol.mmb" "tests/mm0/fixtures/peano.mm0")
     (let $ok (mm0:load-mmb $th "tests/mm0/fixtures/hol.mmb" "tests/mm0/fixtures/hol.mm0")
       (Result $bad $ok (mm0:load-mmb $th "tests/mm0/fixtures/hol.mmb" "tests/mm0/fixtures/hol.mm0")))))''', [
        '(Result (mm0:refused "REFUSED"', '(mm0:loaded 3 34 127)',
        '(mm0:refused "REFUSED" "an MMB file loads into an empty theory")']
    # The first session outlives the worker that read its document.
    statement = '(Megalodon.judgment (Megalodon.context 0 (types) (hypotheses)) (Tm.imp (Tm.named "A") (Tm.named "A")))'
    yield 'mg', 'item', 5, '''!(import! &self megalodon)
!(case (mg:check-document () "tests/megalodon/verdict/checked-identity.mg" ())
   (((Megalodon.document $t $a $v $s $e)
     (let $_ (mg:parameter $a "A" (Tp.prop))
       (let $body (Tm.named "A")
         ($v $e (mg:statement (mg:prove $t "id" (Tm.imp $body $body)
                     (Pf.proofLam $body (Pf.hyp 0))))))))))
!(let $th (mg:new-theory custom)
   (let $_ (mg:parameter (mg:authority $th) "A" (Tp.prop))
     (let $body (Tm.named "A")
       (mg:statement (mg:prove (mg:use $th) "id" (Tm.imp $body $body)
                     (Pf.proofLam $body (Pf.hyp 0)))))))''', [
        '(verified (entries (theorem "Identity" 1 verified)) ', statement, statement]


def check_prefix(args, env, prefix, code, message):
    """A decisive error must not wait for closure of the input pipe."""
    with subprocess.Popen([*args, '-'], env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as p:
        try:
            p.stdin.write(prefix)
            p.stdin.flush()
            if p.wait(timeout=15) != code or message not in p.stdout.read() + p.stderr.read():
                raise AssertionError((args, 'prefix', p.returncode))
        finally:
            if p.poll() is None:
                p.kill()
                p.wait()


def check_streams(binary):
    env = dict(os.environ, PATH='')
    env.pop('CETTA_CHECK', None)
    env.pop('CETTA_CHECK_REPORT', None)
    proof = (ROOT / 'tests/hol_light/fixtures/d1-minimal.hrs').read_bytes()
    for engine in ENGINES:
        args = [binary, '--lang', 'hol', '--engine', engine, '--profile', 'open', '--count-only']
        for data, code in ((proof, 0), (proof[:-1], 2), (proof + b'!', 2), (proof + bytes(65536), 2)):
            p = subprocess.run([*args, '-'], env=env, input=data, capture_output=True, timeout=30)
            if p.returncode != code or p.stdout != (b'' if code else b'1\n') or (
                    code and b'MALFORMED' not in p.stderr):
                raise AssertionError((engine, len(data), p.returncode, p.stdout, p.stderr))
        check_prefix(args, env, b'!' + proof[1:48], 2, b'bad magic')
    print('PASS HOL input through EOF and early header failure')
    examples = ROOT / 'tests/megalodon/verdict'
    identity = (examples / 'checked-identity.mg').read_bytes()
    signature = examples / 'verdict_sig.mgs'
    use = examples / 'signature-axiom.mg'
    comment = ('(** ' + 'π😀\n'*3500 + ' *)\n').encode()
    for engine in ENGINES:
        args = [binary, '--lang', 'mg', '--engine', engine]
        for flags, body, code, message in (
                (['-'], comment + identity + comment, 0, b'verdict: verified'),
                (['-I', '-', use], signature.read_bytes(), 0, b'verdict: verified'),
                (['-I', signature, '-'], use.read_bytes(), 0, b'verdict: verified'),
                (['-I', '-', '-'], b'', 64, b'one document or signature'),
                (['-'], identity + b'Axiom incomplete : x', 2, b'Incomplete item'),
                (['-'], identity.split(b'Qed.')[0], 1, b'1 unfinished'),
                ([examples], b'', 3, b'cannot read document')):
            p = subprocess.run([*args, *flags], env=env, input=body, capture_output=True, timeout=30)
            if p.returncode != code or message not in p.stdout + p.stderr:
                raise AssertionError((engine, flags, p.returncode, p.stdout, p.stderr))
        check_prefix(args, env, b'End Unknown.\n\n', 2, b'No Section To End')
    print('PASS Megalodon streams, signature order, incomplete items and early failure')


def check_branches(binary, project, work):
    """Two questions use one prefix, and only an explicit load extends it."""
    data = (project / 'metta/mm0/lean/arena/013_thmProof.ndjson').read_bytes().splitlines(True)
    split = next(i for i, row in enumerate(data) if 'thm' in json.loads(row))
    prefix = work / 'base.ndjson'
    prefix.write_bytes(b''.join(data[:split + 1]))
    branch = work / 'branch.ndjson'
    branch.write_bytes(b''.join(data[:split] + data[split + 1:]))
    truncated = work / 'truncated.ndjson'
    truncated.write_bytes(branch.read_bytes() + b'{"ie":')
    for primary, other in PAIRS:
        policy = f'kernel.lean=checked:{primary}+{other}'
        source = f'''!(import! &self lib_lean)
!(let $parent (lean:environment "{prefix}" {primary}-sealed)
   (let* (($base (lean:theorem $parent "pImpliesP"))
          ($ok (lean:check-file "{branch}" $parent))
          ($interrupted (lean:check-file "{truncated}" $parent))
          ($missing (lean:theorem $parent "thmProof"))
          ($again (lean:check-file "{branch}" $parent))
          ($before (lean:stats $parent))
          ($load (lean:load-file $parent "{branch}")))
     (Branches $ok $interrupted $missing $again $before $load
       (lean:same-declaration $base (lean:theorem $parent "pImpliesP"))
       (lean:name (lean:theorem $parent "thmProof")))))
!(lean:check-file "{branch}" (Theory forged))'''
        for dialect in ('he', 'petta'):
            env = dict(os.environ, PATH='')
            for key in ('CETTA_CHECK', 'CETTA_CHECK_REPORT'):
                env.pop(key, None)
            p = subprocess.run([binary, '--lang', dialect, '--quiet', '--check', policy,
                                '-e', source], cwd=ROOT, env=env, text=True, capture_output=True,
                               timeout=30)
            accepted = ('(Checked (Root "thmProof") (Statement "dc5b30155fc53d8c") '
                        '(Proof "98ca8eff19b7dfd0") (Declarations 1) (Axioms ()) '
                        f'(Backend "{primary}"))')
            same = 'True' if dialect == 'he' else 'true'
            if (p.returncode or p.stderr or p.stdout.count(accepted) != 3 or
                    f'(Branches {accepted} (Refused ' not in p.stdout or
                    '(Refused "thmProof" "declaration not found in theory")' not in p.stdout or
                    '(LeanStats (Declarations 1)' not in p.stdout or
                    f'{accepted} {same} "thmProof")' not in p.stdout or
                    '(Refused "lean:check-file"' not in p.stdout):
                raise AssertionError((policy, dialect, p.returncode, p.stdout, p.stderr))
    print('PASS Lean branch isolation, interrupted extensions and retained declarations')


def check(binary, project, work):
    check_streams(binary)
    check_branches(binary, project, work)
    for kernel, point, count, source, expected in examples(project):
        for dialect in ('he', 'petta', 'relay'):
            grants, text = grant_relay_inputs(source, project) if dialect == 'relay' else ([], source)
            for primary, other in PAIRS:
                report = work / f'{kernel}-{dialect}-{primary}'
                env = dict(os.environ, PATH='', CETTA_CHECK_REPORT=str(report))
                env.pop('CETTA_CHECK', None)
                setting = f'kernel.{kernel}=checked:{primary}+{other}'
                p = subprocess.run([binary, '--lang', dialect, '--quiet', '--check', setting, *grants, '-e', text],
                                   cwd=ROOT, env=env, text=True, capture_output=True, timeout=60)
                if p.returncode or p.stderr:
                    raise AssertionError((setting, dialect, p.returncode, p.stderr))
                tail = p.stdout
                for part in expected:
                    _, found, tail = tail.partition(part)
                    if not found:
                        raise AssertionError((setting, dialect, part, p.stdout))
                if kernel == 'lean' and f'(Backend "{primary}")' not in tail:
                    raise AssertionError((setting, dialect, tail))
                log = report.read_text()
                if (f'(kernel.{kernel} checked:{primary}+{other})' not in log or
                        f'(check kernel.{kernel} {point} agree {count})' not in log or
                        re.search(r'(?:disagree|not-covered \S+) [1-9]', log)):
                    raise AssertionError((setting, dialect, log))
        print(f'PASS {kernel} via HE, PeTTa and Relay, all named pairs')


def grant_relay_inputs(source, project):
    """The program for Relay: its modules under the names used here, its files as granted inputs."""
    for module, name in (("lib_lean", "lean"), ("holkernel", "hol"), ("mm0kernel", "mm0"), ("megalodon", "mg")):
        source = source.replace(f"!(import! &self {module})", f"!(import-as! &self {module} {name})")
    grants = []
    for key, path in (("article", str(project / "metta/mm0/lean/arena/013_thmProof.ndjson")),
                      ("bits", "tests/mm0/fixtures/hol.mmb"),
                      ("spec", "tests/mm0/fixtures/hol.mm0"),
                      ("other", "tests/mm0/fixtures/peano.mm0"),
                      ("identity", "tests/megalodon/verdict/checked-identity.mg")):
        if json.dumps(path) in source:
            grants += ["--relay-input", key, path]
            source = source.replace(json.dumps(path), "&" + key)
    return grants, source


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('mettapedia', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check(args.binary.resolve(strict=True), args.mettapedia.resolve(strict=True), Path(directory))
