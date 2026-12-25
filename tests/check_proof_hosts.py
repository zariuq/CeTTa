"""Exercise the proof checkers through input streams and retained MeTTa values."""
import argparse
import contextlib
import itertools
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import threading

from check_proof_documents import ROOT


def examples(project):
    source = json.dumps(str(project / 'metta/mm0/lean/arena/013_thmProof.ndjson'))
    yield 'lean', f'''!(import! &self lib_lean)
!(lean:check-file {source} standard)''', [
        '(Checked (Root "thmProof") (Statement "dc5b30155fc53d8c") (Proof "98ca8eff19b7dfd0")',
        '(Declarations 2) (Axioms ())']
    yield 'hol', '''!(import! &self holkernel)
!(let $k (hol:kernel) (hol:sequent (hol:refl $k (v "x" (T "bool")))))''', [
        '(thm () (A (A (c "=" (T "fun" (T "bool") (T "fun" (T "bool") (T "bool")))) '
        '(v "x" (T "bool"))) (v "x" (T "bool"))))']
    # A refused load must preserve the destination. A successful load
    # must populate it exactly once.
    yield 'mm0', '''!(import! &self mm0kernel)
!(let $th (mm0:theory)
   (let $bad (mm0:load-mmb $th "tests/mm0/fixtures/hol.mmb" "tests/mm0/fixtures/peano.mm0")
     (let $ok (mm0:load-mmb $th "tests/mm0/fixtures/hol.mmb" "tests/mm0/fixtures/hol.mm0")
       (Result $bad $ok (mm0:load-mmb $th "tests/mm0/fixtures/hol.mmb" "tests/mm0/fixtures/hol.mm0")))))''', [
        '(Result (mm0:refused "REFUSED"', '(mm0:loaded 3 34 127)',
        '(mm0:refused "REFUSED" "an MMB file loads into an empty theory")']
    # The first session outlives the worker that read its document.
    statement = '(Megalodon.judgment (Megalodon.context 0 (types) (hypotheses)) (Tm.imp (Tm.named "A") (Tm.named "A")))'
    yield 'mg', '''!(import! &self megalodon)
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
    args = [binary, '--lang', 'hol', '--profile', 'open', '--count-only']
    for data, code in ((proof, 0), (proof[:-1], 2), (proof + b'!', 2), (proof + bytes(65536), 2)):
        p = subprocess.run([*args, '-'], env=env, input=data, capture_output=True, timeout=30)
        if p.returncode != code or p.stdout != (b'' if code else b'1\n') or (
                code and b'MALFORMED' not in p.stderr):
            raise AssertionError((len(data), p.returncode, p.stdout, p.stderr))
    check_prefix(args, env, b'!' + proof[1:48], 2, b'bad magic')
    print('PASS HOL input through EOF and early header failure')
    examples = ROOT / 'tests/megalodon/verdict'
    identity = (examples / 'checked-identity.mg').read_bytes()
    signature = examples / 'verdict_sig.mgs'
    use = examples / 'signature-axiom.mg'
    comment = ('(** ' + 'π😀\n'*3500 + ' *)\n').encode()
    args = [binary, '--lang', 'mg']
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
            raise AssertionError((flags, p.returncode, p.stdout, p.stderr))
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
    source = f'''!(import! &self lib_lean)
!(let $parent (lean:environment "{prefix}" sealed)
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
    accepted = ('(Checked (Root "thmProof") (Statement "dc5b30155fc53d8c") '
                '(Proof "98ca8eff19b7dfd0") (Declarations 1) (Axioms ()))')
    for dialect, same in (('he', 'True'), ('petta', 'true')):
        env = dict(os.environ, PATH='')
        for key in ('CETTA_CHECK', 'CETTA_CHECK_REPORT'):
            env.pop(key, None)
        p = subprocess.run([binary, '--lang', dialect, '--quiet', '-e', source], cwd=ROOT, env=env,
                           text=True, capture_output=True, timeout=30)
        if (p.returncode or p.stderr or p.stdout.count(accepted) != 3 or
                f'(Branches {accepted} (Refused ' not in p.stdout or
                '(Refused "thmProof" "declaration not found in theory")' not in p.stdout or
                '(LeanStats (Declarations 1)' not in p.stdout or
                f'{accepted} {same} "thmProof")' not in p.stdout or
                '(Refused "lean:check-file"' not in p.stdout):
            raise AssertionError((dialect, p.returncode, p.stdout, p.stderr))
    print('PASS Lean branch isolation, interrupted extensions and retained declarations')


def check_race(binary, project, work):
    """A program asks the same of two files and takes the first answer. One of the files has no
    end: the work on it runs until it hears that nobody waits for it."""
    rows = (project / 'metta/mm0/lean/arena/013_thmProof.ndjson').read_text().splitlines(True)
    small = 'tests/megalodon/verdict/checked-identity.mg'
    identity = (ROOT / small).read_text()

    def lean():
        yield from rows
        proved = json.loads(rows[-1])
        for i in itertools.count(len(rows)):
            proved['thm'].update(name=i, all=[i])
            yield json.dumps({'in': i, 'str': {'pre': 0, 'str': f'again{i}'}}) + '\n' + json.dumps(proved) + '\n'

    def megalodon():
        for i in itertools.count():
            yield identity.replace('Identity', f'Identity{i}')

    for library, question, answer, endless, other in (
            ('lib_lean', '(lean:check-file "{}" sealed)', '(Checked (Root "thmProof")', lean(), ''.join(rows)),
            ('megalodon', '(mg:check-document () "{}" ())', ' verified (summary (theorems 1)', megalodon(), identity),
            ('megalodon', '(mg:gslt-tokens "{}")', '(Megalodon.tokens ', megalodon(), identity),
            ('megalodon', '(mg:gslt-items () "{}")', '(Megalodon.items ', megalodon(), identity),
            ('megalodon', f'(mg:gslt-items ("{{}}") "{small}")', '(Megalodon.items ', megalodon(), identity)):
        operation = question[1:].split()[0].replace(':', '-')
        running, second = work / f'{operation}-endless', work / f'{operation}-other'
        for path in running, second:
            os.mkfifo(path)

        def write():
            with contextlib.suppress(BrokenPipeError), open(running, 'w') as stream:
                for i, part in enumerate(endless):
                    stream.write(part)
                    if i == 5000:
                        second.write_text(other)

        writer = threading.Thread(target=write, daemon=True)
        writer.start()
        source = f'''!(import! &self {library})
!(pragma! num-threads 2)
!(once (hyperpose ({question.format(running)} {question.format(second)})))'''
        p = subprocess.run([binary, '--lang', 'petta', '--quiet', '-e', source], cwd=ROOT,
                           env=dict(os.environ, PATH=''), text=True, capture_output=True, timeout=60)
        if p.returncode or p.stderr or answer not in p.stdout:
            raise AssertionError((question, p.returncode, p.stdout, p.stderr))
        writer.join()
        for path in running, second:
            path.unlink()
    print('PASS a check or a reading ends when nobody waits for it')


def check_nesting(binary, project, work):
    """A document may nest deeper than the stack of the program that reads it: a check has the stack
    of a thread of its own. Without that thread there is no verdict, and never a refusal."""
    document, article = work / 'nested.mg', project / 'metta/mm0/lean/arena/013_thmProof.ndjson'

    def ends(*args, **options):
        env = dict(os.environ, PATH='')
        if options:  # the search for leaks needs a thread too
            env['ASAN_OPTIONS'] = env.get('ASAN_OPTIONS', '') + ':detect_leaks=0'
        return subprocess.run([binary, '--lang', *args], cwd=ROOT, env=env, text=True,
                              capture_output=True, timeout=120, **options)

    library = f'!(import! &self megalodon)\n!(mg:check-document () "{document}" ())'
    for innermost, status, answer in (('H', 0, 'verified'),
                                      ('(I Q H)', 2, 'Proof term proves _1 but expected to prove _0')):
        proof = 'I P (' * 100000 + innermost + ')' * 100000
        document.write_text(f'''Theorem I : forall P:prop, P -> P. let P. assume H. exact H. Qed.
Theorem T : forall P Q:prop, P -> P. let P Q. assume H. exact {proof}. Qed.
''')
        for p, code in (ends('mg', document), status), (ends('petta', '-e', library), 0):
            if p.returncode != code or answer not in p.stdout:
                raise AssertionError((innermost, p.args[2], p.returncode, p.stdout[-400:], p.stderr[-400:]))
    print('PASS a Megalodon document may nest as deeply in a program as on the command line')

    def alone():
        resource.setrlimit(resource.RLIMIT_NPROC, (0, resource.getrlimit(resource.RLIMIT_NPROC)[1]))

    probe = 'import threading; threading.Thread(target=int).start()'
    if not subprocess.run([sys.executable, '-c', probe], preexec_fn=alone, capture_output=True).returncode:
        print('SKIP a check without its thread: no limit keeps this user from making one')
        return
    document.write_text((ROOT / 'tests/megalodon/verdict/checked-identity.mg').read_text())
    lean = f'!(import! &self lib_lean)\n!(lean:check-file "{article}" standard)'
    for args, code, answer in ((('mg', document), 4, '(mg:resource "no thread'),
                               (('he', '-e', library), 0, '(MegalodonResource "no thread'),
                               (('petta', '-e', lean), 0, '(Checked (Root "thmProof")')):
        p = ends(*args, preexec_fn=alone)
        if p.returncode != code or answer not in p.stdout + p.stderr or 'verdict' in p.stdout:
            raise AssertionError((args[0], p.returncode, p.stdout, p.stderr))
    print('PASS without its thread a Megalodon check has no verdict, and Lean reads on the stack it has')


def check(binary, project, work):
    check_streams(binary)
    check_branches(binary, project, work)
    check_race(binary, project, work)
    check_nesting(binary, project, work)
    env = dict(os.environ, PATH='')
    for key in ('CETTA_CHECK', 'CETTA_CHECK_REPORT'):
        env.pop(key, None)
    for kernel, source, expected in examples(project):
        for dialect in ('he', 'petta', 'relay'):
            grants, text = grant_relay_inputs(source, project) if dialect == 'relay' else ([], source)
            p = subprocess.run([binary, '--lang', dialect, '--quiet', *grants, '-e', text],
                               cwd=ROOT, env=env, text=True, capture_output=True, timeout=60)
            if p.returncode or p.stderr:
                raise AssertionError((kernel, dialect, p.returncode, p.stderr))
            tail = p.stdout
            for part in expected:
                _, found, tail = tail.partition(part)
                if not found:
                    raise AssertionError((kernel, dialect, part, p.stdout))
        print(f'PASS {kernel} via HE, PeTTa and Relay')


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
