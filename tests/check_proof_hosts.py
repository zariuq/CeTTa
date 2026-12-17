"""Exercise the named proof engines through ordinary retained MeTTa values."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_proof_engines import PAIRS, ROOT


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


def check(binary, project, work):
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
