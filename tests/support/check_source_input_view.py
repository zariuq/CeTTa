#!/usr/bin/env python3
"""Captured input heads preserve occurrences across later Space mutations."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('work', type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    args.work.mkdir(parents=True, exist_ok=False)
    common = '''!(import! &self langdef)
(= (view:owner (SourceInputViewV1 $owner)) $owner)
(= (view:error (Error $call $reason)) Rejected)
'''
    cases = {}
    cases['indexed-heads-all-arities'] = '''!(let* (($space (new-space))
 ($_ (view:noise $space 1000))
 ($_ (add-atom $space (Edge "a" "b")))
 ($_ (add-atom $space (Edge "a" "b")))
 ($_ (add-atom $space (Edge "bad-arity")))
 ($_ (add-atom $space Edge))
 ($view (view:owner (langdef:capture-input-view $space)))
 ($occurrences (langdef:input-view-occurrences $view ("Edge"))))
 (test (Selected $occurrences (langdef:input-view-record $view))
 (Selected ((Edge "a" "b") (Edge "a" "b") (Edge "bad-arity") Edge)
   (SourceInputViewRecordV1 1004 4 4))))
'''
    common += '''(= (view:noise $space $n)
 (if (== $n 0) ()
  (let $_ (add-atom $space (Noise $n)) (view:noise $space (- $n 1)))))
'''
    original = '''($_ (add-atom $space (Edge "a" "b")))
 ($_ (add-atom $space (Other "keep")))
 ($_ (add-atom $space (Edge "b" "c")))
 ($view (view:owner (langdef:capture-input-view $space)))'''
    mutations = {
        'append': '($_ (add-atom $space (Edge "late" "occurrence")))',
        'remove': '($_ (remove-atom $space (Edge "a" "b")))',
        'replace': '''($_ (remove-atom $space (Edge "a" "b")))
 ($_ (add-atom $space (Edge "new" "occurrence")))''',
        'clear': '($_ (collapse (match $space $occurrence (remove-atom $space $occurrence))))',
    }
    for name, mutation in mutations.items():
        cases['snapshot-' + name] = f'''!(let* (($space (new-space))
 {original}
 {mutation}
 ($occurrences (langdef:input-view-occurrences $view ("Edge")))
 ($again (langdef:input-view-occurrences $view ("Edge"))))
 (test (Snapshot $occurrences $again)
 (Snapshot ((Edge "a" "b") (Edge "b" "c")) ((Edge "a" "b") (Edge "b" "c")))))
'''
    cases['heads-are-a-set'] = f'''!(let* (($space (new-space))
 {original}
 ($occurrences (langdef:input-view-occurrences $view ("Other" "Edge" "Edge"))))
 (test $occurrences ((Edge "a" "b") (Other "keep") (Edge "b" "c"))))
'''
    cases['projected-join-across-writes'] = '''!(let* (($space (new-space))
 ($_ (add-atom $space (Edge "a" "p")))
 ($_ (add-atom $space (Edge "a" "p")))
 ($_ (add-atom $space (Edge "a" "q")))
 ($_ (add-atom $space (Label "p" "old")))
 ($before (view:owner (langdef:capture-input-view $space)))
 ($_ (remove-atom $space (Label "p" "old")))
 ($_ (add-atom $space (Label "p" "new")))
 ($after (view:owner (langdef:capture-input-view $space))))
 (test (Snapshots
   (langdef:input-view-match $before ((Edge $a $b) (Label $b $c)) ($c $a))
   (langdef:input-view-match $after ((Edge $a $b) (Label $b $c)) ($c $a)))
 (Snapshots (SourceInputMatchesV1 (("old" "a") ("old" "a")))
            (SourceInputMatchesV1 (("new" "a") ("new" "a"))))))
'''
    cases['empty-join-and-declined-input'] = '''!(let* (($space (new-space))
 ($_ (add-atom $space (Edge "a" "b")))
 ($before (view:owner (langdef:capture-input-view $space)))
 ($_ (add-atom $space (Edge $open "b")))
 ($after (view:owner (langdef:capture-input-view $space))))
 (test (Snapshots
   (langdef:input-view-match $before ((Edge "absent" $b)) ($b))
   (langdef:input-view-match $after ((Edge $a $b)) ($a)))
 (Snapshots (SourceInputMatchesV1 ()) SourceInputMatchDeclinedV1)))
'''
    cases['projection-from-retained-cursor'] = '''!(bind! &join-source (new-space))
!(add-atom &join-source (Edge "a" "b"))
!(add-atom &join-source (Label "b" "old"))
!(let $view (view:owner (langdef:capture-input-view &join-source))
 (let $cursor (langdef:source-cursor (Captured $view))
  (bind! &join-cursor (new-state $cursor))))
!(remove-atom &join-source (Label "b" "old"))
!(add-atom &join-source (Label "b" "new"))
!(test (let (Captured $view) (langdef:source-cursor-state (get-state &join-cursor))
 (langdef:input-view-match $view ((Edge $a $b) (Label $b $c)) ($c)))
 (SourceInputMatchesV1 (("old"))))
'''
    cases['empty-and-missing-head'] = f'''!(let* (($space (new-space))
 {original})
 (test (Selections (langdef:input-view-occurrences $view ())
   (langdef:input-view-occurrences $view ("Absent"))) (Selections () ())))
'''
    cases['forged-and-invalid'] = '''!(test (view:error (langdef:input-view-occurrences
 (NativeHandle "cetta.source-input-view.v1" 1) ("Edge"))) Rejected)
!(test (view:error (langdef:capture-input-view 17)) Rejected)
!(let* (($space (new-space)) ($view (view:owner (langdef:capture-input-view $space))))
 (test (view:error (langdef:input-view-occurrences $view (Edge))) Rejected))
'''
    cases['no-evaluation'] = '''(= (Edge "a" "b") (add-atom &self (Unexpected)))
!(let* (($space (new-space))
 ($_ (add-atom $space (Edge "a" "b")))
 ($view (view:owner (langdef:capture-input-view $space))))
 (test (size-atom (langdef:input-view-occurrences $view ("Edge"))) 1))
!(test (collapse (match &self (Unexpected) yes)) ())
'''
    cases['set-space'] = '''!(let* (($space (new-space set))
 ($_ (add-atom $space (Edge "a" "b")))
 ($_ (add-atom $space (Edge "a" "b")))
 ($view (view:owner (langdef:capture-input-view $space)))
 ($_ (remove-atom $space (Edge "a" "b"))))
 (test (langdef:input-view-occurrences $view ("Edge")) ((Edge "a" "b"))))
'''
    cases['unsupported-layout-retains-fallback'] = '''!(let $space (new-space stack)
 (test (langdef:capture-input-view $space) SourceInputCopyV1))
'''
    results = []
    for name, body in cases.items():
        path = args.work / (name + '.metta')
        path.write_text(common + body + f'!(println! (InputViewCasePassed {name}))\n')
        result = subprocess.run([binary, '--lang', 'petta', '--profile', 'extended',
            '--run-contract', path], capture_output=True, timeout=60)
        (args.work / (name + '.out')).write_bytes(result.stdout)
        (args.work / (name + '.err')).write_bytes(result.stderr)
        diagnostics = re.sub(rb'run: status 0; queries [0-9]+; unsettled 0\n', b'', result.stderr)
        assert result.returncode == 0 and not diagnostics and result.stdout.count('✅'.encode()) == body.count('(test '), (name, result.returncode, result.stdout[-1800:], result.stderr[-1200:])
        assert f'(InputViewCasePassed {name})'.encode() in result.stdout, name
        results.append(name)
    (args.work / 'summary.json').write_text(json.dumps({
        'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
        'cases': results}, indent=2) + '\n')
    print(f'(SourceInputViewV1Summary {len(results)} passed)')


if __name__ == '__main__':
    main()
