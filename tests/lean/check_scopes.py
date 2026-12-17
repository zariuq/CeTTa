"""Reconcile LeanScopes with whole exports and exercise both host languages."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from modular_receipts import ExportTerms


ROOT = Path(__file__).resolve().parents[2]
MODULE = 'IndexedContainer'
ROOTS = [MODULE + '.step', MODULE + '.peel']


def declarations(data):
    """Resolve local tables and keep all bodies, including theorem proofs."""
    terms = ExportTerms()
    result = {}
    for row in map(json.loads, data.splitlines()):
        if terms.primitive(row) or set(row) == {'meta'}:
            continue
        if 'inductive' in row:
            entries = row['inductive'].items()
        else:
            (kind, item), = row.items()
            entries = [(kind, [item])]
        for kind, group in entries:
            for item in group:
                declaration = terms.declaration(item)
                name = declaration['name']
                if name in result:
                    raise AssertionError('duplicate declaration')
                result[name] = (kind, declaration)
    return result


def run(args, work):
    source = Path(__file__).with_name(MODULE + '.lean').resolve()
    env = dict(os.environ, LEAN_PATH=str(work))
    subprocess.run([args.lean, '-R', source.parent, '-o', work / (MODULE + '.olean'), source],
                   check=True, env=env)
    scopes = [args.scopes] if args.scopes else [args.lean, '--run', ROOT / 'tools/LeanScopes.lean']

    def export(*argv, fail=False):
        p = subprocess.run([*scopes, *argv], env=env, capture_output=True)
        if (p.returncode != 0) != fail:
            raise AssertionError((argv, p.returncode, p.stderr, p.stdout[:256]))
        return p.stdout

    complete = declarations(export('module', MODULE))
    originals = [declarations(subprocess.check_output([args.leanexport, MODULE, '--', root], env=env))
                 for root in ROOTS]
    split = work / 'split'
    export('split', split, MODULE, *ROOTS)
    manifest = json.loads((split / 'index.json').read_text())
    base = declarations((split / manifest['common']).read_bytes())
    if (set(base) != originals[0].keys() & originals[1].keys() or
            len(base) != manifest['constants'] or len(manifest['branches']) != len(ROOTS)):
        raise AssertionError('incorrect common prefix')
    for index, entry in enumerate(manifest['branches']):
        extra = declarations((split / entry['file']).read_bytes())
        if (entry['root'] != ROOTS[index] or len(extra) != entry['constants'] or
                not base.keys().isdisjoint(extra) or base | extra != originals[index]):
            raise AssertionError(entry)
    unit = work / 'unit'
    export('unit', unit, MODULE)
    info = json.loads((unit / 'index.json').read_text())
    imports = declarations((unit / info['common']).read_bytes())
    own = declarations((unit / info['local']).read_bytes())
    if (not own or len(own) != info['owned'] or len(imports) != info['constants']
            or not own.keys().isdisjoint(imports) or imports | own != complete
            or sum(kind == 'thm' for kind, _ in own.values()) != info['theorems']):
        raise AssertionError(info)
    export('unit', unit, MODULE, fail=True)
    export('split', work / 'duplicate', MODULE, *ROOTS, ROOTS[0], fail=True)
    export('split', work / 'definition', MODULE, ROOTS[0], MODULE + '.contents', fail=True)

    def path(d, f):
        return json.dumps(str(d / f), ensure_ascii=False)

    env = {k: v for k, v in os.environ.items() if not k.startswith('CETTA_')}
    env['PATH'] = ''
    for engine in ('native', 'metta', 'derived'):
        source = f'''!(import! &self lib_lean)
!(let $base (lean:environment {path(split, manifest['common'])} {engine}-standard)
    (let* (($first (lean:check-file {path(split, manifest['branches'][0]['file'])} $base))
           ($second (lean:check-file {path(split, manifest['branches'][1]['file'])} $base)))
      (Results $first $second)))
!(let $imports (lean:environment {path(unit, info['common'])} {engine}-standard)
    (lean:check-file {path(unit, info['local'])} $imports))
!(lean:check-file {path(unit, info['local'])} {engine}-standard)'''
        for dialect in ('he', 'petta'):
            p = subprocess.run([args.binary, '--lang', dialect, '--quiet', '-e', source],
                               cwd=ROOT, env=env, text=True, capture_output=True)
            if (p.returncode or p.stderr or p.stdout.count('(Checked (Root ') != 3 or
                    p.stdout.count(f'(Backend "{engine}")') != 3 or p.stdout.count('(Refused ') != 1
                    or any(f'(Checked (Root "{name}")' not in p.stdout for name in ROOTS)):
                raise AssertionError((engine, dialect, p.returncode, p.stdout, p.stderr))
    print('PASS exact Lean exports, branch scopes, module imports and missing dependencies')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--leanexport', default='leanexport')
    parser.add_argument('--scopes', help='compiled LeanScopes executable')
    args = parser.parse_args()
    args.binary = args.binary.resolve()
    with tempfile.TemporaryDirectory() as work:
        run(args, Path(work))
