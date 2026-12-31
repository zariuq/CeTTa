#!/usr/bin/env python3
"""Check Megalodon's six partial MML21 sources with their corpus signatures."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

from compare_elab_rows import documents

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
from gslt2parse_schema_v1 import StringLiteral, Symbol, parse_sexprs


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('megalodon', type=Path, help='Megalodon checkout with bin and examples')
    parser.add_argument('--cetta', type=Path, default=ROOT / 'cetta')
    parser.add_argument('--program', type=Path, default=ROOT / 'runtime/checkers/megalodon.inferences.tcalc')
    args = parser.parse_args()
    producer = (args.megalodon / 'bin/megalodon').resolve(strict=True)
    examples = (args.megalodon / 'examples').resolve(strict=True)
    binary = args.cetta.resolve(strict=True)
    program = args.program.resolve(strict=True)
    names = [f't{i}_xregular_manual1' for i in range(3, 7)]
    combined, admitted = 't3t4t5t6_xregular_manual1', 't48_ordinal3'
    files = [examples / 'mml21' / (n + '.mg') for n in [*names, combined, admitted]]

    def replay(path, status, verdict, count, admissions=(), axioms=()):
        expected = (StringLiteral(str(path)), (Symbol('Checked'), verdict,
                    (Symbol('asked'), count), (Symbol('theorems'), count if not status else 0),
                    (Symbol('axioms'), axioms), (Symbol('admitted'), admissions)))
        for reader in ('parser', 'transform'):
            run = subprocess.run([binary, '--quiet', '--no-results', '--lang', 'petta',
                                  'tools/check_megalodon.metta', '--reader', reader, program, path],
                                 cwd=ROOT, capture_output=True, text=True)
            require(run.returncode == status and not run.stderr and parse_sexprs(run.stdout) == [expected],
                    (path.name, reader, run.returncode, run.stdout, run.stderr))

    claims = {}
    proofs = {}
    # Compare complete statements, including their terms, ignoring just the source line.
    def statements(rows):
        return [row.rsplit(b' ', 1)[0] for row in rows if row.startswith(b'(THM "')]

    with tempfile.TemporaryDirectory() as work:
        for rel, argv in documents(examples, files):
            name = Path(rel).stem
            bare = subprocess.run([producer, '-sexprinfo', argv[-1]], cwd=examples, capture_output=True)
            require(bare.returncode == 1 and
                    b'An implicit operator was used on a set before declared.' in bare.stdout, (rel, 'bare'))
            source = subprocess.run([producer, '-sexprinfo', *argv], cwd=examples, capture_output=True)
            require(source.returncode == 0 and not source.stderr, (rel, source.returncode, source.stderr))
            path = Path(work) / (name + '.sexpr')
            path.write_bytes(source.stdout)
            rows = source.stdout.splitlines()
            claims[name] = statements(rows)
            proofs[name] = [row for row in rows if row.startswith(b'(PROOF ')]
            count = 4 if name == combined else 0 if name == admitted else 1
            require(len(claims[name]) == max(count, 1), (rel, 'claims'))
            require(len(proofs[name]) == rows.count(b'(QED)') == count, (rel, 'proofs'))
            extra = (StringLiteral(admitted),) if name == admitted else ()
            replay(path, 0, (Symbol('Accepted'), len(rows)), count, extra)

        require(len(set(claims[combined])) == 4 and
                claims[combined] == [claims[n][0] for n in names], 'combined statements')
        # The standalone original contains the same statement with a different
        # signature and an admission. It must keep its own result.
        original = subprocess.run([producer, '-sexprinfo', 'mml21/t3_xregular.mg'],
                                  cwd=examples, capture_output=True)
        require(original.returncode == 0 and not original.stderr, 'standalone source')
        rows = original.stdout.splitlines()
        require(statements(rows) == claims[names[0]], 'standalone statement')
        path = Path(work) / 't3_xregular.sexpr'
        path.write_bytes(original.stdout)
        replay(path, 0, (Symbol('Accepted'), len(rows)), 0,
               (StringLiteral('t3_xregular'),), (StringLiteral('Eps_i_ax'),))

        # A complete proof of the next statement cannot prove the first.
        path = Path(work) / (names[0] + '.sexpr')
        rows = path.read_bytes().splitlines()
        index = rows.index(proofs[names[0]][0])
        rows[index] = proofs[names[1]][0].replace(b'"t4_xregular"', b'"t3_xregular"', 1)
        path.write_bytes(b'\n'.join(rows) + b'\n')
        replay(path, 1, (Symbol('Refused'), index + 1,
                         (Symbol('NotAdmitted'), (Symbol('ProofOf'), StringLiteral('t3_xregular')))), 1)
    print('PASS: six omitted-signature controls, eight proofs of four statements, '
          'one admission, the separately admitted original and a mismatched proof through both readers')


if __name__ == '__main__':
    main()
