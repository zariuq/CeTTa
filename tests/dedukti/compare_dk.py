#!/usr/bin/env python3
"""Compare the derived checker with dk on the same Dedukti source files.

The default mode provides local imports to both programs. --isolated
runs each file without object files or extra search paths. --reference-suite
instead uses the ordered dk check invocations in tests/main.ml, recording
the options and independently checking the expected dk error codes.
An expected code 900 checks the two missing-module diagnostics as an
I/O control. It never counts as a logical refusal.
--reference-profile applies one profile to every source and its imports,
including examples and calls outside the registered tests. With this mode
--sr-check sets dk's subject reduction search level, also for exports.
The registered pattern restrictions and function eta select explicit
programs. A missing profile is an incomplete comparison. The report
is JSON Lines, followed by a summary on stderr. A difference returns
1. A failure to obtain a result, including a timeout, returns 2.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
from gslt2parse_schema_v1 import StringLiteral, Symbol, parse_sexprs


def paths(name):
    if 'universo' in name.parts:
        return [name.parent, Path('tests/universo/theory')]
    if 'meta_files' in name.parts:
        return [name.parent, Path('tests/meta')]
    if 'tests' in name.parts and 'LIB' not in name.parts:
        return [name.parent, Path('tests/LIB')]
    return [name.parent]


def dk_command(dk, name, folders, options=()):
    return [dk, 'check', '--no-color', *options, *(x for d in folders for x in ('-I', d)), name]


def compile_imports(dk, root, names, timeout, options=()):
    """Try every module under the chosen flags, including negative test inputs."""
    failures = {}
    pending = names
    while pending:
        again = []
        for f in pending:
            command = dk_command(dk, f, paths(f), options)
            result = subprocess.run([*command[:-1], '-e', f], cwd=root,
                                    capture_output=True, timeout=timeout)
            if result.returncode == 255:
                if (root / f.with_suffix('.dko')).exists():
                    raise RuntimeError(f'{f} wrote an object while reporting failure')
                diagnostic = (result.stderr + result.stdout).decode('utf-8', 'replace')
                verdict = reference_verdict(result.returncode, diagnostic)
                failures[f] = dict(name=str(f), reference=verdict,
                                   diagnostic=diagnostic.replace(str(root) + '/', '').strip()[:500])
                if verdict == 'MissingObject':
                    again.append(f)
            elif result.returncode or not (root / f.with_suffix('.dko')).is_file():
                raise RuntimeError(f'{f} failed to yield a complete dk check')
            else:
                failures.pop(f, None)
        if len(again) == len(pending):
            break
        pending = again
    return failures


def missing_object_source(diagnostic):
    """Use the exact object path, since modules may share their name."""
    missing = re.findall(r'^No object file \(\.dko\) found for module .+ located at (.+\.dko)$',
                         diagnostic, re.M)
    return Path(missing[0]).with_suffix('.dk') if len(missing) == 1 else None


def derived_status(name, output, status):
    # Exactly one complete response for the requested file. Two
    # concatenated verdicts must not be read as a single reason.
    line = output.removesuffix('\n')
    if '\n' in line or '\r' in line or not line.endswith(')'):
        return 'Error'
    try:
        forms = parse_sexprs(line)
    except ValueError:
        return 'Error'
    match forms:
        case [(StringLiteral(path), (Symbol('Checked'), verdict, (Symbol('asked'), int(count))))] \
                if path == str(name) and count >= 0:
            pass
        case _:
            return 'Error'
    match verdict:
        case (Symbol('Accepted'), int(entries)) if status == 0 and entries >= 0:
            return 'Accepted'
        case (Symbol(label), StringLiteral(_), int(index), _) if index >= 0:
            codes = {'Invalid': 1, 'NotRead': 2, 'Undecided': 2, 'Limit': 2}
            if status == codes.get(label):
                return label
    return 'Error'


def missing_import(diagnostic):
    codes = re.findall(r'^\[ERROR CODE:([0-9]+)\]', diagnostic, re.M)
    missing = re.findall(r'^No file for module (.+) in path\.$', diagnostic, re.M)
    return missing[0] if codes == ['900'] and len(missing) == 1 else None


def same_missing_import(name, output, code, diagnostic):
    """Match two precise absence diagnostics, without turning either into a proof decision."""
    if derived_status(name, output, code) != 'NotRead':
        return None
    forms = parse_sexprs(output)
    match forms[0][1][1]:
        case (Symbol('NotRead'), _, _, (Symbol('NoFile'), StringLiteral(module))) if module == missing_import(diagnostic):
            return module
    return None


# Read the literal Check registrations used at b828866. The OCaml
# driver is data. Never load it as a program or infer options from file
# names. Identical texts can be registered with opposite expectations.
DIRECTORY = re.compile(r'let filename = "(tests/(?:LIB|OK|KO)/(?:[a-z_]+/)?)" \^ basename in')
REGISTRATION = re.compile(
    r'(?:let _ = )?(ok|ko) (?:~regression:true )?(?:~error:\(\x60Code ([0-9]+)\) )?'
    r'~basename:"([^"/\\]+\.dk)" \[([^\]]*)\];?')
OPTIONS = {'Eta': '--eta', 'Export': '-e', 'Standard': '--standard',
           'Type_lhs': '--type-lhs', 'Left_linear': '--ll'}


def reference_suite(source, names):
    directory = None
    tests = []
    for line_number, line in enumerate((source / 'tests/main.ml').read_text().splitlines(), 1):
        line = line.strip()
        if 'let filename =' in line and 'basename' in line:
            folder = DIRECTORY.fullmatch(line)
            if not folder:
                raise ValueError(f'unsupported test folder at tests/main.ml:{line_number}')
            directory = Path(folder[1])
        if '~basename:' not in line:
            continue
        entry = REGISTRATION.fullmatch(line)
        if not entry or directory is None or ((entry[1] == 'ok') != (entry[2] is None)):
            raise ValueError(f'unsupported registration at tests/main.ml:{line_number}')
        argv, folders = [], []
        for option in entry[4].split(';') if entry[4] else []:
            option = option.strip()
            if option in OPTIONS:
                argv.append(OPTIONS[option])
            elif check := re.fullmatch(r'Sr_check ([0-9]+)', option):
                argv.extend(('--sr-check', check[1]))
            elif folder := re.fullmatch(r'Import "(tests/(?:LIB|OK|KO))"', option):
                argv.extend(('-I', folder[1]))
                folders.append(Path(folder[1]))
            else:
                raise ValueError(f'unsupported check option at tests/main.ml:{line_number}')
        tests.append((directory / entry[3], argv, folders, int(entry[2]) if entry[2] else None))
    covered = {name for name, *_ in tests}
    expected = {p for p in names if p.parts[:2] in {('tests', 'LIB'), ('tests', 'OK'), ('tests', 'KO')}}
    if not tests or covered != expected:
        raise ValueError(f'reference registration mismatch: {sorted(covered ^ expected)}')
    return tests


def reference_verdict(status, diagnostic, registration=None):
    """Report a decision only for a complete diagnostic in the expected mode."""
    success = re.search(r'^\[SUCCESS\]', diagnostic, re.M)
    codes = re.findall(r'^\[ERROR CODE:([0-9]+)\]', diagnostic, re.M)
    if status == 0 and success and not codes:
        return 'Accepted' if registration is None or registration[2] is None else 'Error'
    if status == 255 and not success and len(codes) == 1:
        if registration is not None and int(codes[0]) != registration[2]:
            return 'Error'
        if codes[0] == '900':
            return 'MissingImport' if missing_import(diagnostic) else 'Error'
        if codes[0] == '902':
            return 'MissingObject' if missing_object_source(diagnostic) else 'Error'
        # Ambiguous paths and failures to open or export a module do not
        # decide whether a declaration is correct.
        if codes[0] in ('901', '303', '304', '305', '402'):
            return 'Error'
        if codes[0] == '207':
            return ('Unsupported' if re.search(r'^Feature not implemented\.$', diagnostic, re.M) else 'Error')
        return 'Invalid'
    return 'Error'


def pattern_options(argv, guards="checked", roots="first"):
    """Match the selected pattern checks and import policy."""
    opts = ['--guards', guards, '--roots', roots, '--arity', 'functional' if '--eta' in argv else 'strict',
            '--left-linear', 'true' if '--ll' in argv else 'false',
            '--type-lhs', 'true' if '--type-lhs' in argv else 'false']
    if '--standard' in argv or '--explicit-import' in argv:
        opts.extend(('--explicit-import', 'true'))
    return opts


def profile(argv):
    """The pattern and eta programs supply the optional bracket diagnostics."""
    return 'eta' if '--eta' in argv else 'patterns'


def compare(args, root, name, registration=None):
    record = {}
    if registration is None:
        paths_for_case = [] if args.isolated else paths(name)
        argv = args.reference_options
        command = dk_command(args.dk, name, paths_for_case, argv)
        folders = paths_for_case[1:]
        if args.reference_profile:
            record.update(reference_options=argv)
    else:
        argv, folders, expected_error = registration
        command = [args.dk, 'check', '--no-color', *argv, name]
        record.update(reference_options=argv, expected_error=expected_error)
    source = root / name
    checksum = hashlib.sha256(source.read_bytes()).hexdigest()
    stock = subprocess.run(command, cwd=root,
                           capture_output=True, timeout=args.timeout)
    diagnostic = (stock.stderr + stock.stdout).decode('utf-8', 'replace')
    reference = reference_verdict(stock.returncode, diagnostic, registration)
    program = args.program
    options = [x for d in folders for x in ('--folder', root / d)]
    if registration is not None or args.reference_profile:
        record['pattern_options'] = pattern_options(argv, args.guards, args.roots)
        options += record['pattern_options']
        selected = profile(argv)
        program = {'eta': args.eta_program, 'patterns': args.pattern_program}[selected]
        record['profile'] = selected
    record['program_sha256'] = hashlib.sha256(program.read_bytes()).hexdigest()
    if args.retry_budget is not None:
        options += ['--retry-budget', str(args.retry_budget)]
    result = subprocess.run([args.cetta, '--quiet', '--no-results', '--lang', 'petta',
                             ROOT / 'tools/check_dedukti.metta', '--reader', args.reader,
                             *options, program, source],
                            cwd=ROOT, capture_output=True, timeout=args.timeout)
    if record['program_sha256'] != hashlib.sha256(program.read_bytes()).hexdigest():
        raise RuntimeError(f'program changed while checking {name}')
    if checksum != hashlib.sha256(source.read_bytes()).hexdigest():
        raise RuntimeError(f'input changed while checking {name}')
    output = result.stdout.decode('utf-8')
    if reference == 'MissingImport':
        missing = same_missing_import(source, output, result.returncode, diagnostic)
        if missing is not None:
            record['same_missing_import'] = missing
            if registration is not None and expected_error == 900:
                record['file_control'] = 'missing_import'
    return dict(name=str(name), sha256=checksum, reference=reference,
                derived=derived_status(source, output, result.returncode),
                message=output.replace(str(root) + '/', '').strip(),
                diagnostic=diagnostic.replace(str(root) + '/', '').strip()[:500], **record)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path)
    parser.add_argument('--dk', default='dk', help='reference executable for this source version')
    parser.add_argument('--cetta', type=Path, default=ROOT / 'cetta')
    parser.add_argument('--program', type=Path, default=ROOT / 'runtime/checkers/dedukti.inferences.tcalc')
    parser.add_argument('--pattern-program', type=Path,
                        help='program for --type-lhs (defaults to dedukti-patterns.inferences.tcalc beside --program)')
    parser.add_argument('--eta-program', type=Path,
                        help='program for --eta (defaults to dedukti-eta.inferences.tcalc beside --program)')
    parser.add_argument('--reader', choices=('transform', 'parser'), default='transform')
    parser.add_argument('--guards', choices=('checked', 'conditional'),
                        help='bracket policy for a reference profile or suite (default checked)')
    parser.add_argument('--roots', choices=('first', 'all'),
                        help='bare constant policy for a reference profile or suite (default first)')
    parser.add_argument('--retry-budget', type=int)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--isolated', action='store_true')
    modes.add_argument('--reference-suite', action='store_true',
                       help='compare the ordered dk check tests with their registered options')
    modes.add_argument('--reference-profile', choices=('default', 'eta'),
                       help='use the matching checker for dk check or dk check --eta on every file')
    parser.add_argument('--sr-check', type=int, metavar='LEVEL',
                        help='set the dk subject reduction search level for a uniform --reference-profile')
    parser.add_argument('--timeout', type=float, help='optional seconds per invocation')
    args = parser.parse_args()
    exe = shutil.which(args.dk)
    if exe is None:
        parser.error('dk was not found')
    args.dk = Path(exe).resolve()
    args.cetta = args.cetta.resolve(strict=True)
    args.program = args.program.resolve(strict=True)
    args.reference_options = ['--eta'] if args.reference_profile == 'eta' else []
    if args.sr_check is not None:
        if not args.reference_profile:
            parser.error('--sr-check requires --reference-profile')
        args.reference_options.extend(('--sr-check', str(args.sr_check)))
    if args.reference_suite or args.reference_profile:
        args.guards = args.guards or 'checked'
        args.roots = args.roots or 'first'
        args.eta_program = (args.eta_program or args.program.with_name('dedukti-eta.inferences.tcalc')).resolve()
        args.pattern_program = (args.pattern_program or args.program.with_name('dedukti-patterns.inferences.tcalc')).resolve()
    elif args.eta_program or args.pattern_program or args.guards or args.roots:
        parser.error('the additional programs and policies require --reference-suite or --reference-profile')
    source = args.repository.resolve(strict=True)
    names = sorted(f.relative_to(source) for tree in ('tests', 'examples')
                   for f in (source / tree).rglob('*.dk')
                   if f.is_file() and 'expected' not in f.relative_to(source).parts)
    if not names or not all(any(n.parts[0] == d for n in names) for d in ('tests', 'examples')):
        parser.error('expected Dedukti tests and examples')
    counts = Counter()
    same_missing = Counter()
    controls = Counter()
    try:
        cases = ([(name, options) for name, *options in reference_suite(source, names)]
                 if args.reference_suite else [(name, None) for name in names])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in names:
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source / name, root / name)
            failures = {}
            if not args.isolated and not args.reference_suite:
                failures = compile_imports(args.dk, root, names, args.timeout, args.reference_options)
            for name, registration in cases:
                row = compare(args, root, name, registration)
                if row['reference'] == 'MissingObject':
                    dependency = missing_object_source(row['diagnostic'])
                    if dependency in failures:
                        row['failed_export'] = failures[dependency]
                if row.get('file_control') == 'missing_import':
                    controls[row['same_missing_import']] += 1
                else:
                    counts[row['reference'], row['derived']] += 1
                if 'same_missing_import' in row and 'file_control' not in row:
                    same_missing[row['same_missing_import']] += 1
                print(json.dumps(row, ensure_ascii=False), flush=True)
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as err:
        print(f'Comparison incomplete: {err}', file=sys.stderr)
        return 2
    for (stock, derived), count in sorted(counts.items()):
        print(f'dk {stock}, derived {derived}, {count} files', file=sys.stderr)
    for name, count in sorted(controls.items()):
        print(f'PASS: {count} registered file controls for missing import {name} (no decision)', file=sys.stderr)
    for name, count in sorted(same_missing.items()):
        print(f'Both report missing import {name} in {count} cases (no decision)', file=sys.stderr)
    if any(a not in ('Accepted', 'Invalid') or b not in ('Accepted', 'Invalid') for a, b in counts):
        return 2
    return int(any(a != b for a, b in counts))


if __name__ == '__main__':
    sys.exit(main())
