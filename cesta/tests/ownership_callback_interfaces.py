"""Callable contracts inferred from ordinary C record fields.

The interface is independent of implementation names. Installing a function
requires the real C prototype and a compatible resource signature; raw
function-pointer type compatibility alone does not admit an implementation.
"""

import argparse
import json
from pathlib import Path
from corpus import WORKSPACE
import shutil
import subprocess
import tempfile

from ownership_core import ROOT, BINARY
from oracles.pro_compact_cesta import parse
from ownership_composition import dump, section


FIXTURE = ROOT / 'tests/ownership/callback-interfaces.json'
FRAGMENTS = {key: '\n'.join(lines) for key, lines in json.loads(FIXTURE.read_text()).items()}

HEADER = FRAGMENTS['HEADER']
CONTRACTS = FRAGMENTS['CONTRACTS']
PROVIDER = FRAGMENTS['PROVIDER']
CONSUMER = FRAGMENTS['CONSUMER']


def unit(body, contracts=''):
    return ('(cesta native-c/1 compact-c/2 (unit (ownership (check-all) ' + contracts +
            ') (include "reader.h") (native ' + json.dumps(body) + ')))\n')


def run(command, accepted=True, cwd=ROOT):
    result = subprocess.run(list(map(str, command)), cwd=cwd, text=True, capture_output=True)
    assert (result.returncode == 0) == accepted, (command, result.returncode, result.stdout, result.stderr)
    return result


def closed_boundaries(cesta, work, cc, cases=(
        'different_targets', 'open_into_closed', 'internal_scope', 'target_order', 'factory_targets')):
    fixtures = []
    for case in cases:
        directory = work / (case + '-' + cc)
        directory.mkdir()
        header = FRAGMENTS['Read']
        header += FRAGMENTS['CallableShape']
        header += FRAGMENTS['ApplyPrototype']
        if case == 'factory_targets':
            header += FRAGMENTS['FactoryPrototype']
        if case != 'internal_scope':
            header += FRAGMENTS['TargetPrototypes']
        (directory / 'reader.h').write_text(header)
        provider_targets = 'first second' if case == 'target_order' else 'private_read' if case == 'internal_scope' else 'first'
        caller_targets = 'second first' if case == 'target_order' else 'private_read' if case == 'internal_scope' else 'second'
        provider = (FRAGMENTS['PrivateTarget'] if case == 'internal_scope' else
                    FRAGMENTS['FirstTarget'])
        provider_contracts = (f'(callback Read (targets {provider_targets})) '
                              f'(function {provider_targets.split()[0]} (returns-borrow 0)) '
                              + ('' if case == 'factory_targets' else '(function apply (calls 0 Read))'))
        if case == 'target_order':
            provider += FRAGMENTS['SecondTarget']
            provider_contracts += ' (function second (returns-borrow 0))'
        record_contract = '(record Reader (field context (borrow read)) (field read (callback Read)))'
        if case == 'factory_targets':
            provider += FRAGMENTS['ProduceReader']
            provider_contracts += record_contract + ' (function produce (returns-record ((context) (borrow 0)) ((read) static)))'
        else:
            provider += FRAGMENTS['Apply']
        caller = (FRAGMENTS['PrivateTarget'] if case == 'internal_scope' else
                  '' if case == 'target_order' else FRAGMENTS['SecondTarget'])
        caller_contracts = ('(callback Read (field CallableShape read) (returns-borrow 0))' if case == 'open_into_closed' else
                            f'(callback Read (targets {caller_targets}))')
        if case == 'target_order':
            caller_contracts += (' (foreign first (returns-borrow 0) (obligation "Borrows its input."))'
                                 ' (foreign second (returns-borrow 0) (obligation "Borrows its input."))')
        else:
            caller_contracts += f' (function {caller_targets} (returns-borrow 0))'
        if case == 'factory_targets':
            caller_contracts += record_contract + FRAGMENTS['ForeignFactory']
        else:
            caller_contracts += ' (foreign apply (calls 0 Read) (obligation "The provider meets this callable interface."))'
        selected = 'private_read' if case == 'internal_scope' else 'second'
        caller += (FRAGMENTS['UseFactory']
                   if case == 'factory_targets' else
                   FRAGMENTS['UseTarget'].replace('{selected}', selected))
        records, plans = [], []
        for stem, body, contracts in (('provider', provider, provider_contracts), ('consumer', caller, caller_contracts)):
            source = directory / (stem + '.cesta')
            source.write_text(unit(body, contracts))
            plan, record = directory / (stem + '.plan'), directory / (stem + '.contracts')
            run([cesta, 'export-c', '--cc', cc, '--plan', plan, '-o', directory / (stem + '.c'),
                 source, '--', '-std=c11', '-I' + str(directory)])
            run([cesta, 'cc', '--cc', cc, '--contracts', record, '-std=c11', '-I' + str(directory),
                 '-c', source, '-o', directory / (stem + '.o')])
            records.append(record)
            plans.append(plan)
        accepted = case == 'target_order'
        linked = run([cesta, 'link-check', *records], accepted=accepted)
        if accepted:
            binary = directory / 'app'
            run([cc, directory / 'provider.o', directory / 'consumer.o', '-o', binary])
            run([binary])
            legacy = []
            for record in records:
                document, = parse(record.read_bytes())
                for entry in document[2][4:]:
                    if entry[0] == 'define' and entry[3] != 'external':
                        continue
                    for group in section(section(entry, 'contract'), 'callbacks')[1:]:
                        del group[2]
                old = record.with_name('legacy-' + record.name)
                old.write_text(dump(document) + '\n')
                legacy.append(old)
            run([cesta, 'link-check', *legacy], accepted=False)
        else:
            assert 'callback contract' in linked.stderr
        if case == 'internal_scope':
            # Even equal source identities do not merge separate unit scopes.
            for record in records:
                document, = parse(record.read_bytes())
                old = document[2][1]
                # Use Text atoms so only the source identity changes.
                from oracles.pro_compact_cesta import Text
                def identity(node):
                    if isinstance(node, list):
                        return [identity(child) for child in node]
                    return Text(b'same-source.cesta') if node == old else node
                record.write_text(dump(identity(document)) + '\n')
            assert 'internal target crosses units' in run([cesta, 'link-check', *records], accepted=False).stderr
        fixtures.append((records, plans, directory, accepted))
    return fixtures


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cesta', type=Path, default=BINARY)
    parser.add_argument('--work', type=Path)
    parser.add_argument('--admit', action='store_true')
    parser.add_argument('--lean-root', type=Path, default=WORKSPACE / 'Mettapedia/lean/mettapedia')
    args = parser.parse_args()
    cesta = args.cesta.resolve()
    work = args.work.resolve() if args.work else Path(tempfile.mkdtemp(prefix='callback-interfaces-', dir=ROOT / 'build'))
    work.mkdir(parents=True, exist_ok=True)
    plans = []
    compositions = []
    boundary_compositions = []
    additional_plans = []
    executions = 0
    for cc in ('gcc', 'clang'):
        directory = work / cc
        directory.mkdir()
        (directory / 'reader.h').write_text(HEADER)
        (directory / 'provider.cesta').write_text(unit(PROVIDER, CONTRACTS))
        interface = directory / 'reader.h.ownership'
        command = [cesta, 'export-interface', '--cc', cc, '-o', interface, directory / 'reader.h',
                   directory / 'provider.cesta', '--', '-std=c11', '-I' + str(directory)]
        run(command)
        first = interface.read_bytes()
        assert b'(callback ReadInterface (field Reader read)' in first
        assert b'@callback/' not in first, 'an internal interface name leaked into the C header contract'
        run(command)
        assert interface.read_bytes() == first
        (directory / 'consumer.cesta').write_text(unit(CONSUMER))
        records = []
        for stem in ('provider', 'consumer'):
            source = directory / (stem + '.cesta')
            plan, record = directory / (stem + '.plan'), directory / (stem + '.contracts')
            run([cesta, 'export-c', '--cc', cc, '--plan', plan, '-o', directory / (stem + '.c'),
                 source, '--', '-std=c11', '-I' + str(directory)])
            document, = parse(plan.read_bytes())
            assert document[1].data == b'cesta-ownership/7'
            assert any(item[0] == 'callback-interfaces' for item in document[2:])
            plans.append(plan)
            run([cesta, 'cc', '--cc', cc, '--contracts', record, '-std=c11', '-O2', '-I' + str(directory),
                 '-c', source, '-o', directory / (stem + '.o')])
            records.append(record)
        linked = run([cesta, 'link-check', '--obligations', directory / 'app.obligations', *records])
        assert '1 cross-unit calls meet checked definitions' in linked.stderr
        obligations = (directory / 'app.obligations').read_text()
        assert '@callback/ReadInterface' in obligations and 'entry-supplied callback' in obligations
        consumer_plan = plans[-1].read_text()
        assert '(ReadInterface current)' in consumer_plan and 'callback-implementations' in consumer_plan
        consumer_document, = parse(plans[-1].read_bytes())
        bindings = next(item[1:] for item in consumer_document[2:] if item[0] == 'callback-implementations')
        assert all(binding[1] != '@callback/ReadInterface' for binding in bindings)
        compositions.append((records, plans[-2:], directory))
        for sanitized in (False, True):
            binary = directory / f'app-{sanitized}'
            run([cc, '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-I' + str(directory),
                 *(['-fsanitize=address,undefined', '-fno-pie', '-no-pie'] if sanitized else []),
                 directory / 'provider.c', directory / 'consumer.c', '-o', binary])
            run([binary])
            executions += 1

        # Pass the reference-bearing record across the actual unit boundary,
        # so the linker must compare its callback contract and real C layout.
        directory = work / ('record-' + cc)
        directory.mkdir()
        (directory / 'reader.h').write_text(HEADER + FRAGMENTS['InvokePrototype'])
        (directory / 'reader.h.ownership').write_text(
            '(cesta ownership-interface/1 ' + CONTRACTS + ' (function invoke_reader))\n')
        (directory / 'provider.cesta').write_text(unit(PROVIDER + FRAGMENTS['InvokeReader']))
        (directory / 'consumer.cesta').write_text(unit(FRAGMENTS['InvokeCaller']))
        records = []
        emitted = []
        for stem in ('provider', 'consumer'):
            source = directory / (stem + '.cesta')
            plan, record = directory / (stem + '.plan'), directory / (stem + '.contracts')
            run([cesta, 'export-c', '--cc', cc, '--plan', plan, '-o', directory / (stem + '.c'),
                 source, '--', '-std=c11', '-I' + str(directory)])
            run([cesta, 'cc', '--cc', cc, '--contracts', record, '-std=c11', '-O2',
                 '-I' + str(directory), '-c', source, '-o', directory / (stem + '.o')])
            records.append(record)
            emitted.append(plan)
        linked = run([cesta, 'link-check', *records])
        assert '2 cross-unit calls meet checked definitions' in linked.stderr
        compositions.append((records, emitted, directory))
        plans.extend(emitted)
        binary = directory / 'app'
        run([cc, '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-I' + str(directory),
             directory / 'provider.c', directory / 'consumer.c', '-o', binary])
        run([binary])
        executions += 1
        for mutation in ('callback', 'layout'):
            document, = parse(records[0].read_bytes())
            definition = next(entry for entry in document[2][4:]
                              if entry[0] == 'define' and entry[1] == 'invoke_reader')
            contract = section(definition, 'contract')
            if mutation == 'callback':
                group = section(contract, 'callbacks')[1]
                section(group, 'signature')[3][-1] = 'nonnull'
            else:
                section(contract, 'records')[1][2] = '24'
            changed = directory / (mutation + '.contracts')
            changed.write_text(dump(document) + '\n')
            refused = run([cesta, 'link-check', changed, records[1]], accepted=False)
            assert ('callback contract' if mutation == 'callback' else 'record layout') in refused.stderr

    negative = {
        'wrong_origin': (CONTRACTS.replace('(function current (returns-borrow 0))',
                                          '(function current (returns-static))'),
                         FRAGMENTS['OtherOrigin'] + CONSUMER),
        'nullable_result_into_nonnull': (CONTRACTS.replace('(returns-borrow 0 nullable)', '(returns-borrow 0)')
                                         .replace('(function current (returns-borrow 0))',
                                                  '(function current (returns-borrow 0 nullable))'),
                                         FRAGMENTS['NullableImplementation'] + CONSUMER),
        'stronger_argument_requirement': (CONTRACTS.replace('(field Reader read)', '(field Reader read) (nullable 0)'),
                                           PROVIDER + CONSUMER),
        'raw_pointer_provenance': (CONTRACTS,
                                  PROVIDER + FRAGMENTS['RawPointer']),
        'unknown_member': (CONTRACTS.replace('(field Reader read)', '(field Reader missing)'), PROVIDER),
        'missing_result_lifetime': (CONTRACTS.replace(' (returns-borrow 0 nullable)', ''), PROVIDER),
        'open_into_closed_whitelist': (CONTRACTS + FRAGMENTS['ClosedWhitelist'],
            PROVIDER + FRAGMENTS['ClosedProgram']),
        'unchecked_implementation': (CONTRACTS + FRAGMENTS['UncheckedRule'],
            PROVIDER + FRAGMENTS['UncheckedProgram']),
        'stack_context_escape': (CONTRACTS + FRAGMENTS['EscapeRule'],
            PROVIDER + FRAGMENTS['Escape']),
        'context_mutated_while_borrowed': (CONTRACTS,
            PROVIDER + FRAGMENTS['BorrowedMutation']),
        'nullable_field_unguarded': (CONTRACTS.replace('(field read (callback ReadInterface))',
                                                       '(field read (callback ReadInterface nullable))'),
                                    PROVIDER + CONSUMER),
    }
    for name, (contracts, body) in negative.items():
        directory = work / name
        directory.mkdir()
        (directory / 'reader.h').write_text(HEADER)
        source = directory / 'unit.cesta'
        source.write_text(unit(body, contracts))
        for cc in ('gcc', 'clang'):
            result = run([cesta, 'cc', '--cc', cc, '-std=c11', '-I' + str(directory),
                          '-fsyntax-only', source], accepted=False)
            assert 'ownership' in result.stderr

    for cc in ('gcc', 'clang'):
        directory = work / ('retained-' + cc)
        directory.mkdir()
        (directory / 'reader.h').write_text(HEADER)
        source = directory / 'unit.cesta'
        source.write_text(unit(FRAGMENTS['Saver'], FRAGMENTS['SaveContract']))
        plan, exported, binary = directory / 'unit.plan', directory / 'unit.c', directory / 'app'
        run([cesta, 'export-c', '--cc', cc, '--plan', plan, '-o', exported,
             source, '--', '-std=c11', '-I' + str(directory)])
        additional_plans.append(plan)
        run([cc, '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-I' + str(directory),
             exported, '-o', binary])
        run([binary])
        executions += 1

        directory = work / ('nullable-' + cc)
        directory.mkdir()
        (directory / 'reader.h').write_text(HEADER)
        source = directory / 'unit.cesta'
        contracts = CONTRACTS.replace('(field read (callback ReadInterface))',
                                      '(field read (callback ReadInterface nullable))')
        body = PROVIDER + FRAGMENTS['NullableClient']
        source.write_text(unit(body, contracts))
        plan = directory / 'unit.plan'
        exported = directory / 'unit.c'
        run([cesta, 'export-c', '--cc', cc, '--plan', plan, '-o', exported,
             source, '--', '-std=c11', '-I' + str(directory)])
        additional_plans.append(plan)
        binary = directory / 'app'
        run([cc, '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-I' + str(directory),
             exported, '-o', binary])
        run([binary])
        executions += 1

        # An indirect closed-interface call may reach every listed target.
        # They must all be visible at the program's link boundary.
        directory = work / ('closed-link-' + cc)
        directory.mkdir()
        (directory / 'reader.h').write_text(HEADER)
        contracts = FRAGMENTS['ClosedLinkContract']
        source = directory / 'unit.cesta'
        source.write_text(unit(FRAGMENTS['ClosedLinkProgram'], contracts))
        record = directory / 'unit.contracts'
        run([cesta, 'cc', '--cc', cc, '--contracts', record, '-std=c11', '-I' + str(directory),
             '-fsyntax-only', source])
        document, = parse(record.read_bytes())
        assert {str(entry[1]) for entry in document[2][4:] if entry[0] == 'assume'} == {'current', 'other'}
        boundary_compositions.extend(closed_boundaries(cesta, work, cc))

    if args.admit:
        from ownership_composition import qualify
        from ownership_admission import admit_record
        for records, emitted, directory in compositions:
            qualify(records, emitted, directory / 'composition', args.lean_root.resolve())
        for plan in additional_plans:
            record, = parse(plan.read_bytes())
            admit_record(record, plan.with_suffix('.lean'), args.lean_root.resolve())
        for records, emitted, directory, accepted in boundary_compositions:
            qualify(records, emitted, directory / 'composition', args.lean_root.resolve(), accepted=accepted)
    print(f'callback interfaces: {executions} GCC/Clang/sanitizer executions, {len(plans)+len(additional_plans)} actual plans, '
          f'{len(negative)} source refusals; inferred C prototypes, shared export fixpoint, '
          'nonnull result refinement, explicit dynamic obligations' + ('; kernel-admitted plans' if args.admit else ''), flush=True)
    print(f'callback boundaries: {2*len(boundary_compositions)} additional actual plans; '
          'reordered external target sets accepted; different sets, '
          'open-to-closed and distinct internal scopes refused in both compilers' +
          ('; actual body plans and positive/negative compositions kernel-checked' if args.admit else ''), flush=True)
    if not args.work:
        shutil.rmtree(work)


if __name__ == '__main__':
    main()
