"""Exercise both input streams, an indexed proof and a late table."""
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_mmb import BASE_SPEC, Theory, case_mp, case_mp_order


def word(data, i):
    return struct.unpack_from('<I', data, i)[0]


def late_descriptor(data):
    """A theorem's argument table and template may follow the proof."""
    out = bytearray(data)
    ptr = word(data, 20) + (word(data, 12) - 1) * 8 + 4
    out.extend(bytes(-len(out) % 8))
    struct.pack_into('<I', out, ptr, len(out))
    out.extend(data[word(data, ptr):word(data, 24)])
    out.extend(bytes(5))
    return bytes(out)


def early_refusal(command, env, prefix):
    """A bad statement must fail without seeing the rest of the document."""
    with subprocess.Popen(command, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as p:
        try:
            p.stdin.write(prefix)
            p.stdin.flush()
            p.wait(timeout=15)
            err = p.stderr.read()
            if p.returncode != 1 or b'mm0:refused' not in err or p.stdout.read():
                raise AssertionError((command, p.returncode, err))
        finally:
            if p.poll() is None:
                p.kill()
                p.wait()


def check(binary, engine, folder):
    env = dict(os.environ, PATH='')
    for key in ('CETTA_CHECK', 'CETTA_CHECK_REPORT'):
        env.pop(key, None)
    command = [binary, '--lang', 'mm0', '--engine', engine]
    data, spec = case_mp()
    start = word(data, 24)
    path = folder / 'example.mm0'
    path.write_text(spec)

    def run(body, code, *options):
        p = subprocess.run([*command, *options, '-', path], input=body, env=env, capture_output=True)
        if p.returncode != code or (not code) != bool(p.stdout):
            raise AssertionError((engine, options, code, p.returncode, p.stdout, p.stderr))
        return p.stdout if not code else p.stderr

    want = run(data, 0)
    later = late_descriptor(data)
    if run(later, 0) != want or run(later, 0, '--count-only') != b'6\n':
        raise AssertionError('late descriptor changed the theory')
    if b'mm0:resource' not in run(data, 4, '--steps', '2'):
        raise AssertionError('budget exhaustion was hidden')
    # Header, argument arrays, unification templates, statement, body and padding.
    for end in (0, 39, 40, start - 1, start, start + 1, start + 5, len(data) - 6, len(data) - 1):
        run(data[:end], 1)
    run(data[:start + 1] + bytes([255]) * 4, 1)
    wrong, _ = case_mp_order()
    streaming = run(wrong, 1)
    other = 'native' if engine != 'native' else 'derived'
    paired = run(wrong, 1, '--check', f'kernel.mm0=checked:{engine}+{other}')
    if streaming != paired or b'MMB offset' not in streaming:
        raise AssertionError(('error position', streaming, paired))
    # Keep the pipe open. The first sort disagrees with the specification.
    changed = bytearray(data[:start + 10])
    changed[40] = 0
    early_refusal([*command, '-', path], env, changed)
    mmb = folder / 'example.mmb'
    mmb.write_bytes(data)
    early_refusal([*command, mmb, '-'], env, b'-- ; $\nsort wff;')

    def statement(body, code, *options):
        p = subprocess.run([*command, *options, mmb, '-'], input=body, env=env, capture_output=True)
        if p.returncode != code or (not code) != bool(p.stdout):
            raise AssertionError((engine, options, code, p.returncode, p.stdout, p.stderr))
        return p.stdout if not code else p.stderr

    # Semicolons within math and comments are data. Long comments force
    # the current statement's storage to grow after installing a notation.
    for symbol in (';', '--', '⇒'):
        source = spec.replace('->', symbol).replace('term z:', '-- $; ' + 'x'*65536 + '\nterm z:')
        body = (source + '-- $;').encode()
        if statement(body, 0) != want:
            raise AssertionError('notation changed the theory')
    full = spec.encode().rstrip()
    for bad in (full[:-1], full + b' theorem', full + b'\n-- \x00', full+b'\n-- \xc2',
                full + b'\n \n-- $; \t', full.replace(b'sort set;', b'sort wff;')):
        refusal = statement(bad, 1)
        other_refusal = statement(bad, 1, '--check', f'kernel.mm0=checked:{engine}+{other}')
        if refusal != other_refusal or b'.mm0 line' not in refusal:
            raise AssertionError(('statement position', refusal, other_refusal))
    path.write_text(BASE_SPEC)
    indexed = Theory().m.build(index=True)
    if run(indexed, 0) != run(Theory().m.build(), 0):
        raise AssertionError('source index changed verification')
    print('PASS MM0 stream', engine)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        for selected in ('native', 'metta', 'derived'):
            check(Path(sys.argv[1]).resolve(strict=True), selected, Path(work))
