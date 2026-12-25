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


def last_statement(data):
    """Where the proof stream's last statement begins."""
    at = last = word(data, 24)
    while data[at]:
        width = (0, 1, 2, 4)[data[at] >> 6]
        last = at
        at += int.from_bytes(data[at + 1:at + 1 + width], 'little')
    return last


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


def check(binary, folder):
    env = dict(os.environ, PATH='')
    for key in ('CETTA_CHECK', 'CETTA_CHECK_REPORT'):
        env.pop(key, None)
    command = [binary, '--lang', 'mm0']
    data, spec = case_mp()
    start = word(data, 24)
    path = folder / 'example.mm0'
    path.write_text(spec)

    def run(body, code, *options):
        p = subprocess.run([*command, *options, '-', path], input=body, env=env, capture_output=True)
        if p.returncode != code or (not code) != bool(p.stdout):
            raise AssertionError((options, code, p.returncode, p.stdout, p.stderr))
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
    refusal = run(wrong, 1)
    if f'statement at {last_statement(wrong)} '.encode() not in refusal:
        raise AssertionError(('error position', refusal))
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
            raise AssertionError((options, code, p.returncode, p.stdout, p.stderr))
        return p.stdout if not code else p.stderr

    # Semicolons within math and comments are data. Long comments force
    # the current statement's storage to grow after installing a notation.
    for symbol in (';', '--', '⇒'):
        source = spec.replace('->', symbol).replace('term z:', '-- $; ' + 'x'*65536 + '\nterm z:')
        body = (source + '-- $;').encode()
        if statement(body, 0) != want:
            raise AssertionError('notation changed the theory')
    # A refused statement is named by its own line, also at the end of the text.
    full = spec.encode().rstrip()
    final = full.count(b'\n') + 1
    second_sort = full[:full.index(b'sort set;')].count(b'\n') + 1
    for bad, line in ((full[:-1], final), (full + b' theorem', final), (full + b'\n-- \x00', final + 1),
                      (full + b'\n-- \xc2', final + 1), (full + b'\n \n-- $; \t', final + 2),
                      (full.replace(b'sort set;', b'sort wff;'), second_sort)):
        refusal = statement(bad, 1)
        if f'.mm0 line {line} '.encode() not in refusal:
            raise AssertionError(('statement position', line, refusal))
    path.write_text(BASE_SPEC)
    indexed = Theory().m.build(index=True)
    if run(indexed, 0) != run(Theory().m.build(), 0):
        raise AssertionError('source index changed verification')
    print('PASS MM0 stream')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        check(Path(sys.argv[1]).resolve(strict=True), Path(work))
