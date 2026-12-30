"""Independent positive and separating natural equations for the portable proof reader."""
import json
from pathlib import Path


def rec_lit(index=2**64 + 6):
    """The exported 4.38.0-rc1 theorem, then one changed index on each side.

    Retain the OfNat instances, class methods and transparent rfl definition.
    Each mutation copies the application path to the numeral. The original
    theorem and proof share their recursor application until that change.
    """
    if type(index) is not int or index < 0:
        raise ValueError('the index must be a nonnegative integer')
    if index == 6:
        raise ValueError('the changed index must differ from the original index of six')
    raw = (Path(__file__).parent / 'data' / 'rec_lit.ndjson').read_bytes()
    yield 'recLit', raw, ''
    rows = list(map(json.loads, raw.splitlines()))
    apps = {row['ie']: row['app'] for row in rows if 'app' in row}
    thm = rows[-1]['thm']
    goal, proof = apps[thm['type']], apps[thm['value']]
    left = apps[goal['fn']]
    if proof['arg'] != left['arg']:
        raise ValueError('expected reflexivity at the shared left endpoint')
    call = apps[left['arg']]
    wrapped = apps[call['arg']]
    digit, instance = apps[wrapped['fn']], apps[wrapped['arg']]
    if digit['arg'] != instance['arg']:
        raise ValueError('the index and its instance must use the same literal')
    first = max(row['ie'] for row in rows if 'ie' in row) + 1
    prefix = raw[:raw.rindex(b'\n', 0, -1) + 1]

    for role in ('Witness', 'Statement'):
        changes = [{'ie': first, 'natVal': str(index)}]

        def app(fn, arg):
            i = first + len(changes)
            changes.append({'ie': i, 'app': {'fn': fn, 'arg': arg}})
            return i

        number = app(app(digit['fn'], first), app(instance['fn'], first))
        changed_call = app(call['fn'], number)
        if role == 'Witness':
            changed = dict(thm, value=app(proof['fn'], changed_call))
        else:
            changed = dict(thm, type=app(app(left['fn'], changed_call), goal['arg']))
        changes.append({'thm': changed})
        suffix = ''.join(json.dumps(row, sort_keys=True, separators=(',', ':')) + '\n' for row in changes)
        yield f'recLit {role}', prefix + suffix.encode(), role


def wrapped_products():
    """Natural statements using methods, numeral instances and an alias for reflexivity."""
    import inductive_blocks as b

    def rec(base, step, k):
        return b.call(b.const('Nat.rec', b.ONE), b.fun(b.NAT, body=lambda _: b.NAT),
                      base, b.fun(b.NAT, b.NAT, body=step), k)

    for label, role in (('witness', 'Witness'), ('statement', 'Statement'),
                        ('other method', ''), ('other addition', ''), ('index instance', ''),
                        ('target instance', ''), ('swapped arguments', ''), ('another point', ''),
                        ('equal products', ''), ('zero products', ''), ('equal bound', ''),
                        ('unknown right side', 'Other')):
        d = b.Library().need('Nat', 'Eq')
        binary = b.arrow(b.NAT, b.NAT, b.NAT)
        add = b.fun(b.NAT, b.NAT, body=lambda a, k:
                    b.numeral(1) if label == 'other addition' else
                    rec(a, lambda _, x: b.call(b.const('Nat.succ'), x), k))
        d.define('Nat.add', binary, add)
        d.define('Nat.mul', binary, b.fun(b.NAT, b.NAT, body=lambda a, k:
                 rec(b.const('Nat.zero'), lambda _, p: b.call(b.const('Nat.add'), p, a), k)))
        d.family('Method', b.TYPE, [('mk', [binary])])
        d.family('Digit', b.TYPE, [('mk', [b.NAT])])
        method = b.const('Method')
        digit = b.const('Digit')
        operation = b.fun(b.NAT, b.NAT, body=lambda _, y: y) if label == 'other method' else b.const('Nat.mul')
        d.define('instance', method, b.call(b.const('Method.mk'), operation))
        d.define('apply', b.arrow(method, binary), b.fun(method, body=lambda x: b.project('Method', 0, x)))
        d.define('number', b.arrow(b.TYPE, b.NAT, digit, b.NAT),
                 b.fun(b.TYPE, b.NAT, digit, body=lambda _a, _n, x: b.project('Digit', 0, x)))
        u = b.param('u')
        args = (b.sort(u), lambda a: a)
        if label == 'another point':
            # The argument can be large while this alias proves reflexivity at six.
            six = b.numeral(6)
            d.define('diagonal', b.arrow(b.TYPE, b.NAT, b.call(b.const('Eq', b.ONE), b.NAT, six, six)),
                     b.fun(b.TYPE, b.NAT, body=lambda _a, _x: b.call(b.const('Eq.refl', b.ONE), b.NAT, six)), ('u',))
        else:
            d.define('diagonal', b.every(*args, body=lambda a, x: b.call(b.const('Eq', u), a, x, x)),
                     b.fun(*args, body=lambda a, x: b.call(b.const('Eq.refl', u), a, x)), ('u',))

        def wrap(written, actual):
            inst = b.call(b.const('Digit.mk'), b.numeral(actual))
            return b.call(b.const('number'), b.NAT, b.numeral(written), inst)

        def step(i, p):
            factor = b.call(b.const('Nat.succ'), i)
            operands = (p, factor) if label == 'swapped arguments' else (factor, p)
            return b.call(b.const('apply'), b.const('instance'), *operands)

        def f(written, n):
            return rec(wrap(1, 1), step, wrap(written, n))

        result = 1 if label in ('other method', 'other addition') else 6
        lhs = f(7, 7) if role == 'Statement' else f(3, 3)
        rhs = wrap(1 if label == 'target instance' else result, result)
        point = f(3, 3) if role == 'Statement' else f(7, 3 if label == 'index instance' else 7)
        if label in ('target instance', 'swapped arguments'):
            point = b.numeral(result)
        def product(k, n):
            return rec(b.numeral(n), lambda _, p: b.call(b.const('Nat.mul'), b.numeral(k), p), b.numeral(1))

        if label == 'equal products':
            lhs, rhs = product(2, 3), product(3, 2)
            point = lhs
        if label == 'zero products':
            lhs, rhs = product(2, 0), product(3, 0)
            point = rhs
        if label == 'equal bound':
            lhs, rhs = product(2, 2), product(4, 1)
            point = lhs
        if label == 'unknown right side':
            d.axiom('target', b.NAT)
            lhs, rhs, point = product(7, 4), b.const('target'), b.numeral(3)
        d.theorem('example', b.call(b.const('Eq', b.ONE), b.NAT, lhs, rhs),
                  b.call(b.const('diagonal', b.ONE), b.NAT, point))
        yield label, d.encode(), role
