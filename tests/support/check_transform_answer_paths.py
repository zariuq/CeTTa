"""Random transforms whose lets read and write, against a model of what each result rests on.

usage: check_transform_answer_paths.py ENGINE petta|he FIRST COUNT PERFILE OUT

A let is a search. The model runs it in the dialect's order, on states and spaces
of its own, on the transform's own space, and on facts and rewrites in the
program's space, and notes for each result what its path read and wrote. A result
can be used if no one but its own path has changed since then what it read:
  - a state's value, unless the path replaced that value or had left it there,
  - the one atom that the path chose in a match, get-atoms, or nested transform,
    until the path removes that occurrence itself,
  - every atom that a pattern can meet, where results are gathered or an
    earlier failed alternative of once / case Empty had read or written,
  - in PeTTa, what earlier alternatives read and wrote while a cut that could
    drop the current alternative was still to come,
  - the rewrites and declarations of the program, for a let that has not done
    anything by then (a committed transaction writing only facts to the program's
    space is not a change),
  - what cached functions remember, whenever one was called: a rewrite added to
    any space makes them forget, even in a failed transaction.
That holds for an atom that the path has put there itself, too. An atom that the
match has read stays read when the match takes it away itself. A memoized or
tabled function keeps the result it has given across changes of facts and states.
Within a let of PeTTa, each asked branch of hyperpose runs to its end with its
own empty scope of named states before handing on its first result; the next
branch starts only when another result is asked for.

The path goes on from one let to the next, and for each stored atom that the
transform meets in between it is another one. A let whose reads no longer hold is
evaluated again, if it had done nothing by then. It may only look now, and has to
give the same result. One that has written, or asked for a change that there was
nothing to make, has happened. The matches fire in the order they were found; a
transform that begins with stored atoms is done with one before it takes up the
next, and what it takes and reads has to be there often enough.

PeTTa searches depth first. HE collects the results of an expression before it
goes on with them.

With CETTA_TRANSACTION_STEPS=1 in the environment the engine runs each firing as a
step beside others. A function that is first asked in a step remembers nothing of
its own there, so its results rest on the facts themselves: then the engine may say
what the model says of a function that is asked anew each time, or less.
"""
import itertools
import os
import random
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

petta = True
steps = 'CETTA_TRANSACTION_STEPS' in os.environ
rests_on_all = ()                  # HE: the onces that rest on all that was asked in them
asked_anew = False                 # PeTTa: a cached function is one like the others
BOXES = 'stpr'                     # two spaces, the program's own, and the transform's own
DATA_BOXES = 'str'                 # spaces whose get-atoms hold only rule data / added equations


# ── Premises ────────────────────────────────────────────────────────────────

def primary_head(b):
    return 'job' if b == 'r' else 'item'


def generate(seed):
    r = random.Random(seed)
    fresh = iter(range(1000))
    eq_fresh = iter(range(1000))
    functions = []
    cached_fns = []                # (kind, box_or_state, mode, warm) for PeTTa memoize / tabled

    if petta:
        for kind in ('memo', 'tabled'):
            if r.random() < .45:
                src_kind = r.choice(('count', 'match', 'state'))
                if src_kind == 'state':
                    src = ('state', r.choice('ab'))
                else:
                    src = (src_kind, r.choice(BOXES))
                cached_fns.append((kind, src, r.random() < .55))

    def value(scope):
        return ('var', r.choice(scope)) if scope and r.random() < .6 else ('num', r.randint(1, 3))

    def make_write(scope, bound_states, prefer_box=None):
        """A small effectful expression for transaction bodies and trailing-write branches."""
        choices = ['add', 'rem']
        if petta:
            choices += ['take1', 'add_eq']
        if bound_states:
            choices += ['set', 'tick']
        elif petta:
            choices.append('set')
        if prefer_box is not None:
            choices = ['add', 'rem'] + (['take1', 'add_eq'] if petta and prefer_box in DATA_BOXES else (['add_eq'] if petta else []))
        act = r.choice(choices)
        if act == 'set':
            return ('set', r.choice('ab'), value(scope), ('num', 1), r.random())
        if act == 'tick':
            return ('tick', r.choice(bound_states))
        if act == 'take1':
            b = prefer_box if prefer_box is not None and prefer_box in DATA_BOXES else r.choice(DATA_BOXES)
            return ('take1', b, r.choice(('primary', 'primary', 'mark')), value(scope), ('num', 1), r.random())
        if act == 'add_eq':
            b = prefer_box if prefer_box is not None else r.choice(BOXES)
            return ('add_eq', b, next(eq_fresh), value(scope), ('num', 1), r.random())
        b = prefer_box if prefer_box is not None else r.choice(BOXES)
        return (act, b, r.choice(('primary', 'primary', 'mark')), value(scope), ('num', 1), r.random())

    # Inside a PeTTa hyperpose branch, named states start empty (branch-local);
    # only states initialized by set inside that branch are in bound_states.
    rep_idx = None

    def get_rep_fn():
        nonlocal rep_idx
        if rep_idx is None:
            rep_idx = len(functions)
            functions.append(([], [('num', 1), ('call', rep_idx)]))
        return rep_idx

    def make_read(bs):
        if bs and r.random() < .45:
            return ('get', r.choice(bs))
        if r.random() < .45:
            return ('atoms', r.choice(DATA_BOXES))
        x = f'$x{next(fresh)}'
        return ('match', r.choice(BOXES), ('var', x), ('var', x), True)

    def make_infallible_read(bs):
        if bs and r.random() < .5:
            return ('get', r.choice(bs))
        return ('atoms', r.choice(DATA_BOXES))

    def make_cut_fn(d, bs, ih, ic, shape=None):
        """Build a 0-ary PeTTa function exercising one of the cut shapes."""
        shapes = ['guard_eq', 'find_first', 'cut_then_enum', 'branch_not_taken',
                  'two_cuts', 'caller_cut', 'write_fail_cut']
        if bs and not ic and not ih:
            shapes.append('repeat_cut')
        if shape is None:
            shape = r.choice(shapes)
        d1 = max(0, d - 1)

        if shape == 'guard_eq':
            idx = len(functions)
            functions.append(None)
            if r.random() < .35:
                b = r.choice(BOXES)
                x = f'$x{next(fresh)}'
                eq1 = ('match', b, ('var', x),
                       ('if', ('var', x), r.randint(1, 3), ('cut', ('var', x)), ('empty',), r.random()), True)
            else:
                eq1 = ('test', make_read(bs), r.randint(0, 3),
                       ('cut', ('num', r.randint(1, 3))), ('empty',), r.random())
            eq2 = code(d1, [], bs, ih, ic) if r.random() < .5 else ('num', r.randint(1, 3))
            functions[idx] = [], [eq1, eq2]
            return idx

        if shape == 'find_first':
            idx = len(functions)
            functions.append(None)
            b = r.choice(BOXES)
            x = f'$x{next(fresh)}'
            target = r.randint(1, 3)
            keep_others = r.random() < .5
            else_arm = ('var', x) if keep_others else ('empty',)
            inner = ('if', ('var', x), target, ('cut', ('var', x)), else_arm, r.random())
            if r.random() < .45:
                u = f'$x{next(fresh)}'
                pre = ('tick', r.choice(bs)) if bs and r.random() < .45 else make_infallible_read(bs)
                body = ('let', u, pre, inner, r.random())
            else:
                body = inner
            eq1 = ('match', b, ('var', x), body, True)
            bodies = [eq1, ('num', r.randint(1, 3))] if r.random() < .55 else [eq1]
            functions[idx] = [], bodies
            return idx

        if shape == 'cut_then_enum':
            idx = len(functions)
            functions.append(None)
            if r.random() < .55:
                b = r.choice(BOXES)
                x = f'$x{next(fresh)}'
                if bs and r.random() < .55:
                    mbody = ('tick', r.choice(bs))
                else:
                    mbody = ('plus', ('var', x), 1)
                enum_e = ('match', b, ('var', x), mbody, True)
            else:
                enum_e = ('sup', [make_write([], bs) if r.random() < .5 else ('num', r.randint(1, 3))
                                  for _ in range(r.randint(2, 3))])
            functions[idx] = [], [('cut', enum_e), ('num', r.randint(1, 3))]
            return idx

        if shape == 'branch_not_taken':
            idx = len(functions)
            functions.append(None)
            cond_e = make_read(bs)
            y = f'$x{next(fresh)}'
            else_read = make_read(bs)
            else_ret = ('var', y) if r.random() < .4 else ('empty',)
            else_e = ('let', y, else_read, else_ret, r.random())
            eq1 = ('test', cond_e, r.randint(0, 3), ('cut', ('num', r.randint(1, 3))), else_e, r.random())
            eq2 = ('num', r.randint(1, 3))
            functions[idx] = [], [eq1, eq2]
            return idx

        if shape == 'two_cuts':
            idx = len(functions)
            functions.append(None)
            if r.random() < .55:
                x = f'$x{next(fresh)}'
                c1 = ('test', make_read(bs), r.randint(0, 3), ('cut', ('num', 1)), ('num', 2), r.random())
                c2 = ('test', make_read(bs), r.randint(0, 3), ('cut', ('var', x)), ('empty',), r.random())
                eq1 = ('let', x, c1, c2, r.random())
            else:
                b = r.choice(BOXES)
                x = f'$x{next(fresh)}'
                c2 = ('test', make_read(bs), r.randint(0, 3), ('cut', ('var', x)), ('empty',), r.random())
                eq1 = ('cut', ('match', b, ('var', x), c2, True))
            functions[idx] = [], [eq1, ('num', r.randint(1, 3))]
            return idx

        if shape == 'caller_cut':
            g_idx = len(functions)
            functions.append(None)
            b = r.choice(BOXES)
            x = f'$x{next(fresh)}'
            if r.random() < .55:
                g_eq1 = ('match', b, ('var', x),
                         ('if', ('var', x), r.randint(1, 3), ('var', x), ('empty',), r.random()), True)
            else:
                g_eq1 = ('test', make_read(bs), r.randint(0, 3), ('num', 1), ('empty',), r.random())
            g_eq2 = ('get', r.choice(bs)) if bs and r.random() < .4 else ('num', r.randint(1, 3))
            functions[g_idx] = [], [g_eq1, g_eq2]
            idx = len(functions)
            functions.append(None)
            y = f'$x{next(fresh)}'
            if r.random() < .5:
                eq1 = ('let', y, ('call', g_idx), ('cut', ('var', y)), r.random())
            else:
                eq1 = ('let', y, ('call', g_idx),
                       ('if', ('var', y), r.randint(1, 3), ('cut', ('var', y)), ('empty',), r.random()), r.random())
            functions[idx] = [], [eq1, ('num', r.randint(1, 3))]
            return idx

        if shape == 'write_fail_cut':
            idx = len(functions)
            functions.append(None)
            b = r.choice(BOXES)
            x = f'$x{next(fresh)}'
            if r.random() < .35:
                y = f'$x{next(fresh)}'
                inner_w = ('let', y, make_write([], bs, prefer_box=b), ('empty',), 1.0)
                if bs:
                    inner_w = ('set', r.choice(bs), ('num', r.randint(1, 3)), inner_w, 1.0)
                eq1 = ('let', x, ('tx', inner_w), ('cut', ('var', x)), 1.0)
            else:
                w = make_write([], bs, prefer_box=b if r.random() < .5 else None)
                eq1 = ('let', x, w,
                       ('test', make_read(bs), r.randint(0, 3), ('cut', ('num', 1)), ('empty',), r.random()), r.random())
            if bs and r.random() < .5:
                eq2 = ('get', r.choice(bs))
            elif r.random() < .5:
                z = f'$x{next(fresh)}'
                eq2 = ('match', b, ('var', z), ('var', z), True)
            else:
                eq2 = ('num', r.randint(1, 3))
            bodies = [eq1, eq2]
            if r.random() < .5:
                z2 = f'$x{next(fresh)}'
                bodies.append(('let', z2, make_write([], bs, prefer_box=b if not bs else None), ('empty',), 1.0))
            functions[idx] = [], bodies
            return idx

        # shape == 'repeat_cut'
        rep = get_rep_fn()
        idx = len(functions)
        functions.append(None)
        st = r.choice(bs)
        other_bs = tuple(s for s in bs if s != st)
        read_e = make_infallible_read(other_bs or bs)
        k_lim = r.choice((2, 3))
        u, n, rv, sv = f'$x{next(fresh)}', f'$x{next(fresh)}', f'$x{next(fresh)}', f'$x{next(fresh)}'
        body = ('let', u, ('call', rep),
                ('let', n, ('tick', st),
                 ('let', rv, read_e,
                  ('let', sv, ('sum', ('var', n), ('var', rv), 1.0),
                   ('if_ge', ('var', sv), k_lim, ('cut', ('var', sv)), ('empty',)), 1.0), 1.0), 1.0), 1.0)
        functions[idx] = [], [body]
        return idx

    def code(depth, scope, bound_states=('a', 'b'), in_hyp=False, in_collapse=False, in_catch=False):
        if depth == 0:
            opts = [value(scope), value(scope)]
            if bound_states:
                opts.append(('get', r.choice(bound_states)))
            if petta and cached_fns:
                eligible = [i for i, (_, src, _) in enumerate(cached_fns)
                            if not (in_hyp and src[0] == 'state')]
                if eligible:
                    opts.append(('cached', r.choice(eligible), ('num', r.choice((1, 1, 2)))))
            return r.choice(opts)
        d = depth - 1
        kinds = {
            'value': 1, 'get': 1.5, 'set': 2.2, 'tick': 2.2, 'sup': 5, 'let': 4, 'empty': 1,
            'len': 1.5, 'once': 2.0, 'match': 3.5, 'conj': 1, 'rem': 2.2, 'add': 2, 'if': 1.5,
            'plus': 1.2, 'call': 1.2, 'hyp': 2.6, 'fold': 1, 'case': 1.5, 'test': 1.5,
            'sum': 1.2, 'apply': 1, 'atoms': 1, 'get_atom': 2.2, 'spread': .7,
            'tf': 2.8, 'fail_first': 1.8, 'alt_seq': 2.2,
        }
        if petta:
            kinds.update({
                'take1': 2.4,
                'tx': 3.0,
                'add_eq': 2.0,
                'cached': 2.5 if cached_fns else 0,
                'cut': 1.8,
                'cut_fn': 4.2,
                'cut_twice': 1.8,
                'cut_wrap': 3.2,
                'mutex': 1.4,
                'catch': 2.2,
                'lam': 1.4,
                'tf_let': 1.6,
                'raise': 1.4 if in_catch else 0,
            })
        if not bound_states:
            for k in ('get', 'tick', 'fail_first'):
                kinds.pop(k, None)
            if in_hyp and petta:
                for k in ('call', 'apply'):
                    kinds.pop(k, None)
        if petta and in_hyp and cached_fns:
            if not any(src[0] != 'state' for _, src, _ in cached_fns):
                kinds['cached'] = 0
        kinds = {k: w for k, w in kinds.items() if w > 0}
        kind = r.choices(*zip(*kinds.items()))[0]
        spelled = r.random()

        def code_(dep, sc, bs=bound_states, ih=in_hyp, ic=in_collapse, ica=in_catch):
            return code(dep, sc, bs, ih, ic, ica)

        if kind == 'value':
            return value(scope)
        if kind == 'get':
            return ('get', r.choice(bound_states))
        if kind == 'set':
            st = r.choice('ab')
            next_bs = tuple(sorted(set(bound_states) | {st}))
            return ('set', st, value(scope), code_(d, scope, next_bs), spelled)
        if kind == 'tick':
            return ('tick', r.choice(bound_states))
        if kind == 'sup':
            return ('sup', [code_(d, scope) for _ in range(r.randint(2, 3))])
        if kind == 'hyp':
            branch_bs = () if petta else bound_states
            node = ('hyp', [code_(d, scope, branch_bs, True) for _ in range(r.randint(2, 3))])
            return ('once', node) if petta and r.random() < .35 else node
        if kind == 'alt_seq':
            # Failed alternative before winner and/or a write by a later alternative after it.
            alts = []
            if r.random() < .55:
                alts.append(('let', f'$x{next(fresh)}', make_write(scope, bound_states), ('empty',), spelled))
            alts.append(code_(d, scope))
            if r.random() < .80 or len(alts) == 1:
                alts.append(('let', f'$x{next(fresh)}', make_write(scope, bound_states), ('empty',), spelled))
            return ('sup', alts)
        if kind == 'fail_first':
            # Matches a space, fails on copy 0 while mutating state, succeeds on copy 1+,
            # optionally followed by a sibling write on the same space.
            b = r.choice(DATA_BOXES)
            x = f'$x{next(fresh)}'
            st = r.choice(bound_states)
            fail_arm = ('set', st, ('num', r.randint(1, 3)), ('empty',), spelled)
            win_arm = code_(d, scope + [x])
            body = ('test', ('get', st), 0, fail_arm, win_arm, spelled)
            m = ('match', b, ('var', x), body, True)
            if r.random() < .55:
                w = ('let', f'$x{next(fresh)}', make_write(scope, bound_states, prefer_box=b), ('empty',), spelled)
                return ('sup', [m, w])
            return m
        if kind == 'let':
            x = f'$x{next(fresh)}'
            return ('let', x, code_(d, scope), code_(d, scope + [x]), spelled)
        if kind == 'empty':
            return ('empty',)
        if kind == 'fold' and petta:   # foldall takes a call; foldall catches errors per branch
            index = len(functions)
            functions.append(None)
            functions[index] = scope, [code_(d, scope, bound_states, in_hyp, in_collapse, False) for _ in range(r.randint(1, 2))]
            return ('fold', ('ask', index, scope))
        if kind in ('len', 'spread'):
            return (kind, code_(d, scope, bound_states, in_hyp, True if petta else in_collapse, in_catch))
        if kind in ('once', 'fold'):
            return (kind, code_(d, scope))
        if kind == 'case':
            return ('case', code_(d, scope), code_(d, scope), code_(d, scope), code_(d, scope))
        if kind == 'test':
            return ('test', code_(d, scope), r.randint(1, 3), code_(d, scope), code_(d, scope), spelled)
        if kind == 'sum':
            return ('sum', code_(d, scope), code_(d, scope), spelled)
        if kind == 'atoms':
            return ('atoms', r.choice(DATA_BOXES))
        if kind == 'get_atom':
            b = r.choice(DATA_BOXES)
            x = f'$x{next(fresh)}'
            ga = ('get_atom', b, x, code_(d, scope + [x]))
            if r.random() < .4:
                w = ('let', f'$x{next(fresh)}', make_write(scope, bound_states, prefer_box=b), ('empty',), spelled)
                return ('sup', [ga, w])
            return ga
        if kind == 'match':
            b = r.choice(BOXES)
            if r.random() < .25:
                return ('match', b, value(scope), code_(d, scope), False)
            x = f'$x{next(fresh)}'
            return ('match', b, ('var', x), code_(d, scope + [x]), True)
        if kind == 'conj':
            x, y = f'$x{next(fresh)}', f'$x{next(fresh)}'
            return ('conj', r.choice(BOXES), x, y, code_(d, scope + [x, y]))
        if kind in ('rem', 'add'):
            b = r.choice(BOXES)
            return (kind, b, r.choice(('primary', 'primary', 'mark')), value(scope), code_(d, scope), spelled)
        if kind == 'take1':
            b = r.choice(DATA_BOXES)
            slot = r.choice(('primary', 'primary', 'mark'))
            return ('take1', b, slot, value(scope), code_(d, scope), spelled)
        if kind == 'tf':
            b = r.choice(DATA_BOXES)
            mode = r.choice(('take', 'read'))
            use_once = r.choice((False, 'outer', 'inner')) if petta else r.choice((False, 'outer'))
            if r.random() < .4:
                node = ('tf', b, mode, value(scope), False, use_once)
            else:
                x = f'$x{next(fresh)}'
                node = ('tf', b, mode, ('var', x), True, use_once)
            if r.random() < .4:
                w = ('let', f'$x{next(fresh)}', make_write(scope, bound_states, prefer_box=b), ('empty',), spelled)
                return ('sup', [node, w])
            return node
        if kind == 'tx':
            roll = r.random()
            if roll < .35:
                # Read a space, then commit a transaction writing to that same space, optionally with a sibling write.
                b = r.choice(BOXES)
                x = f'$x{next(fresh)}'
                tx_w = ('tx', ('let', f'$x{next(fresh)}', make_write(scope + [x], bound_states, prefer_box=b), ('var', x), spelled))
                node = ('match', b, ('var', x), tx_w, True)
                if r.random() < .6:
                    w = ('let', f'$x{next(fresh)}', make_write(scope, bound_states, prefer_box=b), ('empty',), spelled)
                    return ('sup', [node, w])
                return node
            if roll < .70:
                # Rolled-back transaction around a write (often alongside a winning branch).
                b = r.choice(BOXES)
                rb = ('tx', ('let', f'$x{next(fresh)}', make_write(scope, bound_states, prefer_box=b), ('empty',), spelled))
                if r.random() < .6:
                    return ('sup', [code_(d, scope), rb])
                return rb
            return ('tx', code_(d, scope))
        if kind == 'add_eq':
            b = r.choice(BOXES)
            return ('add_eq', b, next(eq_fresh), value(scope), code_(d, scope), spelled)
        if kind == 'cached':
            eligible = [i for i, (_, src, _) in enumerate(cached_fns)
                        if not (in_hyp and src[0] == 'state')]
            idx = r.choice(eligible)
            arg = value(scope) if r.random() < .35 else ('num', r.choice((1, 1, 2)))
            return ('cached', idx, arg)
        if kind == 'if':
            return ('if', value(scope), r.randint(1, 3), code_(d, scope), code_(d, scope), spelled)
        if kind == 'plus':
            return ('plus', code_(d, scope), r.randint(1, 9))
        if kind == 'call':
            index = len(functions)
            functions.append(None)
            functions[index] = [], [code_(d, [], ('a', 'b'), False, in_collapse, in_catch) for _ in range(r.randint(1, 3))]
            return ('call', index)
        if kind == 'apply':
            index = len(functions)
            functions.append(None)
            x, y = f'$x{next(fresh)}', f'$x{next(fresh)}'
            functions[index] = [x, y], [code_(d, [x, y], ('a', 'b'), False, in_collapse, in_catch) for _ in range(r.randint(1, 2))]
            return ('apply', index, code_(d, scope), code_(d, scope))
        if kind == 'cut':
            return ('cut', code_(d, scope))
        if kind == 'cut_fn':
            idx = make_cut_fn(d, bound_states, in_hyp, in_collapse)
            node = ('call', idx)
            if r.random() < .45:
                w = ('let', f'$x{next(fresh)}', make_write(scope, bound_states), ('empty',), 1.0)
                return ('sup', [node, w])
            return node
        if kind == 'cut_twice':
            idx = make_cut_fn(d, bound_states, in_hyp, in_collapse)
            x, y = f'$x{next(fresh)}', f'$x{next(fresh)}'
            node = ('let', x, ('call', idx),
                    ('let', y, ('call', idx), ('sum', ('var', x), ('var', y), spelled), spelled), spelled)
            if r.random() < .4:
                w = ('let', f'$x{next(fresh)}', make_write(scope, bound_states), ('empty',), 1.0)
                return ('sup', [node, w])
            return node
        if kind == 'cut_wrap':
            wrap = r.choice(('once', 'len', 'fold', 'spread', 'tf_let', 'hyp', 'mutex', 'catch', 'lam'))
            if wrap in ('len', 'spread'):
                wrapped = (wrap, ('call', make_cut_fn(d, bound_states, in_hyp, True)))
            elif wrap in ('once', 'fold', 'mutex', 'catch'):
                wrapped = (wrap, ('call', make_cut_fn(d, bound_states, in_hyp, in_collapse)))
            elif wrap == 'tf_let':
                b = r.choice(DATA_BOXES)
                mode = r.choice(('read', 'take'))
                x = f'$x{next(fresh)}'
                wrapped = ('tf_let', b, mode, x, ('call', make_cut_fn(d, bound_states, in_hyp, in_collapse)))
            elif wrap == 'hyp':
                b1 = ('call', make_cut_fn(d, (), True, in_collapse))
                b2 = code_(d, scope, (), True, in_collapse)
                wrapped = ('hyp', [b1, b2])
            else:  # 'lam'
                p = f'$x{next(fresh)}'
                if r.random() < .5:
                    lbody = ('call', make_cut_fn(d, bound_states, in_hyp, in_collapse))
                else:
                    lbody = ('sup', [('cut', ('var', p)), ('num', r.randint(1, 3))])
                wrapped = ('lam', p, lbody, value(scope))
            if wrap in ('mutex', 'catch', 'lam', 'hyp', 'tf_let') and r.random() < .35:
                z = f'$x{next(fresh)}'
                outer = ('let', z, wrapped,
                         ('if', ('var', z), r.randint(1, 3), ('cut', ('var', z)), ('empty',), 1.0), 1.0)
                wrapped = ('sup', [outer, ('num', r.randint(1, 3))])
            if r.random() < .4:
                w = ('let', f'$x{next(fresh)}', make_write(scope, bound_states), ('empty',), 1.0)
                return ('sup', [wrapped, w])
            return wrapped
        if kind == 'mutex':
            return ('mutex', code_(d, scope))
        if kind == 'raise':
            return ('raise',)
        if kind == 'catch':
            roll = r.random()
            if roll < .55:
                sub = r.choice(('cond_raise', 'cut_before_raise', 'nocut_before_raise', 'callee_raise'))
                if sub == 'cond_raise':
                    alt1 = ('test', make_read(bound_states), r.randint(0, 3), ('raise',), ('empty',), 1.0)
                    alt2 = code_(d, scope, ica=True)
                    node = ('catch', ('sup', [alt1, alt2]))
                elif sub == 'cut_before_raise':
                    b = r.choice(BOXES)
                    x = f'$x{next(fresh)}'
                    alt1 = ('match', b, ('var', x), ('cut', ('var', x)), True)
                    node = ('catch', ('sup', [alt1, ('raise',)]))
                elif sub == 'nocut_before_raise':
                    b = r.choice(BOXES)
                    x = f'$x{next(fresh)}'
                    alt1 = ('match', b, ('var', x), ('var', x), True)
                    node = ('catch', ('sup', [alt1, ('raise',)]))
                else:  # 'callee_raise'
                    b_idx = len(functions)
                    functions.append(([], [
                        ('test', make_read(bound_states), r.randint(0, 3), ('raise',), ('empty',), 1.0),
                    ]))
                    node = ('catch', ('sup', [('call', b_idx), ('num', r.randint(1, 3))]))
            else:
                node = ('catch', code_(d, scope, ica=True))
            if r.random() < .4:
                w = ('let', f'$x{next(fresh)}', make_write(scope, bound_states), ('empty',), 1.0)
                return ('sup', [node, w])
            return node
        if kind == 'lam':
            p = f'$x{next(fresh)}'
            return ('lam', p, code_(d, scope + [p]), code_(d, scope))
        if kind == 'tf_let':
            b = r.choice(DATA_BOXES)
            mode = r.choice(('read', 'take'))
            x = f'$x{next(fresh)}'
            return ('tf_let', b, mode, x, code_(d, scope + [x]))

    kinds = ['let'] * r.choices((1, 2, 3), (6, 3, 1))[0]
    n_stored = r.choices((0, 1, 2), (3, 4, 3))[0]
    for _ in range(n_stored):
        kinds.insert(r.randint(0, len(kinds)), r.choice(('read', 'take')))
    rule = []
    scope = []
    shared_cut_idx = None
    shared_let_positions = ()
    if petta:
        let_positions = [i for i, kind in enumerate(kinds) if kind == 'let']
        if len(let_positions) >= 2 and r.random() < .2:
            shared_cut_idx = make_cut_fn(2, ('a', 'b'), False, False)
            shared_let_positions = tuple(let_positions[:2])
    for i, kind in enumerate(kinds):   # a premise can use what stands before it
        if kind == 'let':
            depth = r.choice((2, 3, 3, 4) if 'let' not in kinds[:i] else (1, 2, 3))
            v = f'$v{i}'
            if shared_cut_idx is not None and i in shared_let_positions:
                expr = ('call', shared_cut_idx)
                if i == shared_let_positions[1] and r.random() < .5:
                    w = ('let', f'$x{next(fresh)}', make_write(scope, ('a', 'b')), ('empty',), 1.0)
                    expr = ('sup', [expr, w])
            else:
                expr = code(depth, list(scope))
            rule.append(('let', ('var', v), expr))
            scope.append(v)
        else:
            roll = r.random()
            if scope and roll < .35:
                rule.append((kind, ('bind', r.choice(scope)), None))
            elif roll < .60:
                rule.append((kind, ('num', r.randint(1, 3)), None))
            else:
                v = f'$v{i}'
                rule.append((kind, ('var', v), None))
                scope.append(v)

    boxes = {}
    for b in 'stp':
        boxes[b] = [('item', r.randint(1, 3)) for _ in range(r.randint(0, 4))] + \
                   [('mark', r.randint(1, 3)) for _ in range(r.randint(0, 2))]
    boxes['r'] = [('job', r.randint(1, 3)) for _ in range(r.randint(1, 4))] + \
                 [('mark', r.randint(1, 3)) for _ in range(r.randint(0, 2))]
    return rule, functions, boxes, cached_fns


names = itertools.count()


def heads(k, b):
    """The rules of a file share its space."""
    if b == 'p':
        return (f'item{k}', f'mark{k}')
    if b == 'r':
        return ('job', 'mark')
    return ('item', 'mark')


def box_name(k, b):
    return '&self' if b == 'p' else f'&{b}{k}'


def show(k, e):
    kind = e[0]
    u = f'$u{next(names)}'     # HE's let matches a name that is bound already
    box = lambda b: box_name(k, b)
    item, mark = (heads(k, e[1]) if kind in ('match', 'conj', 'rem', 'add', 'take1', 'tf', 'tf_let') else ('', ''))
    state = lambda c: f'{c}{k}' if petta else f'&{c}{k}'

    # In HE a case whose value has no answer goes on with Empty.
    def then(first, x, rest, sure=petta):
        if e[-1] < .15:
            return f'(let* (({x} {first})) {rest})'
        if e[-1] < .3 and sure:
            return f'(case {first} (({x} {rest})))'
        if e[-1] < .5 and x == u:
            return f'(after {first} {rest})'
        return f'(let {x} {first} {rest})'

    def either(x, n, yes, no, sure=petta):
        if e[-1] < .2 and sure:
            return f'(case {x} (({n} {yes}) ({u} {no})))'
        return f'(if (== {x} {n}) {yes} {no})'

    if kind == 'num' or kind == 'var':
        return str(e[1])
    if kind == 'get':
        return f'(get-state {state(e[1])})'
    if kind == 'set':
        return then(f'(change-state! {state(e[1])} {show(k, e[2])})', u, show(k, e[3]), True)
    if kind == 'tick':
        return f'(tick {state(e[1])})'
    if kind == 'sup':
        return f'(superpose ({" ".join(show(k, x) for x in e[1])}))'
    if kind == 'hyp':
        return f'(hyperpose ({" ".join(show(k, x) for x in e[1])}))'
    if kind == 'let':
        return then(show(k, e[2]), e[1], show(k, e[3]))
    if kind == 'empty':
        return '(empty)'
    if kind == 'len':
        return f'(length (collapse {show(k, e[1])}))' if petta else \
            f'(let {u} (collapse {show(k, e[1])}) (size-atom {u}))'
    if kind == 'once':
        return f'(once {show(k, e[1])})'
    if kind == 'match':
        return f'(match {box(e[1])} ({item} {show(k, e[2])}) {show(k, e[3])})'
    if kind == 'conj':
        return f'(match {box(e[1])} (, ({item} {e[2]}) ({mark} {e[3]})) {show(k, e[4])})'
    if kind in ('rem', 'add'):
        operation = 'remove-atom' if kind == 'rem' else 'add-atom'
        atom = f"({item if e[2] == 'primary' else mark} {show(k, e[3])})"
        return then(f'({operation} {box(e[1])} {atom})', u, show(k, e[4]), True)
    if kind == 'take1':
        atom = f"({item if e[2] == 'primary' else mark} {show(k, e[3])})"
        return f'(let {u} (transform {box(e[1])} (once (take {atom})) 1) {show(k, e[4])})'
    if kind == 'tf':
        b, mode, pat, is_var, use_once = e[1:]
        pat_s = f'({item} {show(k, pat)})'
        tmpl = show(k, pat) if is_var else '1'
        clause = f'(once ({mode} {pat_s}))' if use_once == 'inner' else f'({mode} {pat_s})'
        call = f'(transform {box(b)} {clause} {tmpl})'
        return f'(once {call})' if use_once == 'outer' else call
    if kind == 'tx':
        return f'(transaction {show(k, e[1])})'
    if kind == 'add_eq':
        b, eid, val, rest, _ = e[1:]
        fname = f'eq{k}x{eid}' if b == 'p' else f'eqx{eid}'
        atom = f'(= ({fname}) {show(k, val)})'
        return then(f'(add-atom {box(b)} {atom})', u, show(k, rest), True)
    if kind == 'cached':
        idx, arg = e[1], e[2]
        return f'(c{k}x{idx} {show(k, arg)})'
    if kind == 'if':
        return either(show(k, e[1]), e[2], show(k, e[3]), show(k, e[4]), True)
    if kind == 'plus':
        return f'(let {u} {show(k, e[1])} (+ {u} {e[2]}))'
    if kind == 'call':
        return f'(f{k}x{e[1]})'
    if kind == 'apply':
        return f'(f{k}x{e[1]} {show(k, e[2])} {show(k, e[3])})'
    if kind == 'ask':
        return f'({" ".join([f"f{k}x{e[1]}"] + e[2])})'
    if kind == 'fold':
        return f'(foldall + {show(k, e[1])} 0)' if petta else \
            f'(fold {show(k, e[1])} 0 {u}s {u} (+ {u}s {u}))'
    if kind == 'spread':
        return f'(let {u} (collapse {show(k, e[1])}) (superpose {u}))'
    if kind == 'case':
        return f'(case {show(k, e[1])} ((1 {show(k, e[2])}) (2 {show(k, e[3])}) (Empty {show(k, e[4])})))'
    if kind == 'test':
        return either(show(k, e[1]), e[2], show(k, e[3]), show(k, e[4]))
    if kind == 'sum':
        return f"({'plus' if e[-1] < .3 else '+'} {show(k, e[1])} {show(k, e[2])})"
    if kind == 'atoms':
        atoms = f'(collapse (get-atoms {box(e[1])}))'
        return f'(length {atoms})' if petta else f'(let {u} {atoms} (size-atom {u}))'
    if kind == 'get_atom':
        b, x, rest = e[1:]
        return f'(let {u} (get-atoms {box(b)}) (let {x} (atom-val {u}) {show(k, rest)}))'
    if kind == 'cut':
        return f'(let {u} (cut) {show(k, e[1])})'
    if kind == 'if_ge':
        return f'(if (>= {show(k, e[1])} {e[2]}) {show(k, e[3])} {show(k, e[4])})'
    if kind == 'mutex':
        return f'(with_mutex m{k}x{next(names)} {show(k, e[1])})'
    if kind == 'raise':
        return '(/ 1 0)'
    if kind == 'catch':
        return f'(case (catch {show(k, e[1])}) (((Error {u}a {u}b) 99) ({u}v {u}v)))'
    if kind == 'lam':
        return f'((|-> ({e[1]}) {show(k, e[2])}) {show(k, e[3])})'
    if kind == 'tf_let':
        b, mode, x, body = e[1:]
        return f'(transform {box(b)} (, ({mode} ({item} {x})) (let {u} {show(k, body)})) (+ {x} {u}))'


# ── The model ───────────────────────────────────────────────────────────────

class TooLarge(Exception):
    pass


class Refused(Exception):
    pass


class CaughtError(Exception):
    def __init__(self, path):
        self.path = path


def atom_value(atom):
    if atom[0] == '=':
        return 1
    return atom[1]


def has_multiplicity(atoms, met, gone=()):
    """Whether the ATOMS hold what a match has MET, but for those read that it has
    taken away itself: GONE."""
    takes = Counter(atom for kind, atom in met if kind == 'take')
    reads = {atom for kind, atom in met if kind == 'read' and atom not in gone}
    have = Counter(atoms)
    return all(have[a] >= takes[a] + (1 if a in reads else 0) for a in set(takes) | reads)


def _scrub_events(events, saved_steps):
    cleaned = []
    for ev in events:
        if ev[0] == 'step' and ev[1] >= saved_steps:
            continue
        if ev[0] in ('match_start', 'tf_start'):
            cleaned.append(ev[:5] + (min(ev[5], saved_steps),))
        elif ev[0] == 'all':
            cleaned.append(ev[:4] + (min(ev[4], saved_steps),))
        elif ev[0] in ('chosen', 'nested_chosen'):
            cleaned.append(ev[:4] + (min(ev[4], saved_steps),) + ev[5:])
        else:
            cleaned.append(ev)
    return cleaned


def _scrub_seq_events(events, seqs, saved_steps):
    ce, cs = [], []
    for ev, sq in zip(events, seqs):
        if ev[0] == 'step' and ev[1] >= saved_steps:
            continue
        if ev[0] in ('match_start', 'tf_start'):
            ce.append(ev[:5] + (min(ev[5], saved_steps),))
        elif ev[0] == 'all':
            ce.append(ev[:4] + (min(ev[4], saved_steps),))
        elif ev[0] in ('chosen', 'nested_chosen'):
            ce.append(ev[:4] + (min(ev[4], saved_steps),) + ev[5:])
        else:
            ce.append(ev)
        cs.append(sq)
    return ce, cs


class CutScope:
    __slots__ = ('cut_parent', 'catch_root', 'cut_to', 'active_cut', 'active_raise')

    def __init__(self, cut_parent=None, catch_root=None):
        self.cut_parent = cut_parent
        self.catch_root = catch_root
        self.cut_to = 0
        self.active_cut = False
        self.active_raise = False


class CutTracker:
    __slots__ = ('scope', 'own_starts', 'events', 'seqs')

    def __init__(self, scope, own_starts=(), track_seqs=False):
        self.scope = scope
        self.own_starts = list(own_starts)
        self.events = []
        self.seqs = [] if track_seqs else None

    def snapshot(self):
        if not self.events:
            return ()
        out = []
        # A transform is free to choose among its matches; a match goes through its atoms in order.
        asked = (ev for ev in self.own_starts if ev[0] != 'tf_start')
        for ev in itertools.chain(asked, self.events):
            if ev[0] in ('match_start', 'tf_start'):
                _, _, b, h, w, s = ev
                out.append(('all', b, h, w, s))
            else:
                out.append(ev)
        return tuple(out)


def tracker_should_record(scope, raising_catch_roots):
    while scope is not None:
        if scope.active_cut:
            return True
        if scope.catch_root is not None and scope.catch_root in raising_catch_roots:
            return True
        scope = scope.cut_parent
    return False


class World:
    """States with versions, boxes with step logs, program versions, and caches."""

    def __init__(self, functions, boxes, cached_fns=()):
        self.functions = functions
        self.cached_fns = cached_fns
        self.states = {(0, 'a'): (0, 1), (0, 'b'): (0, 2)}
        self.state_scope = 0
        self.next_scope = 1
        self.boxes = {b: list(atoms) for b, atoms in boxes.items()}
        self.steps = []            # (box, atom, delta) or ('prog', 'p', detail)
        self.version = 2
        self.closed = False        # a write is refused
        self.deeds = 0             # how often one was asked for
        self.work = 0
        self.trail = []            # every event, in its order
        self.trail_seqs = []       # parallel monotone seq per trail entry
        self.trail_seq = 0
        self.cid = 0
        self.cache = {}            # (idx, arg) -> tuple of cached answers
        self.forgotten = []        # what made functions forget: the step of each equation added,
        #                            None where a transaction that failed had added it
        self.cp_counter = 0
        self.scopes = [CutScope()]
        self.trackers = []
        self.future_trail_ranges = []
        for idx, (ckind, src, warm) in enumerate(cached_fns):
            if warm:
                self.eval_cached_body(idx, 1)

    def next_cid(self):
        self.cid += 1
        return self.cid

    def next_cp(self):
        self.cp_counter += 1
        return self.cp_counter

    def has_local_cut(self, e):
        """Whether evaluating E can execute a (cut) in the current cut scope."""
        kind = e[0]
        if kind == 'cut':
            return True
        if kind in ('num', 'var', 'get', 'tick', 'empty', 'atoms', 'raise',
                    'len', 'once', 'fold', 'spread', 'tx', 'mutex', 'catch',
                    'call', 'ask', 'hyp', 'tf', 'tf_let'):
            return False
        if kind == 'apply':
            return self.has_local_cut(e[2]) or self.has_local_cut(e[3])
        if kind == 'lam':
            return self.has_local_cut(e[3])
        if kind == 'cached':
            return self.has_local_cut(e[2])
        if kind == 'sup':
            return any(self.has_local_cut(x) for x in e[1])
        if kind in ('set', 'rem', 'add', 'take1', 'add_eq'):
            return self.has_local_cut(e[-2])
        if kind == 'let':
            return self.has_local_cut(e[2]) or self.has_local_cut(e[3])
        if kind == 'plus':
            return self.has_local_cut(e[1])
        if kind in ('get_atom', 'match'):
            return self.has_local_cut(e[3])
        if kind == 'conj':
            return self.has_local_cut(e[4])
        if kind == 'sum':
            return self.has_local_cut(e[1]) or self.has_local_cut(e[2])
        if kind in ('if', 'if_ge'):
            return self.has_local_cut(e[3]) or self.has_local_cut(e[4])
        if kind == 'test':
            return self.has_local_cut(e[1]) or self.has_local_cut(e[3]) or self.has_local_cut(e[4])
        if kind == 'case':
            return (self.has_local_cut(e[1]) or self.has_local_cut(e[2])
                    or self.has_local_cut(e[3]) or self.has_local_cut(e[4]))
        return False

    def has_raise(self, e, seen=None):
        """Whether evaluating E can raise an uncaught error out of E."""
        kind = e[0]
        if kind == 'raise':
            return True
        if kind in ('num', 'var', 'get', 'tick', 'empty', 'atoms', 'catch', 'tf', 'fold'):
            return False
        if kind in ('call', 'ask', 'apply'):
            idx = e[1]
            if seen is None:
                seen = set()
            if idx not in seen:
                seen2 = seen | {idx}
                if any(self.has_raise(b, seen2) for b in self.functions[idx][1]):
                    return True
            if kind == 'apply':
                return self.has_raise(e[2], seen) or self.has_raise(e[3], seen)
            return False
        if kind in ('sup', 'hyp'):
            return any(self.has_raise(x, seen) for x in e[1])
        if kind in ('set', 'rem', 'add', 'take1', 'add_eq'):
            return self.has_raise(e[-2], seen)
        if kind in ('cut', 'plus', 'len', 'once', 'spread', 'tx', 'mutex'):
            return self.has_raise(e[1], seen)
        if kind == 'cached':
            return self.has_raise(e[2], seen)
        if kind == 'let':
            return self.has_raise(e[2], seen) or self.has_raise(e[3], seen)
        if kind == 'lam':
            return self.has_raise(e[2], seen) or self.has_raise(e[3], seen)
        if kind in ('get_atom', 'match'):
            return self.has_raise(e[3], seen)
        if kind in ('conj', 'tf_let'):
            return self.has_raise(e[4], seen)
        if kind == 'sum':
            return self.has_raise(e[1], seen) or self.has_raise(e[2], seen)
        if kind in ('if', 'if_ge'):
            return self.has_raise(e[3], seen) or self.has_raise(e[4], seen)
        if kind == 'test':
            return self.has_raise(e[1], seen) or self.has_raise(e[3], seen) or self.has_raise(e[4], seen)
        if kind == 'case':
            return (self.has_raise(e[1], seen) or self.has_raise(e[2], seen)
                    or self.has_raise(e[3], seen) or self.has_raise(e[4], seen))
        return False

    def body_of_cached(self, idx):
        """What a cached function does with $arg."""
        source, atom = self.cached_fns[idx][1], ('var', '$met')
        if source[0] == 'state':
            return ('sum', ('var', '$arg'), ('get', source[1]), .5)
        if source[0] == 'count':
            return ('sum', ('var', '$arg'), ('len', ('match', source[1], atom, atom, True)), .5)
        return ('match', source[1], atom, ('sum', ('var', '$arg'), atom, .5), True)

    def eval_cached_body(self, idx, arg):
        key = (idx, arg)
        if key in self.cache:
            return self.cache[key]
        ckind, src, _ = self.cached_fns[idx]
        if src[0] == 'state':
            skey = (self.state_scope, src[1])
            if skey not in self.states:
                raise TooLarge
            ans = [arg + self.states[skey][0]]
        elif src[0] == 'count':
            b = src[1]
            h = primary_head(b)
            ans = [arg + sum(1 for a in self.boxes[b] if a[0] == h)]
        else:                      # 'match'
            b = src[1]
            h = primary_head(b)
            ans = [arg + a[1] for a in self.boxes[b] if a[0] == h]
        if ckind == 'tabled':
            ans = list(dict.fromkeys(ans))
        self.cache[key] = tuple(ans)
        return self.cache[key]

    def write(self, path, state, new):
        if self.closed:
            raise Refused
        self.deeds += 1
        key = (self.state_scope, state)
        old = self.states[key][1] if key in self.states else None
        self.version += 1
        self.states[key] = (new, self.version)
        return path + (('sw', key, old, self.version),)

    def edit(self, path, box, atom, delta, single=False):
        if self.closed:
            raise Refused
        self.deeds += 1
        if delta < 0:
            atoms = self.boxes[box]
            if atom not in atoms:
                delta = 0
            elif not petta:        # HE: one goes, and the last takes its place
                atoms[atoms.index(atom)] = atoms[-1]
                atoms.pop()
            elif single:
                atoms.remove(atom)
            else:                  # every copy goes
                delta = -atoms.count(atom)
                atoms[:] = [a for a in atoms if a != atom]
        else:
            self.boxes[box].append(atom)
        if not delta:
            return path
        self.steps.append((box, atom, delta))
        return path + (('step', len(self.steps) - 1),)

    def take_r(self, atom):
        """Commit one firing take on 'r', recording a non-path step."""
        atoms = self.boxes['r']
        if petta:
            atoms.remove(atom)
        else:
            atoms[atoms.index(atom)] = atoms[-1]
            atoms.pop()
        self.steps.append(('r', atom, -1))

    # An answer is (value, path); a path is the events that led to it.
    def run(self, e, env, path, after_cut=False, after_raise=False):
        """The dialect's order: PeTTa asks for one answer at a time."""
        self.work += 1
        if self.work > 4000 or len(path) > 400:
            raise TooLarge
        answers = self.search(e, env, path, after_cut, after_raise)
        return answers if petta else iter(list(answers))

    def look(self, value, env):
        return env[value[1]] if value[0] == 'var' else value[1]

    def gather(self, e, env, path, caller_after_cut=False, caller_after_raise=False, is_fold=False):
        """All answers, and one path made of all that was done for them."""
        since = len(self.trail)
        caller = self.scopes[-1]
        saved_caller_cut = caller.active_cut
        saved_caller_raise = caller.active_raise
        caller.active_cut = caller_after_cut
        caller.active_raise = caller.catch_root is not None
        child = CutScope(cut_parent=None, catch_root=None if is_fold else caller.catch_root)
        self.scopes.append(child)
        found = []
        gen = None
        try:
            gen = self.run(e, env, (), False, False)
            for value, _ in gen:
                found.append(value)
        except CaughtError as err:
            raise CaughtError(path + err.path) from None
        finally:
            try:
                if gen is not None and hasattr(gen, 'close'):
                    gen.close()
            finally:
                self.scopes.pop()
                child.active_cut = False
                child.active_raise = False
                caller.active_cut = saved_caller_cut
                caller.active_raise = saved_caller_raise
        return found, path + self.together(since)

    def _trail_visible(self, since):
        if not self.future_trail_ranges:
            return self.trail[since:]
        ranges = self.future_trail_ranges
        return [self.trail[i] for i in range(since, len(self.trail))
                if not any(lo <= self.trail_seqs[i] < hi for lo, hi in ranges)]

    def _has_earlier_activity(self, since, win_path):
        win_cids = {ev[7] for ev in win_path if ev[0] in ('chosen', 'nested_chosen')}
        win_counts = Counter(win_path)
        for ev in self._trail_visible(since):
            if ev[0] in ('match_start', 'tf_start'):
                if ev[1] not in win_cids:
                    return True
            elif win_counts[ev] > 0:
                win_counts[ev] -= 1
            else:
                return True
        return False

    def first_answer(self, e, env, path, caller_after_cut=False, caller_after_raise=False, at=None):
        """First answer with its winning path; full readings since once began are
        added only if an earlier failed alternative read or wrote, or if this
        once rests on all."""
        since = len(self.trail)
        caller = self.scopes[-1]
        saved_caller_cut = caller.active_cut
        saved_caller_raise = caller.active_raise
        caller.active_cut = caller_after_cut
        caller.active_raise = caller.catch_root is not None
        child = CutScope(cut_parent=None, catch_root=caller.catch_root)
        self.scopes.append(child)
        gen = None
        try:
            gen = self.run(e, env, (), False, False)
            for value, win_path in gen:
                if at in rests_on_all:
                    return True, value, path + self.together(since)
                if self._has_earlier_activity(since, win_path):
                    return True, value, path + self.together(since, visible_only=True)
                return True, value, path + win_path
        except CaughtError as err:
            if petta and self._has_earlier_activity(since, err.path):
                raise CaughtError(path + self.together(since, visible_only=True)) from None
            raise CaughtError(path + err.path) from None
        finally:
            try:
                if gen is not None and hasattr(gen, 'close'):
                    gen.close()
            finally:
                self.scopes.pop()
                child.active_cut = False
                child.active_raise = False
                caller.active_cut = saved_caller_cut
                caller.active_raise = saved_caller_raise
        return False, None, path + self.together(since, visible_only=True)

    def call_bodies(self, bodies, callee_env, path, caller_after_cut, caller_after_raise=False, is_catch=False):
        """Run callee equations (or lambda/catch body) in a fresh cut scope whose
        cut_parent is the caller so outer cuts still reach in while inner cuts stay inside."""
        caller = self.scopes[-1]
        cp_call = self.next_cp()
        saved_caller_cut = caller.active_cut
        saved_caller_raise = caller.active_raise
        caller.active_cut = caller_after_cut
        caller.active_raise = caller.catch_root is not None
        child = CutScope(cut_parent=caller, catch_root=None if is_catch else caller.catch_root)
        if is_catch:
            child.catch_root = child
        self.scopes.append(child)
        cp_eq = self.next_cp()
        tracker = CutTracker(child)
        self.trackers.append(tracker)
        try:
            try:
                for body in bodies:
                    if cp_eq <= child.cut_to or cp_call <= caller.cut_to:
                        break
                    prefix = tracker.snapshot()
                    gen = self.run(body, callee_env, path + prefix, False, False)
                    try:
                        for ans in gen:
                            saved_child_cut = child.active_cut
                            saved_child_raise = child.active_raise
                            child.active_cut = False
                            child.active_raise = False
                            self.scopes.pop()
                            try:
                                yield ans
                            finally:
                                caller.active_cut = caller_after_cut
                                caller.active_raise = caller.catch_root is not None
                                self.scopes.append(child)
                                child.active_cut = saved_child_cut
                                child.active_raise = saved_child_raise
                            if cp_call <= caller.cut_to:
                                return
                    finally:
                        if hasattr(gen, 'close'):
                            gen.close()
            except CaughtError as err:
                if not is_catch:
                    raise
                if cp_call > caller.cut_to:
                    saved_child_cut = child.active_cut
                    saved_child_raise = child.active_raise
                    child.active_cut = False
                    child.active_raise = False
                    self.scopes.pop()
                    try:
                        yield 99, err.path
                    finally:
                        caller.active_cut = caller_after_cut
                        caller.active_raise = caller.catch_root is not None
                        self.scopes.append(child)
                        child.active_cut = saved_child_cut
                        child.active_raise = saved_child_raise
        finally:
            self.trackers.remove(tracker)
            self.scopes.pop()
            child.active_cut = False
            child.active_raise = False
            caller.active_cut = saved_caller_cut
            caller.active_raise = saved_caller_raise

    def together(self, since, visible_only=False):
        out_ev = []
        src = self._trail_visible(since) if visible_only else self.trail[since:]
        for ev in src:
            if ev[0] in ('match_start', 'tf_start'):
                _, _, b, h, w, s = ev
                out_ev.append(('all', b, h, w, s))
            else:
                out_ev.append(ev)
        return tuple(out_ev)

    def note(self, event):
        seq = self.trail_seq
        self.trail_seq += 1
        self.trail.append(event)
        self.trail_seqs.append(seq)
        if petta and self.trackers:
            raising_roots = {s.catch_root for s in self.scopes
                             if s.active_raise and s.catch_root is not None}
            for t in self.trackers:
                if tracker_should_record(t.scope, raising_roots):
                    t.events.append(event)
                    if t.seqs is not None:
                        t.seqs.append(seq)

    def _mark(self, active_cut, active_raise):
        scope = self.scopes[-1]
        scope.active_cut = active_cut
        scope.active_raise = scope.catch_root is not None

    def search(self, e, env, path, after_cut=False, after_raise=False):
        kind = e[0]
        in_catch = self.scopes[-1].catch_root is not None
        if kind in ('num', 'var'):
            yield self.look(e, env), path
        elif kind == 'raise':
            raise CaughtError(path)
        elif kind == 'cut':
            scope = self.scopes[-1]
            scope.cut_to = max(scope.cut_to, self.cp_counter)
            yield from self.run(e[1], env, path, after_cut, after_raise)
        elif kind == 'get':
            key = (self.state_scope, e[1])
            if key not in self.states:
                raise TooLarge
            value, version = self.states[key]
            event = ('sr', key, version)
            self._mark(after_cut, after_raise)
            self.note(event)
            yield value, path + (event,)
        elif kind == 'set':
            path = self.write(path, e[1], self.look(e[2], env))
            self._mark(after_cut or self.has_local_cut(e[3]),
                       in_catch and (after_raise or self.has_raise(e[3])))
            self.note(path[-1])
            yield from self.run(e[3], env, path, after_cut, after_raise)
        elif kind == 'tick':
            key = (self.state_scope, e[1])
            if key not in self.states:
                raise TooLarge
            value, version = self.states[key]
            event = ('sr', key, version)
            self._mark(after_cut, after_raise)
            self.note(event)
            path = self.write(path + (event,), e[1], value + 1)
            self.note(path[-1])
            yield value + 1, path
        elif kind == 'sup':
            scope = self.scopes[-1]
            cp = self.next_cp()
            tracker = CutTracker(scope)
            self.trackers.append(tracker)
            try:
                for x in e[1]:
                    if cp <= scope.cut_to:
                        break
                    prefix = tracker.snapshot()
                    gen = self.run(x, env, path + prefix, after_cut, after_raise)
                    try:
                        yield from gen
                    finally:
                        if hasattr(gen, 'close'):
                            gen.close()
            finally:
                self.trackers.remove(tracker)
        elif kind == 'hyp':
            if petta:
                # Each asked branch runs to its end (with its own empty named-state scope
                # and its own inner cut scope) before handing on its first answer; the next
                # branch starts only on demand. An outer cut still drops remaining answers
                # and sibling branches.
                parent_state_scope = self.state_scope
                caller = self.scopes[-1]
                cp_hyp = self.next_cp()
                branch_tracker = CutTracker(caller)
                for x in e[1]:
                    if cp_hyp <= caller.cut_to:
                        break
                    branch_prefix = branch_tracker.snapshot()
                    exec_tracker = CutTracker(caller, track_seqs=True)
                    self.trackers.append(exec_tracker)
                    bid = self.next_scope
                    self.next_scope += 1
                    self.state_scope = bid
                    saved_caller_cut = caller.active_cut
                    saved_caller_raise = caller.active_raise
                    caller.active_cut = after_cut
                    caller.active_raise = caller.catch_root is not None
                    child = CutScope(cut_parent=caller, catch_root=caller.catch_root)
                    self.scopes.append(child)
                    gen = None
                    branch_answers = []
                    base_future = len(self.future_trail_ranges)
                    try:
                        gen = self.run(x, env, path + branch_prefix, False, False)
                        for ans in gen:
                            ans_seq = self.trail_seq
                            inner_ranges = tuple(self.future_trail_ranges[base_future:])
                            causal_exec = [
                                ev for sq, ev in zip(exec_tracker.seqs, exec_tracker.events)
                                if sq < ans_seq and not any(lo <= sq < hi for lo, hi in inner_ranges)
                            ]
                            branch_answers.append((ans, ans_seq, inner_ranges, causal_exec))
                        t_end_seq = self.trail_seq
                    finally:
                        try:
                            if gen is not None and hasattr(gen, 'close'):
                                gen.close()
                        finally:
                            self.scopes.pop()
                            child.active_cut = False
                            child.active_raise = False
                            caller.active_cut = saved_caller_cut
                            caller.active_raise = saved_caller_raise
                            self.state_scope = parent_state_scope
                            self.trackers.remove(exec_tracker)
                    ans_tracker = CutTracker(caller)
                    self.trackers.append(ans_tracker)
                    prev_causal_exec = []
                    try:
                        for (val, ans_path), ans_seq, inner_ranges, causal_exec in branch_answers:
                            if cp_hyp <= caller.cut_to:
                                return
                            ans_tracker.own_starts = prev_causal_exec
                            saved_fr = len(self.future_trail_ranges)
                            self.future_trail_ranges.extend(inner_ranges)
                            self.future_trail_ranges.append((ans_seq, t_end_seq))
                            try:
                                yield val, ans_path + ans_tracker.snapshot()
                            finally:
                                del self.future_trail_ranges[saved_fr:]
                            prev_causal_exec = causal_exec
                    finally:
                        self.trackers.remove(ans_tracker)
                    branch_tracker.events.extend(exec_tracker.events)
                    branch_tracker.events.extend(ans_tracker.events)
            else:
                yield from [answer for x in e[1] for answer in self.run(x, env, path, False, False)]
        elif kind == 'call':
            yield from self.call_bodies(self.functions[e[1]][1], {}, path, after_cut, after_raise)
        elif kind == 'ask':
            yield from self.call_bodies(self.functions[e[1]][1], env, path, after_cut, after_raise)
        elif kind == 'lam':
            param, body, arg = e[1:]
            arg_raise = in_catch and (after_raise or self.has_raise(body))
            gen_a = self.run(arg, env, path, after_cut, arg_raise)
            try:
                for val, after in gen_a:
                    yield from self.call_bodies([body], {**env, param: val}, after, after_cut, after_raise)
            finally:
                if hasattr(gen_a, 'close'):
                    gen_a.close()
        elif kind == 'catch':
            yield from self.call_bodies([e[1]], env, path, after_cut, after_raise, is_catch=True)
        elif kind == 'mutex':
            ok, value, after = self.first_answer(e[1], env, path, after_cut, after_raise, id(e))
            if ok:
                yield value, after
        elif kind == 'cached' and asked_anew:
            seen = set()
            for arg, after in self.run(e[2], env, path, after_cut, after_raise):
                for value, end in self.run(self.body_of_cached(e[1]), {**env, '$arg': arg}, after,
                                           after_cut, after_raise):
                    if self.cached_fns[e[1]][0] != 'tabled' or (arg, value) not in seen:
                        seen.add((arg, value))
                        yield value, end
        elif kind == 'cached':
            idx, arg_e = e[1], e[2]
            gen_a = self.run(arg_e, env, path, after_cut, after_raise)
            try:
                for arg, after in gen_a:
                    ev = ('cache_read', len(self.forgotten))
                    scope = self.scopes[-1]
                    self._mark(after_cut, after_raise)
                    self.note(ev)
                    cp = self.next_cp()
                    tracker = CutTracker(scope)
                    self.trackers.append(tracker)
                    try:
                        for val in self.eval_cached_body(idx, arg):
                            if cp <= scope.cut_to:
                                break
                            yield val, after + tracker.snapshot() + (ev,)
                    finally:
                        self.trackers.remove(tracker)
            finally:
                if hasattr(gen_a, 'close'):
                    gen_a.close()
        elif kind in ('apply', 'sum'):
            left, right = e[2:4] if kind == 'apply' else e[1:3]
            if petta:
                callee_raise = (in_catch and kind == 'apply'
                                and any(self.has_raise(b) for b in self.functions[e[1]][1]))
                right_raise = in_catch and (after_raise or callee_raise)
                left_cut = after_cut or self.has_local_cut(right)
                left_raise = in_catch and (right_raise or self.has_raise(right))
                gen_l = self.run(left, env, path, left_cut, left_raise)
                try:
                    for x, half in gen_l:
                        gen_r = self.run(right, env, half, after_cut, right_raise)
                        try:
                            for y, after in gen_r:
                                if kind == 'sum':
                                    yield x + y, after
                                else:
                                    names_, bodies = self.functions[e[1]]
                                    yield from self.call_bodies(
                                        bodies, dict(zip(names_, (x, y))), after, after_cut, after_raise)
                        finally:
                            if hasattr(gen_r, 'close'):
                                gen_r.close()
                finally:
                    if hasattr(gen_l, 'close'):
                        gen_l.close()
            else:
                pairs = [(x, y, after) for x, half in self.run(left, env, path, False, False)
                         for y, after in self.run(right, env, half, False, False)]
                for x, y, after in pairs:
                    if kind == 'sum':
                        yield x + y, after
                        continue
                    names_, bodies = self.functions[e[1]]
                    for body in bodies:
                        yield from self.run(body, dict(zip(names_, (x, y))), after, False, False)
        elif kind == 'case':
            nothing, since = True, len(self.trail)
            scope = self.scopes[-1]
            cp_empty = self.next_cp()
            scrut_cut = (after_cut or self.has_local_cut(e[2])
                         or self.has_local_cut(e[3]) or self.has_local_cut(e[4]))
            scrut_raise = in_catch and (after_raise or self.has_raise(e[2])
                                        or self.has_raise(e[3]) or self.has_raise(e[4]))
            gen = self.run(e[1], env, path, scrut_cut, scrut_raise)
            try:
                for value, after in gen:
                    nothing = False
                    if value in (1, 2):
                        yield from self.run(e[1 + value], env, after, after_cut, after_raise)
            finally:
                if hasattr(gen, 'close'):
                    gen.close()
            if nothing and cp_empty > scope.cut_to:
                yield from self.run(e[4], env, path + self.together(since), after_cut, after_raise)
        elif kind == 'test':
            cond_cut = after_cut or self.has_local_cut(e[3]) or self.has_local_cut(e[4])
            cond_raise = in_catch and (after_raise or self.has_raise(e[3]) or self.has_raise(e[4]))
            gen = self.run(e[1], env, path, cond_cut, cond_raise)
            try:
                for value, after in gen:
                    yield from self.run(e[3] if value == e[2] else e[4], env, after, after_cut, after_raise)
            finally:
                if hasattr(gen, 'close'):
                    gen.close()
        elif kind == 'fold':
            found, after = self.gather(e[1], env, path, after_cut, after_raise, is_fold=petta)
            yield sum(found), after
        elif kind == 'spread':
            found, after = self.gather(e[1], env, path, after_cut, after_raise)
            scope = self.scopes[-1]
            cp = self.next_cp()
            tracker = CutTracker(scope)
            self.trackers.append(tracker)
            try:
                for value in found:
                    if cp <= scope.cut_to:
                        break
                    yield value, after + tracker.snapshot()
            finally:
                self.trackers.remove(tracker)
        elif kind == 'atoms':
            event = ('all', e[1], None, None, len(self.steps))
            self._mark(after_cut, after_raise)
            self.note(event)
            yield len(self.boxes[e[1]]), path + (event,)
        elif kind == 'get_atom':
            b, x, rest = e[1:]
            start_cut = after_cut or self.has_local_cut(rest)
            start_raise = in_catch and (after_raise or self.has_raise(rest))
            gen = self.matched(b, None, None, len(self.steps), list(self.boxes[b]), path, start_cut, start_raise)
            try:
                for val, after in gen:
                    yield from self.run(rest, {**env, x: val}, after, after_cut, after_raise)
            finally:
                gen.close()
        elif kind == 'let':
            rhs_cut = after_cut or self.has_local_cut(e[3])
            rhs_raise = in_catch and (after_raise or self.has_raise(e[3]))
            gen = self.run(e[2], env, path, rhs_cut, rhs_raise)
            try:
                for value, after in gen:
                    yield from self.run(e[3], {**env, e[1]: value}, after, after_cut, after_raise)
            finally:
                if hasattr(gen, 'close'):
                    gen.close()
        elif kind == 'plus':
            gen = self.run(e[1], env, path, after_cut, after_raise)
            try:
                for value, after in gen:
                    yield value + e[2], after
            finally:
                if hasattr(gen, 'close'):
                    gen.close()
        elif kind == 'len':
            found, after = self.gather(e[1], env, path, after_cut, after_raise)
            yield len(found), after
        elif kind == 'once':
            ok, value, after = self.first_answer(e[1], env, path, after_cut, after_raise, id(e))
            if ok:
                yield value, after
        elif kind == 'match':
            b, pat, body, is_var = e[1:]
            h = primary_head(b)
            wanted = None if is_var else self.look(pat, env)
            start_cut = after_cut or self.has_local_cut(body)
            start_raise = in_catch and (after_raise or self.has_raise(body))
            gen = self.matched(b, h, wanted, len(self.steps), list(self.boxes[b]), path, start_cut, start_raise)
            try:
                for x, after in gen:
                    yield from self.run(body, {**env, pat[1]: x} if is_var else env, after, after_cut, after_raise)
            finally:
                gen.close()
        elif kind == 'conj':
            b, x, y, body = e[1:]
            h = primary_head(b)
            since, atoms = len(self.steps), list(self.boxes[b])
            start_cut = after_cut or self.has_local_cut(body)
            start_raise = in_catch and (after_raise or self.has_raise(body))
            gen1 = self.matched(b, h, None, since, atoms, path, start_cut, start_raise)
            try:
                for xv, after in gen1:
                    gen2 = self.matched(b, 'mark', None, since,
                                        self.later(b, atoms) if petta else atoms, after, start_cut, start_raise)
                    try:
                        for yv, last in gen2:
                            yield from self.run(body, {**env, x: xv, y: yv}, last, after_cut, after_raise)
                    finally:
                        gen2.close()
            finally:
                gen1.close()
        elif kind in ('rem', 'add'):
            b, slot, val_e, rest, _ = e[1:]
            h = primary_head(b) if slot == 'primary' else 'mark'
            before = path
            path = self.edit(path, b, (h, self.look(val_e, env)), 1 if kind == 'add' else -1)
            if path is not before:
                self._mark(after_cut or self.has_local_cut(rest),
                           in_catch and (after_raise or self.has_raise(rest)))
                self.note(path[-1])
            yield from self.run(rest, env, path, after_cut, after_raise)
        elif kind == 'take1':
            b, slot, val_e, rest, _ = e[1:]
            h = primary_head(b) if slot == 'primary' else 'mark'
            wanted = self.look(val_e, env)
            start_cut = after_cut or self.has_local_cut(rest)
            start_raise = in_catch and (after_raise or self.has_raise(rest))
            gen = self.nested_tf(b, 'take', h, wanted, path, once=True, start_cut=start_cut, start_raise=start_raise)
            try:
                for _, after in gen:
                    yield from self.run(rest, env, after, after_cut, after_raise)
            finally:
                gen.close()
        elif kind == 'tf':
            b, mode, pat, is_var, use_once = e[1:]
            h = primary_head(b)
            wanted = None if is_var else self.look(pat, env)
            since = len(self.trail)
            gen = self.nested_tf(b, mode, h, wanted, path, once=bool(use_once),
                                 start_cut=after_cut, start_raise=in_catch and after_raise)
            try:
                for val, after in gen:
                    if id(e) in rests_on_all:
                        after = path + self.together(since)
                    yield (val if is_var else 1), after
            finally:
                gen.close()
        elif kind == 'tf_let':
            b, mode, x, body = e[1:]
            h = primary_head(b)
            since, atoms = len(self.steps), list(self.boxes[b])
            cid = self.next_cid()
            start_ev = ('tf_start', cid, b, h, None, since)
            caller = self.scopes[-1]
            start_raise = in_catch and (after_raise or self.has_raise(body))
            self._mark(after_cut, start_raise)
            self.note(start_ev)
            cp_tf = self.next_cp()
            atom_tracker = CutTracker(caller, own_starts=(start_ev,))
            k = 0
            for atom in atoms:
                if cp_tf <= caller.cut_to:
                    break
                if atom[0] != h:
                    continue
                stored_before = self.boxes[b].count(atom)
                if stored_before == 0:
                    k += 1
                    continue
                at_step = len(self.steps)
                atom_prefix = atom_tracker.snapshot()
                exec_tracker = CutTracker(caller, track_seqs=True)
                self.trackers.append(exec_tracker)
                deeds = self.deeds
                saved_caller_cut = caller.active_cut
                saved_caller_raise = caller.active_raise
                caller.active_cut = after_cut
                caller.active_raise = caller.catch_root is not None
                child = CutScope(cut_parent=caller, catch_root=caller.catch_root)
                self.scopes.append(child)
                sub_env = {**env, x: atom[1]}
                gen = None
                found = []
                base_future = len(self.future_trail_ranges)
                try:
                    gen = self.run(body, sub_env, (), False, False)
                    for ans in gen:
                        ans_seq = self.trail_seq
                        inner_ranges = tuple(self.future_trail_ranges[base_future:])
                        causal_exec = [
                            ev for sq, ev in zip(exec_tracker.seqs, exec_tracker.events)
                            if sq < ans_seq and not any(lo <= sq < hi for lo, hi in inner_ranges)
                        ]
                        found.append((ans, ans_seq, inner_ranges, causal_exec, self.deeds != deeds))
                    t_end_seq = self.trail_seq
                    if not petta:   # HE gathers a let's results first
                        found = [(*one[:-1], self.deeds != deeds) for one in found]
                except CaughtError as err:
                    ev = ('nested_chosen', b, h, None, at_step, atom, max(0, stored_before - 1), cid, k)
                    raise CaughtError(path + atom_prefix + (ev,) + err.path) from None
                finally:
                    try:
                        if gen is not None and hasattr(gen, 'close'):
                            gen.close()
                    finally:
                        self.scopes.pop()
                        child.active_cut = False
                        child.active_raise = False
                        caller.active_cut = saved_caller_cut
                        caller.active_raise = saved_caller_raise
                        self.trackers.remove(exec_tracker)
                ans_tracker = CutTracker(caller)
                self.trackers.append(ans_tracker)
                prev_causal_exec = []
                try:
                    for (y_val, ans_path), ans_seq, inner_ranges, causal_exec, did in found:
                        if cp_tf <= caller.cut_to:
                            return
                        stored = self.boxes[b].count(atom)
                        its_own = mode != 'take' and \
                            self.own_removal(ans_path, b, atom, at_step, stored_before)
                        if stored == 0 and not its_own:
                            prev_causal_exec = causal_exec
                            continue
                        reads = (('prog_read', at_step),) + ans_path
                        if self.usable(ans_path, reads, did):
                            use_path = ans_path
                        else:
                            ok_again, fresh_path = (False, ()) if did else \
                                self.again_path(body, sub_env, y_val)
                            if not ok_again:
                                prev_causal_exec = causal_exec
                                continue
                            use_path = fresh_path
                        fire_at = len(self.steps)
                        ans_tracker.own_starts = [start_ev] + prev_causal_exec
                        cur_prefix = atom_prefix + ans_tracker.snapshot()
                        if mode == 'take':
                            ev = ('nested_chosen', b, h, None, fire_at, atom, None, cid, k)
                            cur = path + cur_prefix + (ev,) + use_path
                            before = cur
                            cur = self.edit(cur, b, atom, -1, single=True)
                            if cur is not before:
                                self._mark(after_cut, in_catch and after_raise)
                                self.note(cur[-1])
                        else:
                            ev = ('nested_chosen', b, h, None, fire_at, atom, None if its_own else stored - 1, cid, k)
                            cur = path + cur_prefix + (ev,) + use_path
                        saved_fr = len(self.future_trail_ranges)
                        self.future_trail_ranges.extend(inner_ranges)
                        self.future_trail_ranges.append((ans_seq, t_end_seq))
                        try:
                            yield atom[1] + y_val, cur
                        finally:
                            del self.future_trail_ranges[saved_fr:]
                        prev_causal_exec = causal_exec
                finally:
                    self.trackers.remove(ans_tracker)
                atom_tracker.events.extend(exec_tracker.events)
                atom_tracker.events.extend(ans_tracker.events)
                k += 1
        elif kind == 'tx':
            saved_boxes = {b: list(a) for b, a in self.boxes.items()}
            saved_steps = len(self.steps)
            saved_cache = dict(self.cache)
            saved_forgotten = len(self.forgotten)
            since_t = len(self.trail)

            def rollback_tx():
                self.boxes = saved_boxes
                del self.steps[saved_steps:]
                self.forgotten = [at if at is not None and at < saved_steps else None for at in self.forgotten]
                if len(self.forgotten) == saved_forgotten:
                    self.cache = saved_cache
                else:
                    self.cache.clear()
                ce, cs = _scrub_seq_events(self.trail[since_t:], self.trail_seqs[since_t:], saved_steps)
                self.trail[since_t:] = ce
                self.trail_seqs[since_t:] = cs
                for t in self.trackers:
                    if t.seqs is not None:
                        t.events, t.seqs = _scrub_seq_events(t.events, t.seqs, saved_steps)
                    else:
                        t.events = _scrub_events(t.events, saved_steps)
                    if t.own_starts:
                        t.own_starts = _scrub_events(t.own_starts, saved_steps)

            try:
                ok, value, after = self.first_answer(e[1], env, path, after_cut, after_raise, id(e))
            except CaughtError as err:
                rollback_tx()
                raise CaughtError(tuple(_scrub_events(err.path, saved_steps))) from None
            if ok:
                # A transaction writing only facts to &self is not a program change;
                # equations added to &self have left a step of their own.
                yield value, after
            else:
                # Roll back spaces, space steps, the program, read-first marks, and speculative cache.
                # Named states are NOT transactional and keep their writes.
                # If an equation changed inside the failed tx, memo/table caches stay forgotten.
                rollback_tx()
        elif kind == 'add_eq':
            b, eid, val_e, rest, _ = e[1:]
            if self.closed:
                raise Refused
            self.deeds += 1
            val = self.look(val_e, env)
            self.cache.clear()
            self.forgotten.append(len(self.steps))
            if b == 'p':
                self.steps.append(('prog', 'p', ('eq', eid, val)))
                ev = ('step', len(self.steps) - 1)
                self._mark(after_cut or self.has_local_cut(rest),
                           in_catch and (after_raise or self.has_raise(rest)))
                self.note(ev)
                yield from self.run(rest, env, path + (ev,), after_cut, after_raise)
            else:
                atom = ('=', (f'eqx{eid}',), val)
                before = path
                path = self.edit(path, b, atom, 1)
                if path is not before:
                    self._mark(after_cut or self.has_local_cut(rest),
                               in_catch and (after_raise or self.has_raise(rest)))
                    self.note(path[-1])
                yield from self.run(rest, env, path, after_cut, after_raise)
        elif kind == 'if':
            yield from self.run(e[3] if self.look(e[1], env) == e[2] else e[4], env, path, after_cut, after_raise)
        elif kind == 'if_ge':
            yield from self.run(e[3] if self.look(e[1], env) >= e[2] else e[4], env, path, after_cut, after_raise)

    def nested_tf(self, box, mode, head, wanted, path, once=False, start_cut=False, start_raise=False):
        """A nested (transform &box (read|take (head wanted)) ...), optionally under once.
        A nested firing rests on enough copies (allowance = stored - needed), not a pinned
        occurrence index; after its own take, only any accompanying read copy must remain."""
        since, atoms = len(self.steps), list(self.boxes[box])
        cid = self.next_cid()
        start_ev = ('tf_start', cid, box, head, wanted, since)
        scope = self.scopes[-1]
        self._mark(start_cut, start_raise)
        self.note(start_ev)
        cp = self.next_cp()
        tracker = CutTracker(scope, own_starts=(start_ev,))
        self.trackers.append(tracker)
        k = 0
        try:
            for atom in atoms:
                if cp <= scope.cut_to:
                    break
                if atom[0] == head and wanted in (None, atom[1]):
                    stored = self.boxes[box].count(atom)
                    if stored == 0:
                        k += 1
                        continue
                    prefix = tracker.snapshot()
                    fire_at = len(self.steps)
                    if mode == 'take':
                        # Own take consumes the 1 needed copy; 0 read copies remain afterwards.
                        ev = ('nested_chosen', box, head, wanted, fire_at, atom, None, cid, k)
                        cur = path + prefix + (ev,)
                        before = cur
                        cur = self.edit(cur, box, atom, -1, single=True)
                        if cur is not before:
                            self._mark(start_cut, start_raise)
                            self.note(cur[-1])
                    else:
                        # Needs 1 copy; others may remove up to stored - 1 copies.
                        ev = ('nested_chosen', box, head, wanted, fire_at, atom, stored - 1, cid, k)
                        cur = path + prefix + (ev,)
                    k += 1
                    yield atom[1], cur
                    if once:
                        return
        finally:
            self.trackers.remove(tracker)

    def later(self, box, atoms):
        """ATOMS as PeTTa meets them now: those that have left since come last."""
        here, left = Counter(self.boxes[box]), []
        for atom in atoms:
            if here[atom] > 0:
                here[atom] -= 1
                yield atom
            else:
                left.append(atom)
        yield from left

    def matched(self, box, head, wanted, since, atoms, path, start_cut=False, start_raise=False):
        """The space as it stood after the first SINCE steps held ATOMS."""
        cid = self.next_cid()
        start_ev = ('match_start', cid, box, head, wanted, since)
        scope = self.scopes[-1]
        self._mark(start_cut, start_raise)
        self.note(start_ev)
        cp = self.next_cp()
        tracker = CutTracker(scope, own_starts=(start_ev,))
        self.trackers.append(tracker)
        seen = Counter()
        k = 0
        try:
            for atom in atoms:
                if cp <= scope.cut_to:
                    break
                if head is None:
                    prefix = tracker.snapshot()
                    yield atom_value(atom), path + prefix + (('chosen', box, None, None, since, atom, seen[atom], cid, k),)
                    seen[atom] += 1
                    k += 1
                elif atom[0] == head and wanted in (None, atom[1]):
                    prefix = tracker.snapshot()
                    yield atom[1], path + prefix + (('chosen', box, head, wanted, since, atom, seen[atom], cid, k),)
                    seen[atom] += 1
                    k += 1
        finally:
            self.trackers.remove(tracker)

    def usable(self, path, part, did):
        """Whether what PART of the path has read still holds. A premise that DID
        something ran by the program of its time."""
        own = {event[1] for event in path if event[0] == 'step'}
        replaced = {event[2] for event in path if event[0] == 'sw' and event[2] is not None}
        left = {event[3] for event in path if event[0] == 'sw'}
        for event in part:
            if event[0] == 'prog_read':
                if not did and any(self.steps[i][0] == 'prog' and i not in own
                                   for i in range(event[1], len(self.steps))):
                    return False
            elif event[0] == 'cache_read':
                if any(at not in own for at in self.forgotten[event[1]:]):
                    return False
            elif event[0] == 'sr':
                key, version = event[1], event[2]
                if version not in replaced and version not in left and self.states[key][1] != version:
                    return False
            elif event[0] == 'nested_chosen':
                _, box, _, _, since, atom, allowance = event[:7]
                if allowance is None:
                    continue
                removed = 0
                for i in range(since, len(self.steps)):
                    step = self.steps[i]
                    if step[0] == 'prog' or step[:2] != (box, atom) or step[2] >= 0:
                        continue
                    if i in own:    # it has taken the copy away itself
                        break
                    removed -= step[2]
                    if removed > allowance:
                        return False
            elif event[0] == 'chosen':
                _, box, _, _, since, atom, before = event[:7]
                for i in range(since, len(self.steps)):
                    step = self.steps[i]
                    if step[0] == 'prog':
                        continue
                    b, changed, delta = step
                    if b != box or changed != atom or delta > 0:
                        continue
                    if i in own:
                        break
                    if -delta > before:
                        return False
                    before += delta
            elif event[0] == 'all':
                _, box, head, wanted, since = event[:5]
                for i in range(since, len(self.steps)):
                    step = self.steps[i]
                    if step[0] == 'prog':
                        continue
                    b, changed, _ = step
                    if b == box and i not in own:
                        if head is None:
                            return False
                        if changed[0] == head and wanted in (None, changed[1]):
                            return False
        return True

    def own_removal(self, path, box, atom, since, copies):
        """Whether the PATH itself took ATOM from BOX, which had so many COPIES at
        SINCE, before others had taken them all."""
        own = {event[1] for event in path if event[0] == 'step'}
        before = copies - 1
        for i in range(since, len(self.steps)):
            if self.steps[i][0] == 'prog' or self.steps[i][:2] != (box, atom) or self.steps[i][2] >= 0:
                continue
            if i in own:
                return True
            if -self.steps[i][2] > before:
                return False
            before += self.steps[i][2]
        return False

    def again_path(self, e, env, value):
        """Whether E gives VALUE now (and its fresh path), before it would write."""
        saved_scopes = self.scopes
        saved_trackers = self.trackers
        saved_future = self.future_trail_ranges
        saved_trail_len = len(self.trail)
        self.scopes = [CutScope()]
        self.trackers = []
        self.future_trail_ranges = []
        self.closed = True
        gen = None
        try:
            gen = self.run(e, env, (), False, False)
            for answer, ans_path in gen:
                if answer == value:
                    return True, ans_path
            return False, ()
        except (Refused, CaughtError):
            return False, ()
        finally:
            try:
                if gen is not None and hasattr(gen, 'close'):
                    gen.close()
            finally:
                self.closed = False
                self.scopes = saved_scopes
                self.trackers = saved_trackers
                self.future_trail_ranges = saved_future
                del self.trail[saved_trail_len:]
                del self.trail_seqs[saved_trail_len:]

    def again(self, e, env, value):
        return self.again_path(e, env, value)[0]

    def with_deeds(self, answers, one_by_one):
        """The ANSWERS of a premise, and whether its code had done something by
        then: what follows an answer is no part of it. HE's last premise gives all
        together, when all is done."""
        own = 0
        if not one_by_one:
            before = self.deeds
            found = list(answers)
            yield from ((value, after, self.deeds != before) for value, after in found)
            return
        while True:
            before = self.deeds
            try:
                value, after = next(answers)
            except StopIteration:
                return
            own += self.deeds - before
            yield value, after, own != 0

    def read_now(self, met):
        """The atoms of MET that are read, as they stand before a question."""
        return tuple((atom, len(self.steps), self.boxes['r'].count(atom)) for kind, atom in met if kind == 'read')

    def matches(self, rule, env=None, path=(), asked=(), met=(), since_let=(), read=()):
        """The matches of RULE: bindings, path, asked premises, stored claims, and when
        the atoms were READ that a question of the match can take away."""
        env = env or {}
        if not rule:
            yield env, path, asked, met, read
            return
        (kind, (tmode, tval), code_e), rest = rule[0], rule[1:]
        if kind != 'let':
            # A stored clause after a let reads 'r' as the preceding code left it,
            # checking multiplicity on the atom it picks; claims made since the last
            # let are rechecked together on entry to the next let (and all claims at firing).
            live_jobs = [a for a in self.boxes['r'] if a[0] == 'job']
            for atom in live_jobs:
                n = atom[1]
                new_met = met + ((kind, atom),)
                new_since = since_let + ((kind, atom),)
                same = tuple(claim for claim in new_met if claim[1] == atom)
                if tmode == 'var':
                    if has_multiplicity(self.boxes['r'], same):
                        yield from self.matches(rest, {**env, tval: n}, path, asked, new_met, new_since, read)
                else:
                    want = env[tval] if tmode == 'bind' else tval
                    if n == want and has_multiplicity(self.boxes['r'], same):
                        yield from self.matches(rest, env, path, asked, new_met, new_since, read)
            return
        if since_let and not has_multiplicity(self.boxes['r'], since_let):
            return
        read += self.read_now(since_let)
        # PeTTa goes on with an answer before it seeks the next. Each let
        # premise is its own cut scope.
        asked_at = len(self.steps)
        scope = CutScope(cut_parent=None)
        self.scopes.append(scope)
        answers = None
        try:
            answers = self.run(code_e, env, path, False)
            for value, after, did in self.with_deeds(answers, petta or bool(rest)):
                saved = scope.active_cut
                scope.active_cut = False
                self.scopes.pop()
                try:
                    reads = (('prog_read', asked_at),) + after[len(path):]
                    yield from self.matches(rest, {**env, tval: value}, after,
                                            asked + ((code_e, env, value, reads, did),), met, (), read)
                finally:
                    self.scopes.append(scope)
                    scope.active_cut = saved
        finally:
            try:
                if answers is not None and hasattr(answers, 'close'):
                    answers.close()
            finally:
                self.scopes.pop()
                scope.active_cut = False


def prefix_matches(clauses, initial_jobs, env=None, met=()):
    env = env or {}
    if not clauses:
        yield env, met
        return
    (kind, (tmode, tval), _), rest = clauses[0], clauses[1:]
    for atom in initial_jobs:
        n = atom[1]
        if tmode == 'var':
            yield from prefix_matches(rest, initial_jobs, {**env, tval: n}, met + ((kind, atom),))
        else:
            want = env[tval] if tmode == 'bind' else tval
            if n == want:
                yield from prefix_matches(rest, initial_jobs, env, met + ((kind, atom),))


def rule_vars(rule):
    return [tval for _, (tmode, tval), _ in rule if tmode == 'var']


def expected(case):
    rule, functions, boxes, cached_fns = case
    world = World(functions, boxes, cached_fns)
    world.start = {b: list(atoms) for b, atoms in boxes.items()}
    first_let = next(i for i, (kind, _, _) in enumerate(rule) if kind == 'let')
    prefix, rest = rule[:first_let], rule[first_let:]
    initial_jobs = [a for a in boxes['r'] if a[0] == 'job']
    out_vars = rule_vars(rule)
    used, refused = [], 0
    for begun_env, begun_met in prefix_matches(prefix, initial_jobs):
        if begun_met and (not has_multiplicity(initial_jobs, begun_met)
                          or not has_multiplicity(world.boxes['r'], begun_met)):
            continue
        found, world.read = [], {}
        for match in world.matches(rest, begun_env, (), (), begun_met, (), world.read_now(begun_met)):
            found.append(match)
            if len(found) > 60:
                raise TooLarge
        for env, path, asked, met, read in found:
            # one that a pattern has met after the last let has not been taken away since
            left = {atom for atom, since, copies in read if not world.own_removal(path, 'r', atom, since, copies)}
            late = Counter(atom for kind, atom in met if kind == 'read') - Counter(atom for atom, _, _ in read)
            gone = {atom for atom, _, _ in read} - left - set(late)
            if not has_multiplicity(world.boxes['r'], met, gone) or \
                    not all(world.usable(path, reads, did) or not did and world.again(*question)
                            for *question, reads, did in asked):
                refused += 1
                continue
            for kind, atom in met:
                if kind == 'take':
                    world.take_r(atom)
            used.append(tuple(env[v] for v in out_vars))
    return used, {c: world.states[(0, c)][0] for c in 'ab'}, \
        {b: Counter(world.boxes[b]) for b in BOXES}, refused


def condition(k, rule):
    parts = []
    for kind, (_, tval), code_e in rule:
        if kind == 'let':
            parts.append(f'(let {tval} {show(k, code_e)})')
        else:
            parts.append(f'({kind} (job {tval}))')
    out_vars = rule_vars(rule)
    return f'(, {" ".join(parts)}) (done ({" ".join(out_vars)}))'


def program(k, case):
    rule, functions, boxes, cached_fns = case
    lines = []
    held = []
    for b in BOXES:
        atoms = boxes[b]
        if b == 'p':
            item, mark = heads(k, b)
            lines += [f"({item if head == 'item' else mark} {n})" for head, n in atoms]
            held.append(f'(collapse (superpose ((match &self ({item} $n) (item $n)) (match &self ({mark} $n) (mark $n)))))')
            continue
        lines.append(f'!(bind! &{b}{k} (new-space))')
        lines += [f'!(add-atom &{b}{k} ({head} {n}))' for head, n in atoms]
        held.append(f'(collapse (get-atoms &{b}{k}))')
    for c in 'ab':
        lines.append(f'!(change-state! {c}{k} 0)' if petta else f'!(bind! &{c}{k} (new-state 0))')
    for i, (parameters, bodies) in enumerate(functions):
        lines += [f'(= ({" ".join([f"f{k}x{i}"] + parameters)}) {show(k, body)})' for body in bodies]
    for i, (ckind, src, _warm) in enumerate(cached_fns):
        if src[0] == 'state':
            body = f'(+ $x (get-state {src[1]}{k}))'
        elif src[0] == 'count':
            b = src[1]
            h = heads(k, b)[0]
            body = f'(+ $x (length (collapse (match {box_name(k, b)} ({h} $y) $y))))'
        else:
            b = src[1]
            h = heads(k, b)[0]
            body = f'(match {box_name(k, b)} ({h} $y) (+ $x $y))'
        lines.append(f'(= (c{k}x{i} $x) {body})')
        if ckind == 'memo':
            lines.append(f'!(memoize c{k}x{i})')
        else:
            lines.append(f'!(tabled (c{k}x{i} $x))')
    for i, (_ckind, _src, warm) in enumerate(cached_fns):
        if warm:
            lines.append(f'!(collapse (c{k}x{i} 1))')
    lines.append(f'!(answers{k} (collapse (transform &r{k} {condition(k, rule)})))')
    a, b = (f'a{k}', f'b{k}') if petta else (f'&a{k}', f'&b{k}')
    lines.append(f'!(states{k} ((get-state {a}) (get-state {b})))')
    lines.append(f'!(boxes{k} ({" ".join(held)}))')
    return '\n'.join(lines)


def read(text):
    stack = [[]]
    for t in re.findall(r'[()]|[^\s()]+', text):
        if t == '(':
            stack.append([])
        elif t == ')':
            done = tuple(stack.pop())
            stack[-1].append(done)
        else:
            stack[-1].append(int(t) if re.fullmatch(r'-?\d+', t) else t)
    return stack[0][0] if stack[0] else None


PETTA_HEAD = '''!(import! &self (library lib_transform))
!(import! &self (library lib_memo))
!(import! &self (library lib_tabling))
(= (tick $c) (let $n (get-state $c) (let $_ (change-state! $c (+ $n 1)) (+ $n 1))))
(= (after $done $x) $x)
(= (plus $x $y) (+ $x $y))
(= (atom-val $a) (case $a (((item $x) $x) ((mark $x) $x) ((job $x) $x) ($_ 1))))
'''

HE_HEAD = '''!(import! &self (library lib_transform))
(= (tick $c) (let $n (get-state $c) (let $_ (change-state! $c (+ $n 1)) (+ $n 1))))
(= (after $done $x) $x)
(= (plus $x $y) (+ $x $y))
(= (atom-val ($h $x)) $x)
'''

def onces(node):
    """The places of NODE where HE's once can rest on all that was asked in it."""
    if isinstance(node, (tuple, list)):
        if isinstance(node, tuple) and node and (node[0] == 'once' or node[0] == 'tf' and node[-1] == 'outer'):
            yield id(node)
        for part in node:
            yield from onces(part)


def as_the_engine(case, got, final, atoms):
    """What the model says.  HE's once can rest on all that was asked in it, and not only
    on its first answer: then a firing can be missing, and none is wrong.  Both count,
    at each once by itself.  In a step a cached function can be one like the others, and a
    firing can be missing then, too."""
    global rests_on_all, asked_anew
    said = expected(case)
    if petta:
        have = Counter(map(str, got))
        if not steps or have == Counter(map(str, said[0])):
            return said
        asked_anew = True
        try:
            anew = expected(case)
        except TooLarge:
            return said
        finally:
            asked_anew = False
        want = Counter(map(str, anew[0]))
        return said if have - want else anew if have == want else (got, final, atoms, 0)
    here = Counter(map(str, got)), final, atoms
    places = sorted(set(onces(case[:2])))[:6]
    for some in range(1, 2 ** len(places)):
        if (Counter(map(str, said[0])), *said[1:3]) == here:
            break
        rests_on_all = {place for k, place in enumerate(places) if some >> k & 1}
        try:
            other = expected(case)
        finally:
            rests_on_all = ()
        if (Counter(map(str, other[0])), *other[1:3]) == here:
            return other
    return said


def main():
    global petta
    engine, lang, first, count, per_file, out = (
        sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), Path(sys.argv[6]))
    out.mkdir(parents=True, exist_ok=True)
    petta = lang == 'petta'
    head = PETTA_HEAD if petta else HE_HEAD
    wrong = missing = other = skipped = checked = fired = refused = 0
    seeds = list(range(first, first + count))
    for start in range(0, len(seeds), per_file):
        batch = []
        for k in seeds[start:start + per_file]:
            case = generate(k)
            try:
                batch.append((k, case, expected(case)))
            except TooLarge:
                skipped += 1
        path = out / f'{lang}{start + first}.metta'
        path.write_text(head + '\n'.join(program(k, c) for k, c, _ in batch) + '\n')
        profile = [] if petta else ['--profile', 'extended']
        try:
            p = subprocess.run([engine, '--lang', lang, *profile, str(path)], capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired:
            print('TIME LIMIT', path)
            other += len(batch)
            continue
        values = {}
        for line in p.stdout.splitlines():
            if not petta and line.startswith('['):
                line = line[1:-1]
            m = re.match(r'\((answers|states|boxes)(\d+) ', line)
            if m:
                values[m[1], int(m[2])] = read(line)[1]
        for k, case, (used, states, boxes, no) in batch:
            checked += 1
            refused += no
            try:
                got = [a[1] for a in values['answers', k]]
                final = dict(zip('ab', values['states', k]))
                atoms = {b: Counter(x) for b, x in zip(BOXES, values['boxes', k])}
            except (KeyError, IndexError, TypeError):
                other += 1
                print('NO ANSWER', k, path, p.stderr[-200:])
                continue
            fired += len(got)
            used, states, boxes, _ = as_the_engine(case, got, final, atoms)
            have, want = Counter(map(str, got)), Counter(map(str, used))
            if (final, atoms) != (states, boxes):
                other += 1
                print('OTHER STATE', k, path, '\n ', condition(k, case[0]), '\n  engine', got, final, atoms,
                      '\n  model ', used, states, boxes)
            elif have - want:
                wrong += 1
                print('STALE ANSWER', k, path, '\n ', condition(k, case[0]), '\n  engine', got, '\n  model ', used)
            elif want - have:
                missing += 1
                print('MISSING ANSWER', k, path, '\n ', condition(k, case[0]), '\n  engine', got, '\n  model ', used)
    print(f'{lang}: {checked} rules, {fired} matches fired, {refused} refused by the model, {skipped} too large; '
          f'{wrong} with a stale answer, {missing} with one missing, {other} otherwise different')
    sys.exit(wrong + missing + other > 0 or fired == 0)


if __name__ == '__main__':
    main()
