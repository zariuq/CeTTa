"""The package for Lean's C interface.

Its contracts are compared with the ownership that Lean's own declarations state, function by
function. Programs against the interface are accepted or refused at the right line, and linked
with the runtime library of the toolchain: an accepted one leaves no object behind, and a
planted mistake shows in the number of live objects or in a sanitizer's report."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT / 'packages/lean'

# The parts of Lean's library that declare the functions of the headers, few enough at a time
# to be read with little memory.
PARTS = [
    ['Init', 'Std'],
    ['Lean.Environment', 'Lean.Expr', 'Lean.Level', 'Lean.Util.InstantiateLevelParams'],
    ['Lean.Meta.SynthInstance', 'Lean.Meta.WHNF', 'Lean.Meta.InferType', 'Lean.Meta.ExprDefEq', 'Lean.Meta.LevelDefEq',
     'Lean.MetavarContext', 'Lean.Util.FindExpr', 'Lean.Util.ReplaceExpr'],
    ['Lean.ImportingFlag', 'Lean.Util.Path', 'Lean.Shell'],
]

# Where the C function and its Lean declaration say different things about ownership.
DISAGREE = {
    'lean_is_scalar': 'Lean does not mark the argument as borrowed; C takes no share of it',
    'lean_string_get_byte_fast': 'Lean does not mark the position as borrowed; one within a string is never counted',
    'lean_string_utf8_set': 'one of two Lean declarations does not mark the position as borrowed',
    'lean_array_get_borrowed': 'one of two arguments lends the result, which no contract can say',
}

# Functions of lean.h whose own bodies keep a share that their declarations hand to them. Their
# argument is a number or the unit value, for which nothing is owed.
KEEP_A_NUMBER = set('''lean_get_max_ctor_num_objs lean_get_max_ctor_scalars_size lean_get_usize_size
    lean_get_max_ctor_tag lean_version_get_major lean_version_get_minor lean_version_get_patch
    lean_version_get_is_release lean_version_get_special_desc lean_system_platform_target
    lean_internal_is_stage0 lean_manual_get_root lean_hashmap_mk_idx lean_hashset_mk_idx'''.split())

# name: (source, extra contracts, driver). A driver uses the function and returns whether it answered rightly.
ACCEPTED = {
    'first': (
        'lean_obj_res first(b_lean_obj_arg pair) { lean_object *x = lean_ctor_get(pair, 0); lean_inc(x); return x; }', '',
        'lean_object *p = two(text("a"), text("b")), *x = first(p); lean_dec(p); return is(x, "a");'),
    'exchange': (
        '''lean_obj_res exchange(lean_obj_arg pair) {
    lean_object *a = lean_ctor_get(pair, 0), *b = lean_ctor_get(pair, 1);
    lean_inc(a); lean_inc(b); lean_dec(pair);
    lean_object *r = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(r, 0, b); lean_ctor_set(r, 1, a);
    return r;
}''', '', 'lean_object *p = exchange(two(text("a"), text("b"))), *x = first(p); lean_dec(p); return is(x, "b");'),
    'update': (
        '''/* in place where nobody else holds the pair, as compiled Lean code does it */
lean_obj_res update(lean_obj_arg pair, lean_obj_arg v) {
    if (lean_is_exclusive(pair)) { lean_ctor_release(pair, 0); lean_ctor_set(pair, 0, v); return pair; }
    lean_object *b = lean_ctor_get(pair, 1); lean_inc(b); lean_dec(pair);
    lean_object *r = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(r, 0, v); lean_ctor_set(r, 1, b);
    return r;
}''', '', '''lean_object *p = two(text("a"), text("b")), *q = update(p, text("c")); if (p != q) return 0;
    lean_inc(q); lean_object *r = update(q, text("d")), *x = first(q), *y = first(r); int apart = r != q;
    lean_dec(q); lean_dec(r); return apart & is(x, "c") & is(y, "d");'''),
    'sum': (
        '''lean_obj_res sum(b_lean_obj_arg numbers) {
    lean_object *total = lean_box(0);
    for (size_t i = 0, n = lean_array_size(numbers); i < n; i++) {
        lean_object *next = lean_nat_add(total, lean_array_get_core(numbers, i));
        lean_dec(total); total = next;
    }
    return total;
}''', '', '''lean_object *a = lean_mk_empty_array();
    a = lean_array_push(a, lean_cstr_to_nat("100000000000000000000")); a = lean_array_push(a, lean_box(5));
    lean_object *r = sum(a), *s = lean_cstr_to_nat("100000000000000000005"); int same = lean_nat_dec_eq(r, s);
    lean_dec(a); lean_dec(r); lean_dec(s); return same;'''),
    'select': (
        '''/* the components of a list that satisfy a Lean predicate */
lean_obj_res select_list(b_lean_obj_arg p, b_lean_obj_arg list) {
    lean_object *r = lean_mk_empty_array();
    while (!lean_is_scalar(list)) {
        lean_object *x = lean_ctor_get(list, 0);
        list = lean_ctor_get(list, 1);
        lean_inc(p); lean_inc(x);
        lean_object *answer = lean_apply_1(p, x);
        size_t chosen = lean_unbox(answer);
        lean_dec(answer);
        if (!chosen) continue;
        lean_inc(x); r = lean_array_push(r, x);
    }
    return r;
}''', '', '''lean_object *p = lean_alloc_closure((void *)long_text, 1, 0);
    lean_object *l = cons(text("aa"), cons(text("b"), cons(text("cc"), lean_box(0)))), *r = select_list(p, l);
    size_t n = lean_array_size(r); lean_dec(r); lean_dec(l); lean_dec(p); return n == 2;'''),
    'instantiate': (
        '''/* terms: 0 a variable by number, 1 an application, 2 an abstraction with a stored flag, 3 a constant */
lean_obj_res instantiate(b_lean_obj_arg e, b_lean_obj_arg v, size_t depth) {
    switch (lean_obj_tag(e)) {
    case 0:
        if (lean_unbox(lean_ctor_get(e, 0)) == depth) { lean_inc(v); return v; }
        lean_inc(e); return e;
    case 1: {
        lean_object *f = instantiate(lean_ctor_get(e, 0), v, depth), *a = instantiate(lean_ctor_get(e, 1), v, depth);
        lean_object *r = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(r, 0, f); lean_ctor_set(r, 1, a);
        return r;
    }
    case 2: {
        lean_object *body = instantiate(lean_ctor_get(e, 0), v, depth+1), *r = lean_alloc_ctor(2, 1, 1);
        lean_ctor_set(r, 0, body); lean_ctor_set_uint8(r, sizeof(void *), lean_ctor_get_uint8(e, sizeof(void *)));
        return r;
    }
    default: lean_inc(e); return e;
    }
}''', '', 'return 1;'),
    'whnf': (
        '''/* consumes the term, as a function does that Lean declares without @& */
lean_obj_res whnf(lean_obj_arg e) {
    while (lean_obj_tag(e) == 1) {
        lean_object *f = lean_ctor_get(e, 0), *a = lean_ctor_get(e, 1);
        lean_inc(f); f = whnf(f);
        if (lean_obj_tag(f) != 2) { lean_dec(f); break; }
        lean_object *next = instantiate(lean_ctor_get(f, 0), a, 0);
        lean_dec(f); lean_dec(e); e = next;
    }
    return e;
}''', '', '''lean_object *id = term(2, variable(0), NULL), *k = term(2, term(2, variable(1), NULL), NULL);
    lean_object *e = term(1, term(1, k, term(1, id, term(3, text("c"), NULL))), term(3, text("d"), NULL)), *r = whnf(e);
    if (lean_obj_tag(r) != 3) return 0;
    lean_object *n = first(r); lean_dec(r); return is(n, "c");'''),
    'note': (
        '''/* what a BaseIO function returns may be a number, and what an IO function returns is an object */
LEAN_EXPORT lean_tagged_res other_note(void);
LEAN_EXPORT lean_object_res other_open(b_lean_obj_arg name);
int note(b_lean_obj_arg name) {
    lean_dec(other_note());
    (void)other_note();
    lean_object *result = other_open(name);
    int ok = lean_io_result_is_ok(result);
    lean_dec_ref(result);
    return ok;
}''', '(foreign other_note (obligation "Keeps the ownership that its declaration states."))'
        ' (foreign other_open (obligation "Keeps the ownership that its declaration states."))',
        'lean_object *n = text("a"); int ok = note(n); lean_dec(n); return ok;'),
    'greet': (
        '''lean_obj_res greet(b_lean_obj_arg name) {
    if (lean_string_size(name) == 1 || lean_string_cstr(name)[0] == ' ') return lean_mk_string("?");
    lean_object *r = lean_string_append(lean_mk_string("hello "), name);
    return lean_string_push(r, '!');
}''', '', 'lean_object *n = text("you"), *r = greet(n); lean_dec(n); return is(r, "hello you!");'),
    'io': (
        '''lean_obj_res io(lean_obj_arg x) {
    lean_object *r = lean_io_result_mk_ok(x);
    if (!lean_io_result_is_ok(r)) return r;
    lean_object *v = lean_io_result_get_value(r); lean_inc(v); lean_dec_ref(r);
    return v;
}''', '', 'return is(io(text("a")), "a");'),
    'lend_and_give': (
        '''/* lends two arguments on to a Lean function, which takes all of its own */
LEAN_EXPORT lean_obj_res other_add_decl(lean_obj_arg env, size_t beats, size_t depth, lean_obj_arg decl, lean_obj_arg cancel);
LEAN_EXPORT lean_obj_res lean_elab_add_decl(lean_obj_arg env, size_t beats, size_t depth, b_lean_obj_arg decl, b_lean_obj_arg cancel) {
    lean_inc(decl); lean_inc(cancel);
    return other_add_decl(env, beats, depth, decl, cancel);
}''', '(foreign other_add_decl (obligation "Keeps the ownership that its declaration states."))',
        '''lean_object *d = text("d"), *r = lean_elab_add_decl(text("e"), 0, 0, d, lean_box(0));
    return is(r, "e") & is(d, "d");'''),
    'messages': (
        '''static const char *const kinds[] = {"axiom", "definition", "theorem"};
lean_obj_res kind(b_lean_obj_arg d) {
    unsigned t = lean_is_scalar(d) ? 0 : lean_obj_tag(d);
    if (t < 3) return lean_mk_string(kinds[t]);
    char text[32] = "";
    snprintf(text, sizeof text, "kind %u", t);
    return lean_mk_string(text);
}''', '(foreign snprintf (buffer 0) (variadic-read) (obligation "Writes at most as many bytes as its second argument says and keeps nothing."))',
        'lean_object *d = term(7, text("d"), NULL), *r = kind(d); lean_dec(d); return is(r, "kind 7") & is(kind(lean_box(0)), "axiom");'),
}

LEAK, STOP = 'leak', 'sanitizer'
# name: (source with /*!*/ at the refused line, message, driver, what the runtime library shows)
REFUSED = {
    'leak_on_one_branch': (
        '''lean_obj_res f(lean_obj_arg x) {
    if (lean_obj_tag(x) == 1)
        return lean_box(1); /*!*/
    lean_dec(x);
    return lean_box(0);
}''', 'x is not released or handed on', 'return lean_unbox(f(term(1, text("a"), text("b")))) == 1;', LEAK),
    'leak_of_an_intermediate_value': (
        '''uint8_t f(b_lean_obj_arg a, b_lean_obj_arg b) {
    return lean_nat_dec_lt(a, lean_nat_succ(b)); /*!*/
}''', 'nothing names its object',
        'lean_object *a = big(), *b = big(); int r = f(a, b); lean_dec(a); lean_dec(b); return r;', LEAK),
    'double_release': (
        '''void f(lean_obj_arg x) {
    lean_dec(x);
    lean_dec(x); /*!*/
}''', 'uninitialized or moved', 'f(text("a")); return 1;', STOP),
    'use_after_consumption': (
        '''unsigned f(lean_obj_arg x) {
    lean_object *r = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(r, 0, x); lean_dec(r);
    return lean_obj_tag(x); /*!*/
}''', 'uninitialized or moved', 'f(text("a")); return 1;', STOP),
    'plain_value_released_as_an_object': (
        '''/* a BaseIO function returns its value, here the unit value, and no result object */
LEAN_EXPORT lean_obj_res other_note(void);
void f(void) {
    lean_object *result = other_note();
    lean_dec_ref(result); /*!*/
}''', 'result may be no counted object, and lean_dec_ref does not test for that', 'f(); return 1;', STOP),
    'plain_value_tested_as_a_result': (
        '''/* the same mistake one step earlier, with the declaration that Lean gives */
LEAN_EXPORT lean_tagged_res other_note(void);
int f(void) {
    lean_object *result = other_note();
    int ok = lean_io_result_is_ok(result); /*!*/
    lean_dec(result);
    return ok;
}''', 'result is no counted object here, and lean_io_result_is_ok reads it as one', 'return f();', STOP),
    'plain_value_under_a_declaration_by_hand': (
        '''LEAN_EXPORT lean_obj_res other_note(void);
int f(void) {
    lean_object *result = other_note();
    int ok = lean_io_result_is_ok(result); /*!*/
    lean_dec(result);
    return ok;
}''', 'result may be no counted object, and lean_io_result_is_ok does not test for that', 'return f();', STOP),
    'plain_value_known_from_the_header': (
        '''extern lean_obj_res lean_enable_initializer_execution(void);
void f(void) {
    lean_object *result = lean_enable_initializer_execution();
    lean_dec_ref(result); /*!*/
}''', 'result is no counted object here, and lean_dec_ref reads it as one', '', ''),
    'number_returned_for_an_object': (
        '''LEAN_EXPORT lean_obj_res lean_kernel_whnf(lean_obj_arg env, lean_obj_arg lctx, lean_obj_arg e) {
    lean_dec(env); lean_dec(lctx); lean_dec(e);
    return lean_box(0); /*!*/
}''', 'the result is no counted object, and its contract promises one', '', ''),
    'number_read_as_an_object': (
        '''unsigned f(lean_obj_arg x) {
    if (lean_is_scalar(x)) return lean_ptr_tag(x); /*!*/
    lean_dec_ref(x);
    return 0;
}''', 'x is no counted object here, and lean_ptr_tag reads it as one', 'return f(lean_box(1)) == 1;', STOP),
    'field_after_its_object': (
        '''unsigned f(lean_obj_arg pair) {
    lean_object *x = lean_ctor_get(pair, 0);
    lean_dec(pair);
    return lean_obj_tag(x); /*!*/
}''', 'uninitialized or moved', 'f(two(text("a"), text("b"))); return 1;', STOP),
    'returned_without_inc': (
        '''lean_obj_res f(b_lean_obj_arg pair) {
    lean_object *x = lean_ctor_get(pair, 0);
    return x; /*!*/
}''', 'x is only borrowed here', 'lean_object *p = two(text("a"), text("b")); lean_dec(f(p)); lean_inc(lean_ctor_get(p, 0)); return 1;', STOP),
    'kept_without_inc': (
        '''lean_obj_res f(b_lean_obj_arg x) {
    lean_object *r = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(r, 0, x); /*!*/
    return r;
}''', 'x is only borrowed here', 'lean_object *x = text("a"); lean_dec(f(x)); lean_dec(x); return 1;', STOP),
    'lent_where_owned_is_wanted': (
        '''LEAN_EXPORT lean_obj_res other_add_decl(lean_obj_arg env, size_t beats, size_t depth, lean_obj_arg decl, lean_obj_arg cancel);
LEAN_EXPORT lean_obj_res lean_elab_add_decl(lean_obj_arg env, size_t beats, size_t depth, b_lean_obj_arg decl, b_lean_obj_arg cancel) {
    return other_add_decl(env, beats, depth, decl, cancel); /*!*/
}''', 'decl is only borrowed here',
        'lean_object *d = text("d"); lean_dec(lean_elab_add_decl(text("e"), 0, 0, d, lean_box(0))); lean_dec(d); return 1;', STOP),
    'written_while_shared': (
        '''lean_obj_res f(lean_obj_arg pair, lean_obj_arg v) {
    lean_ctor_set(pair, 0, v); /*!*/
    return pair;
}''', 'pair may be shared', 'lean_dec(f(two(text("a"), text("b")), text("c"))); return 1;', LEAK),
    'definition_against_the_header': (
        '''LEAN_EXPORT lean_obj_res lean_elab_add_decl(lean_obj_arg env, size_t beats, size_t depth, lean_obj_arg decl, lean_obj_arg cancel) { /*!*/
    lean_dec(decl); lean_dec(cancel); return env;
}''', 'two declarations state its ownership differently', '', ''),
    'the_representation': (
        '''lean_object *f(b_lean_obj_arg x) {
    return lean_ctor_obj_cptr(x)[0]; /*!*/
}''', 'call requires a checked body or an explicit foreign obligation', '', ''),
}

# Shares that a contract states by hand, where the declaration has bare pointers: the wrapper is
# checked against the contract and runs with the runtime library.
def by_hand():
    out = {}
    for n in range(1, 17):
        given = ''.join(f' lean_inc(a{i});' for i in range(n))
        parameters = ', '.join(f'b_lean_obj_arg a{i}' for i in range(n))
        out[f'apply_{n}'] = (
            f'lean_obj_res apply_{n}(b_lean_obj_arg f, {parameters}) {{ lean_inc(f);{given}'
            f' return lean_apply_{n}(f, {", ".join(f"a{i}" for i in range(n))}); }}',
            f'lean_object *f = lean_alloc_closure((void *)last_of_{n}, {n}, 0), *x = text("x"), *y = text("y"),'
            f' *r = apply_{n}(f, {", ".join(["x"]*(n-1)+["y"])}); lean_dec(f); lean_dec(x); return (r == y) & is(r, "y") & is(y, "y");')
    out['panic'] = (
        'lean_obj_res panic(b_lean_obj_arg v, b_lean_obj_arg m) { lean_inc(v); lean_inc(m); lean_object *r = lean_panic_fn(v, m);'
        ' lean_inc(m); lean_dec(r); return lean_panic_fn_borrowed(v, m); }',
        'lean_object *v = text("v"), *m = text("the test reports this message twice"); int r = is(panic(v, m), "v"); lean_dec(v); lean_dec(m); return r;')
    for name in ('add', 'sub', 'mul', 'div', 'mod', 'land', 'lor', 'xor'):
        out[f'big_{name}'] = (
            f'lean_obj_res big_{name}(b_lean_obj_arg a, b_lean_obj_arg b) {{ return lean_nat_big_{name}(a, b); }}',
            f'lean_object *a = big(), *b = big(), *r = big_{name}(a, b); lean_dec(a); lean_dec(b); lean_dec(r); return 1;')
    for name in ('add', 'sub', 'mul', 'div', 'mod', 'ediv', 'emod'):
        out[f'int_big_{name}'] = (
            f'lean_obj_res int_big_{name}(b_lean_obj_arg a, b_lean_obj_arg b) {{ return lean_int_big_{name}(a, b); }}',
            f'lean_object *a = lean_cstr_to_int("-100000000000000000000"), *b = lean_cstr_to_int("300000000000000000000"),'
            f' *r = int_big_{name}(a, b); lean_dec(a); lean_dec(b); lean_dec(r); return 1;')
    out['big_succ'] = ('lean_obj_res big_succ(b_lean_obj_arg a) { return lean_nat_big_succ(a); }',
                       'lean_object *a = big(), *r = big_succ(a); lean_dec(a); lean_dec(r); return 1;')
    out['big_compare'] = (
        'int big_compare(b_lean_obj_arg a, b_lean_obj_arg b) {'
        ' return lean_nat_big_eq(a, b)+lean_nat_big_le(a, b)+lean_nat_big_lt(a, b); }',
        'lean_object *a = big(), *b = big(); int n = big_compare(a, b); lean_dec(a); lean_dec(b); return n == 2;')
    out['arrays'] = (
        '''lean_obj_res arrays(b_lean_obj_arg x) {
    lean_object *a = lean_mk_empty_array_with_capacity(lean_box(2));
    lean_inc_n(x, 3);
    a = lean_array_push(a, x); a = lean_array_push(a, x);
    a = lean_array_uset(a, 0, x); a = lean_array_uswap(a, 0, 1); a = lean_array_pop(a);
    lean_object *y = lean_array_uget(a, 0), *z = lean_array_get(lean_box(0), a, lean_box(0));
    lean_dec(y); lean_dec(z);
    lean_inc(x); a = lean_array_set(a, lean_box(0), x);
    return lean_array_to_list(a);
}''', 'lean_object *x = text("x"), *l = arrays(x), *h = first(l); lean_dec(l); lean_dec(x); return is(h, "x");')
    return out


SUPPORT = r'''#include "cesta_lean.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern size_t live;
void lean_initialize_runtime_module(void);
static lean_object *text(const char *s) { return lean_mk_string(s); }
static lean_object *big(void) { return lean_cstr_to_nat("100000000000000000000"); }
static lean_object *term(unsigned tag, lean_object *a, lean_object *b) {
    lean_object *r = lean_alloc_ctor(tag, b ? 2 : 1, tag == 2);
    lean_ctor_set(r, 0, a);
    if (b) lean_ctor_set(r, 1, b);
    if (tag == 2) lean_ctor_set_uint8(r, sizeof(void *), 1);
    return r;
}
static lean_object *two(lean_object *a, lean_object *b) { return term(0, a, b); }
static lean_object *cons(lean_object *a, lean_object *b) { return term(1, a, b); }
static lean_object *variable(size_t n) { return term(0, lean_box(n), NULL); }
static int is(lean_object *s, const char *expected) {
    int r = !strcmp(lean_string_cstr(s), expected);
    lean_dec(s); return r;
}
/* a Lean function that takes a string and says whether it has more than one byte */
static lean_object *long_text(lean_object *s) { int r = lean_string_size(s) > 2; lean_dec(s); return lean_box(r); }
lean_object *other_add_decl(lean_object *env, size_t beats, size_t depth, lean_object *decl, lean_object *cancel) {
    (void)beats; (void)depth; lean_dec(decl); lean_dec(cancel); return env;
}
lean_object *other_note(void) { return lean_box(0); }
lean_object *other_open(lean_object *name) { lean_inc(name); return lean_io_result_mk_ok(name); }
'''

# The runtime library allocates through these. Their definitions here let a sanitizer see every object.
ALLOCATOR = r'''#include <lean/lean.h>
#include <stdlib.h>
size_t live;
static void *allocate(size_t size) { void *p = malloc(size); if (!p) abort(); ++live; return p; }
lean_object *lean_alloc_small_object_core(unsigned size) {
    lean_object *o = allocate(size); o->m_cs_sz = (unsigned short)size; return o;
}
void *mi_malloc(size_t size) { return allocate(size); }
void *mi_new_n(size_t count, size_t size) { return allocate(count*size); }
void mi_free(void *p) { if (p) --live; free(p); }
void mi_free_size(void *p, size_t size) { (void)size; mi_free(p); }
'''


def lean_toolchain(given):
    """The toolchain's directory, or None."""
    if given is None:
        lean = shutil.which('lean')
        found = subprocess.run([lean, '--print-prefix'], capture_output=True, text=True, cwd=ROOT) if lean else None
        if not found or found.returncode:
            return None
        given = Path(found.stdout.strip())
    return given if (given / 'include/lean/lean.h').is_file() else None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cesta', type=Path, default=ROOT / 'build/cesta')
    parser.add_argument('--toolchain', type=Path, help='a Lean toolchain; otherwise the one that the command lean names')
    parser.add_argument('--host', type=Path, metavar='HOST.C', help='also check this file under examples/host.c.ownership')
    args = parser.parse_args()
    toolchain = lean_toolchain(args.toolchain)
    if not toolchain:
        print('Lean package: SKIP (no Lean toolchain found)')
        return
    cesta = args.cesta.resolve()
    includes = ['-I', PACKAGE, '-I', toolchain / 'include']
    flags = ['-std=gnu11', '-Wall', '-Wextra', '-Wno-unused-parameter', '-U_FORTIFY_SOURCE', *includes]
    work = Path(tempfile.mkdtemp(prefix='lean-package-', dir=ROOT / 'build'))

    def run(command, **options):
        environment = {**os.environ, **options.pop('env', {})}
        return subprocess.run(list(map(str, command)), capture_output=True, text=True, env=environment, **options)

    def unit(name, source, items='', include='#include "cesta_lean.h"\n'):
        path = work / (name + '.c')
        path.write_text(include + source + '\n')
        path.with_name(path.name + '.ownership').write_text('(cesta ownership-unit/1 (check-unit) ' + items + ')\n')
        return path

    def check(path, cc='gcc', *more, env={}):
        return run([cesta, 'cc', '--cc', cc, *(more or ['-fsyntax-only']), *flags, path], env=env)

    def survey(path):
        """Every refused function of a unit with its first refusal."""
        record = path.with_suffix('.survey')
        result = check(path, env={'CESTA_OWNERSHIP_SURVEY': str(record)})
        assert result.returncode == 0 or 'ownership survey' in result.stderr, result.stderr[-3000:]
        return dict(line.split('\t')[1:] for line in record.read_text().splitlines()) if record.exists() else {}

    def declarations(*modules, path=''):
        result = run([toolchain / 'bin/lean', '--run', PACKAGE / 'declarations.lean', *modules], env={'LEAN_PATH': str(path)})
        assert result.returncode == 0, result.stderr[-3000:]
        found = []
        for line in result.stdout.splitlines():
            match = re.fullmatch(r'LEAN_EXPORT (\w+) (\w+)\((.*)\);  /\* (.*) \*/', line)
            assert match, line
            found.append((match[1], match[2], [] if match[3] == 'void' else match[3].split(', '), match[4]))
        return result.stdout, found

    try:
        # Lean's declarations against the headers and their contracts.
        parts = [declarations(*modules) for modules in PARTS]
        stated = list(dict.fromkeys((r, n, tuple(p), lean) for _, found in parts for r, n, p, lean in found))
        (work / 'stated.h').write_text(''.join(text for text, _ in parts))
        for cc in ('gcc', 'clang'):   # the headers and Lean agree on the C types
            path = unit('types', 'int main(void) { return 0; }', include='#include "cesta_lean.h"\n#include "stated.h"\n')
            result = run([cc, *flags, '-fsyntax-only', path])
            assert result.returncode == 0, result.stderr[-3000:]
        own = set()   # what the header itself declares is what Lean says, word for word
        for result_type, name, listed in re.findall(r'LEAN_EXPORT (\w+) (\w+)\(([^)]*)\);', (PACKAGE / 'cesta_lean.h').read_text()):
            types = tuple(' '.join(p.split()).rsplit(' ', 1)[0] for p in listed.split(',')) if listed != 'void' else ()
            assert (result_type, name, types) in {d[:3] for d in stated}, (name, [d for d in stated if d[1] == name])
            own.add(name)
        uses = ''.join(f'void *use{i} = (void *){name};\n' for i, (_, name, _, _) in enumerate(stated))
        path = unit('uses', uses, include='#include <math.h>\n#include "cesta_lean.h"\n')
        absent = set(re.findall(r"undeclared identifier '(\w+)'", run(['clang', *flags, '-ferror-limit=0', '-fsyntax-only', path]).stderr))
        shared = [d for d in stated if d[1] not in absent and d[1].startswith('lean_')]
        assert own <= {name for _, name, _, _ in shared}

        def wrappers(name, declared, promise=None):
            """One function per declaration, with its ownership, that only calls the C function."""
            source, items = [], []
            for i, (result, callee, parameters, _) in enumerate(declared):
                if result in ('lean_object_res', 'lean_tagged_res'):
                    result = 'lean_obj_res'
                if promise:
                    items.append(f'(function wrap{i} {promise})')
                listed = ', '.join(f'{t} a{j}' for j, t in enumerate(parameters)) or 'void'
                passed = ', '.join(f'a{j}' for j in range(len(parameters)))
                source.append(f'{result} wrap{i}({listed}) {{ return {callee}({passed}); }}')
                if result == 'b_lean_obj_res' and len(parameters) > 1:
                    items.append(f'(function wrap{i} (returns-borrow 0))')
            refusals = survey(unit(name, '\n'.join(source), ' '.join(items)))
            return {int(f[4:]): message for f, message in refusals.items()}
        refused = wrappers('wrappers', shared)
        assert {shared[i][1] for i in refused} == set(DISAGREE), {shared[i]: m for i, m in refused.items() if shared[i][1] not in DISAGREE}
        other = {'lean_obj_arg': 'b_lean_obj_arg', 'b_lean_obj_arg': 'lean_obj_arg'}
        flipped = [(result, name, [*parameters[:j], other[t], *parameters[j+1:]], lean)
                   for i, (result, name, parameters, lean) in enumerate(shared) if i not in refused
                   for j, t in enumerate(parameters) if t in other]
        unnoticed = [flipped[i] for i in set(range(len(flipped))) - set(wrappers('flipped', flipped))]
        assert not unnoticed, unnoticed[:5]

        # No contract calls a result certainly an object where Lean does not.
        either = [d for i, d in enumerate(shared) if i not in refused and d[0] in ('lean_obj_res', 'lean_tagged_res')]
        claimed = set(range(len(either))) - set(wrappers('claimed', either, '(returns-own lean object)'))
        assert not claimed, [either[i] for i in claimed]

        # The bodies in lean.h against the ownership that their own declarations state.
        contracts = (PACKAGE / 'cesta_lean.h.ownership').read_text()
        named = set(re.findall(r'\blean_\w+', contracts))
        header = (toolchain / 'include/lean/lean.h').read_text()
        bodies = [name for name, parameters in re.findall(r'^static inline (?:LEAN_ALWAYS_INLINE )?\w+ (lean_\w+)\(([^)]*)\) \{', header, re.M)
                  if name not in named and re.search(r'\b[bu]?_?lean_obj_arg\b', parameters) and '*' not in parameters]
        copy = work / 'bodies'
        copy.mkdir()
        shutil.copy(PACKAGE / 'cesta_lean.h', copy)
        (copy / 'cesta_lean.h.ownership').write_text(contracts.rstrip()[:-1] + '\n' + '\n'.join(f'(function {n})' for n in dict.fromkeys(bodies)) + ')\n')
        path = unit('bodies/unit', 'int nothing(void) { return 0; }')
        record = work / 'bodies.survey'
        result = run([cesta, 'cc', '--cc', 'gcc', '-std=gnu11', '-I', copy, '-I', toolchain / 'include', '-fsyntax-only', path],
                     env={'CESTA_OWNERSHIP_SURVEY': str(record)})
        assert 'ownership survey' in result.stderr, result.stderr[-3000:]
        found = dict(line.split('\t')[1:] for line in record.read_text().splitlines())
        kept = {n for n, message in found.items() if 'is not released or handed on' in message}
        assert kept == KEEP_A_NUMBER & set(bodies), kept ^ (KEEP_A_NUMBER & set(bodies))

        # A module of one's own: the declaration that a C file needs to call it.
        (work / 'Other.lean').write_text(
            'import Lean.Environment\nopen Lean\n@[export other_add_decl]\n'
            'def addDecl (env : Kernel.Environment) (_beats _depth : USize) (_decl : Declaration) (_cancel : Option IO.CancelToken) :\n'
            '    Except Kernel.Exception Kernel.Environment := .ok env\n'
            '@[extern "other_answer"] opaque answer (α : Type) (x : @& α) (n : UInt8) : Bool\n'
            '@[export other_note] def note : BaseIO Unit := pure ()\n'
            '@[export other_read] def read (name : String) : IO String := IO.FS.readFile name\n')
        result = run([toolchain / 'bin/lean', '-o', work / 'Other.olean', work / 'Other.lean'])
        assert result.returncode == 0, result.stdout + result.stderr
        assert declarations('Other', path=work)[0] == (
            'LEAN_EXPORT lean_object_res other_add_decl(lean_obj_arg, size_t, size_t, lean_obj_arg, lean_obj_arg);  /* addDecl */\n'
            'LEAN_EXPORT lean_object_res other_read(lean_obj_arg);  /* read */\n'
            'LEAN_EXPORT lean_tagged_res other_note(void);  /* note */\n'
            'LEAN_EXPORT uint8_t other_answer(b_lean_obj_arg, uint8_t);  /* answer */\n')

        # Programs.
        hand = by_hand()
        programs = {n: (s, d) for n, (s, _, d) in ACCEPTED.items()} | hand
        items = ' '.join(c for _, c, _ in ACCEPTED.values())
        source = '\n'.join(s for s, _ in programs.values())
        path = unit('programs', source, items, '#include <stdio.h>\n#include "cesta_lean.h"\n')
        sanitize = ['-g', '-O1', '-fsanitize=address', '-fno-pie', '-no-pie']
        library = ['-Wl,-z,muldefs', '-L', toolchain / 'lib/lean', '-L', toolchain / 'lib', '-Wl,--gc-sections',
                   '-Wl,--start-group', '-lleancpp', '-lLean', '-lStd', '-lInit', '-lleanrt', '-Wl,--end-group', '-lcadical',
                   '-Wl,-Bstatic', '-lc++', '-lc++abi', '-lgmp', '-luv', '-lssl', '-lcrypto', '-Wl,-Bdynamic',
                   '-lpthread', '-ldl', '-lrt', '-lm']
        closures = ''.join(
            f'static lean_object *last_of_{n}({", ".join(f"lean_object *a{i}" for i in range(n))}) {{'
            + ''.join(f' lean_dec(a{i});' for i in range(n-1)) + f' return a{n-1}; }}\n' for n in range(1, 17))
        prototypes = ''.join(p + ';\n' for p in re.findall(r'^((?:LEAN_EXPORT )?(?:lean_obj_res|int) \w+\([^;{]*\)) \{', source, re.M))

        def build(name, body, objects=(), cc='gcc'):
            driver = work / f'{name}.c'
            driver.write_text(SUPPORT + body)
            result = run([cc, *flags, '-Wno-unused-function', *sanitize, driver, work / 'allocator.c', *objects,
                          '-o', work / name, *library])
            assert result.returncode == 0, result.stderr[-3000:]
            return work / name
        (work / 'allocator.c').write_text(ALLOCATOR)
        for cc in ('gcc', 'clang'):
            result = check(path, cc, *sanitize[:-1], '-c', '-o', work / f'programs-{cc}.o')
            assert result.returncode == 0, (cc, result.stderr[-3000:])
            binary = build(f'run-{cc}', closures + prototypes +
                ''.join(f'static int test_{n}(void) {{ {d} }}\n' for n, (_, d) in programs.items()) +
                'int main(void) {\n    lean_initialize_runtime_module();\n    size_t before;\n' +
                ''.join(f'    before = live; if (!test_{n}() || live != before) {{ printf("{n}: %zu objects left\\n", live-before); return 1; }}\n'
                        for n in programs) + '    return 0;\n}\n', [work / f'programs-{cc}.o'], cc)
            result = run([binary], env={'ASAN_OPTIONS': 'detect_leaks=0'})   # the count tells
            assert result.returncode == 0, (cc, result.stdout, result.stderr[-3000:])
        for cc in ('gcc', 'clang'):
            for name, (text, message, _, _) in REFUSED.items():
                path = unit(f'{name}-{cc}', text, ' '.join(
                    f'(foreign {f} (obligation "Keeps the ownership that its declaration states."))'
                    for f in ('other_add_decl', 'other_note') if f in text))
                said = check(path, cc).stderr.split('\n')[0]
                line = 2 + text[:text.index('/*!*/')].count('\n')
                assert f'{path.name}:{line}: ' in said and message in said, (name, line, said)
        wrong = {n: c for n, c in REFUSED.items() if c[3]}
        separate = {n: re.sub(r'\b(f|lean_elab_add_decl)\(', rf'wrong_{n}(', c[0]) for n, c in wrong.items()}
        binary = build('wrong', '\n'.join(separate.values()) + '\n' + ''.join(
            f'static int run_{n}(void) {{ {re.sub(r"(?<![a-z_])(f|lean_elab_add_decl)[(]", rf"wrong_{n}(", d)} }}\n' for n, (_, _, d, _) in wrong.items()) +
            'int main(int n, char **name) {\n    lean_initialize_runtime_module();\n    size_t before = live;\n    int right = n == 2;\n' +
            ''.join(f'    if (!strcmp(name[1], "{n}")) right = run_{n}();\n' for n in wrong) +
            '    printf("%d objects left\\n", (int)(live-before));\n    return !right;\n}\n')
        for name, (_, _, _, expected) in wrong.items():
            result = run([binary, name], env={'ASAN_OPTIONS': 'detect_leaks=0'})
            seen = STOP if 'AddressSanitizer' in result.stderr else LEAK if result.returncode == 0 and '0 objects' not in result.stdout else 'nothing'
            assert seen == expected, (name, seen, result.returncode, result.stdout, result.stderr[-1500:])

        # A program that hosts Lean, named on the command line. Both files are copied, for a description
        # beside a source is read by every build of it.
        if args.host:
            folder = work / 'host'
            folder.mkdir()
            host = folder / 'host.c'
            shutil.copyfile(PACKAGE / 'examples/host.c.ownership', folder / 'host.c.ownership')
            text = args.host.read_text()
            without = re.sub(r'^    lean_inc\((?:decl|cancel)\);\n', '', text, flags=re.M)
            assert without != text
            call = 1 + without[:without.index('    return cetta_kernel_add_decl(')].count('\n')
            options = ['-O2', '-DKERNEL_VERSION="checked"', '-include', 'cesta_lean.h', '-fsyntax-only']
            for cc in ('gcc', 'clang'):
                host.write_text(text)
                result = check(host, cc, *options)
                assert result.returncode == 0, (cc, result.stderr[-2000:])
                host.write_text(without)
                said = check(host, cc, *options).stderr.split('\n')[0]
                assert f'host.c:{call}: ' in said and 'decl is only borrowed here' in said, (call, said)

        # The package in a project: pins, check, build and audit, and a mistake at its line.
        project = work / 'project'
        (project / 'src').mkdir(parents=True)
        shutil.copytree(PACKAGE, project / 'packages/lean')
        first = project / 'src/first.c'
        first.write_text('#include "cesta_lean.h"\n' + ACCEPTED['first'][0] + '\n')
        (project / 'src/first.c.ownership').write_text('(cesta ownership-unit/1 (check-unit))\n')
        (project / 'cesta.project').write_text(
            '(cesta project/1 (out "out")\n'
            '  (profile hosted (flags "-std=gnu11" "-O2"))\n'
            f'  (package lean (include "packages/lean" "{toolchain / "include"}") (headers "packages/lean/cesta_lean.h"))\n'
            '  (target first (kind archive) (profile hosted) (use lean) (sources "src/first.c")))\n')
        for command in (['lock', '--cc', 'gcc'], ['check', '--cc', 'gcc'], ['build', '--cc', 'gcc'], ['build', '--cc', 'clang']):
            result = run([cesta, *command], cwd=project)
            assert result.returncode == 0, (command, result.stdout, result.stderr[-2000:])
        audit = json.loads(run([cesta, 'audit', '--cc', 'gcc', '--json'], cwd=project).stdout)
        target, = audit['targets']
        assert audit['ok'] and [f['name'] for f in target['checked']] == ['first'], audit
        assert {'lean_ctor_get', 'lean_inc'} <= {f['name'] for f in target['unchecked']}, target['unchecked']
        first.write_text(first.read_text().replace(' lean_inc(x);', ''))
        report = json.loads(run([cesta, 'check', '--cc', 'gcc', '--json'], cwd=project).stdout)
        said = report['diagnostics'][0]
        assert (report['ok'], said['file'], said['line'], said['kind']) == (False, 'src/first.c', 2, 'permission-violation'), said
        print(f'Lean package: {len(shared)} Lean declarations of {len({d[1] for d in shared})} C functions, {len(DISAGREE)} functions '
              f'known to differ, {len(flipped)} changed marks noticed; {len(set(bodies))-len(found)} of {len(set(bodies))} bodies in lean.h '
              f'keep their declared ownership; {len(programs)} programs accepted and run without a leak, {len(REFUSED)} refused at their line, '
              f'{len(wrong)} of them seen to go wrong with the runtime library; gcc and clang'
              + (f'; {args.host.name} passes, and without its two shares for lent arguments it is refused at line {call}' if args.host else ''))
    finally:
        shutil.rmtree(work)


if __name__ == '__main__':
    main()
