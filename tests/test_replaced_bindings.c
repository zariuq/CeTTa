/* The shared store with contents that can be replaced, and marks on cycles. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "match.h"
#include "term_domain.h"
#include "term_graph.h"
#include "term_unify.h"
static int failed;
#define CHECK(c) ((c) ? (void)0 : (void)(failed = 1, printf("line %d: %s\n", __LINE__, #c)))

static int get(BindingsBuilder *b, Atom *var) {
    Atom *v = bindings_lookup_value_id(&b->current, var->var_id).skeleton;
    return v ? (int)v->ground.ival : -1;
}
static bool every(void *c, VarId var, uint32_t i) {
    (void)c, (void)var, (void)i;
    return true;
}
/* A lasting content is taken away, bound, replaced and forgotten in turn. */
static void replaced(Arena *pool, int mode, bool compact) {
    BindingsBuilder b;
    CettaFrameIdentity frame;
    CHECK(cetta_frame_identity_acquire(&frame) && bindings_builder_init(&b, NULL));
    CHECK(bindings_builder_open_lasting_frame(&b, frame));
    Atom *x = atom_var_with_id(pool, "X", var_epoch_id(var_id_from_base(1u), frame));
    CHECK(bindings_builder_replace_for_good(&b, x, atom_int(pool, 11)));
    uint32_t mark = bindings_builder_save(&b);
    BindingsBuilderWriteMark before = bindings_builder_write_mark(&b);
    CHECK(bindings_builder_unbind(&b, x->var_id));
    int now = -1;
    if (mode >= 1)
        CHECK(bindings_builder_add_var_fresh(&b, x, atom_int(pool, now = 22)));
    if (mode == 2)
        CHECK(bindings_builder_replace_for_good(&b, x, atom_int(pool, now = 33)));
    if (mode == 3)
        CHECK(bindings_builder_forget_writes(&b, before, bindings_builder_write_mark(&b), every,
                                             NULL));
    if (mode == 4)
        CHECK(bindings_builder_replace_for_good(&b, x, NULL)), now = -1;
    CHECK(get(&b, x) == now);
    if (compact) {
        uint32_t kept = mark;
        CHECK(!bindings_builder_compact_reachable(&b, &x, 1, &kept, 1, NULL, NULL) && kept == mark);
    }
    CHECK(get(&b, x) == now);
    bindings_builder_rollback(&b, mark);
    CHECK(get(&b, x) == (mode == 3 ? 22 : 11));
    bindings_builder_free(&b);
    cetta_frame_identity_release(frame);
}
/* An ordinary frame only takes writes that can be undone. */
static void ordinary(Arena *pool) {
    BindingsBuilder b;
    CettaFrameIdentity frame;
    CHECK(cetta_frame_identity_acquire(&frame) && bindings_builder_init(&b, NULL));
    VarId first = var_id_from_base(1u);
    CHECK(bindings_builder_register_contextual_frame(&b, &first, 1u, frame));
    Atom *x = atom_var_with_id(pool, "X", var_epoch_id(first, frame));
    uint32_t clean = bindings_builder_save(&b);
    BindingsBuilderWriteMark before = bindings_builder_write_mark(&b);
    CHECK(bindings_builder_add_var_fresh(&b, x, atom_int(pool, 1)));
    CHECK(!bindings_builder_replace_for_good(&b, x, atom_int(pool, 2)) && get(&b, x) == 1);
    CHECK(bindings_builder_forget_writes(&b, before, bindings_builder_write_mark(&b), every, NULL));
    uint32_t marks[2] = {clean, bindings_builder_save(&b)};
    CHECK(bindings_builder_compact_reachable(&b, &x, 1, marks, 2, NULL, NULL) && get(&b, x) == 1);
    bindings_builder_rollback(&b, marks[0]);
    CHECK(get(&b, x) == -1);
    bindings_builder_free(&b);
    cetta_frame_identity_release(frame);
}
/* A copy of a mark leads where the mark leads, while that is there. */
static void marks(void) {
    Arena a, b;
    arena_init_detached(&a);
    arena_init_detached(&b);
    ArenaMark start = arena_mark(&a);
    Atom *f = atom_symbol(&a, "f"), *held = atom_expr2(&a, f, f), *other = atom_expr2(&a, f, f);
    Atom *mark = cetta_cycle_mark(&a, held), *second = cetta_cycle_mark(&a, other);
    Atom *copy = atom_deep_copy(&b, atom_expr2(&a, f, mark));
    CHECK(mark && second && copy);
    CHECK(cetta_cycle_image(mark) == held && !atom_has_vars(mark));
    CHECK(cetta_cycle_marked(copy) && !cetta_cycle_marked(held));
    copy = copy->expr.elems[1];
    CHECK(cetta_cycle_image(copy) == held && atom_eq(mark, copy) && !atom_eq(mark, second));
    CHECK(!cetta_cycle_image(held) && !cetta_cycle_image(NULL));
    arena_reset(&a, start);
    CHECK(!cetta_cycle_image(copy) && !cetta_cycle_marked(copy));
    arena_free(&b);
    arena_free(&a);
}
int main(void) {
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    CettaTermDomain *d = cetta_term_domain_new_default(false);
    CettaTermDomainScope scope = {0};
    assert(d && cetta_term_domain_enter(d, &scope));
    Arena pool;
    arena_init_detached(&pool);
    for (int mode = 0; mode < 5; mode++)
        replaced(&pool, mode, false), replaced(&pool, mode, true);
    ordinary(&pool);
    marks();
    arena_free(&pool);
    cetta_term_domain_leave(&scope);
    cetta_term_domain_release(d);
    puts(failed ? "FAILED" : "PASS: bindings are replaced, undone and forgotten, and marks lead back to their terms");
    return failed;
}
