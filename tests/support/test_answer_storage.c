#include "answer_storage.h"
#include "term_blocks.h"
#include "symbol.h"
#include "variant_shape.h"

#include <assert.h>
#include <stdio.h>

typedef struct {
    CettaForeignHold hold;
    int shares;
} ForeignProbe;

static void retain_foreign(void *opaque) {
    ((ForeignProbe *)opaque)->shares++;
}

static void release_foreign(void *opaque) {
    ((ForeignProbe *)opaque)->shares--;
}

/* A long path across accounts and a second owner of its shared leaf.
 * The leaf must outlive the path and go away with the last reader. */
static void nested_receivers(void) {
    CettaAnswerStorageAccount *accounts[2] = {NULL, NULL};
    CettaAnswerStorage *leaf = cetta_answer_storage_new(&accounts[0]);
    assert(leaf);
    Atom *value = atom_int(&leaf->arena, 17);
    ForeignProbe foreign = {
        .hold = {.retain = retain_foreign, .release = release_foreign},
        .shares = 1,
    };
    assert(atom_foreign(&leaf->arena, (CettaForeignValue *)&foreign));
    Arena reader;
    arena_init_detached(&reader);
    assert(cetta_answer_storage_retain_into(leaf, &reader));
    CettaAnswerStorage *top = leaf;
    for (size_t i = 1; i <= 100000u; ++i) {
        CettaAnswerStorage *parent = cetta_answer_storage_new(&accounts[i % 2]);
        assert(parent && cetta_answer_storage_retain_into(top, &parent->arena));
        if (i % 1024u == 0u)
            assert(cetta_answer_storage_retain_into(leaf, &parent->arena));
        cetta_answer_storage_release(top);
        top = parent;
    }
    cetta_answer_storage_account_release(accounts[1]);
    cetta_answer_storage_release(top);
    CettaAnswerStorageUsage usage;
    assert(cetta_answer_storage_account_usage(accounts[0], &usage));
    assert(usage.collections == 1 && value->ground.ival == 17 && foreign.shares == 2);
    arena_free(&reader);
    assert(foreign.shares == 1);
    cetta_answer_storage_account_release(accounts[0]);
}

static void *refuse_block(void *owner, size_t size) {
    (void)owner;
    (void)size;
    return NULL;
}

/* Two independent front positions can share a proper suffix, including
 * one beginning inside a block. Its original owner can close first. */
static void shared_blocks(void) {
    CettaAnswerStorageAccount *account = NULL;
    CettaAnswerStorage *base = cetta_answer_storage_new(&account);
    assert(base);
    Arena *pool = &base->arena;
    CettaMamBlockBuilder writer = {0};
    CettaMamPlace nil = {0};
    assert(cetta_mam_place_same(cetta_mam_block_finish(&writer, nil), nil));
    uint64_t word;
    for (int i = 0; i < 2049; ++i) {
        assert(ppn_word_from_int(i - 1024, &word));
        if (i == 0 || i == 8 || i == 248 || i == 504) {
            assert(!cetta_mam_block_append(&writer, refuse_block, NULL, word));
            assert(writer.length == (size_t)i);
        }
        assert(cetta_mam_block_append(&writer, cetta_term_block_alloc, pool, word));
    }
    CettaMamPlace original = cetta_mam_block_finish(&writer, nil);
    assert(!writer.length && !writer.first.context);
    CettaMamPlace check = original;
    for (int i = 0; i < 2049; ++i) {
        assert(cetta_mam_place_same(check, cetta_mam_block_drop(original, (size_t)i)));
        assert(cetta_mam_block_next(&check, &word));
        assert(ppn_word_is_int(word) && ppn_word_int(word) == i - 1024);
    }
    assert(!cetta_mam_block_next(&check, &word));
    assert(cetta_mam_place_same(check, nil));
    assert(cetta_mam_place_same(cetta_mam_block_drop(original, SIZE_MAX), nil));
    Atom *symbol = atom_symbol(pool, "block_leaf");
    uint64_t field;
    assert(cetta_term_block_word(symbol, &field) && ppn_word_is_symbol(field));
    assert(!cetta_term_block_word(atom_int(pool, INT64_MIN), &word));
    assert(!cetta_term_block_word(atom_int(pool, INT64_MAX), &word));
    assert(!cetta_term_block_word(atom_var(pool, "open"), &word));
    assert(!cetta_term_block_word(atom_float(pool, 2.0), &word));
    assert(!cetta_term_block_word(atom_expr(pool, &symbol, 1u), &word));
    ForeignProbe owner = {.shares = 1};
    Atom *id = atom_native_handle_identifier(pool, 13, &owner, retain_foreign, release_foreign);
    assert(id && owner.shares == 2 && !cetta_term_block_word(id, &word));
    assert(cetta_term_block_word(atom_int(pool, PPN_INT_WORD_MIN), &word));
    assert(ppn_word_int(word) == PPN_INT_WORD_MIN);
    assert(cetta_term_block_word(atom_int(pool, PPN_INT_WORD_MAX), &word));
    assert(ppn_word_int(word) == PPN_INT_WORD_MAX);

    CettaMamPlace suffix = cetta_mam_block_drop(original, 1031);
    CettaMamPlace first = suffix;
    assert(!cetta_mam_block_prepend(refuse_block, NULL, &field, 1, suffix, &first));
    assert(!cetta_mam_block_prepend(refuse_block, NULL, &field, CETTA_MAM_BLOCK_WORDS + 1,
                                    suffix, &first));
    assert(cetta_mam_place_same(first, suffix));
    Arena a, b;
    arena_init_detached(&a);
    arena_init_detached(&b);
    assert(cetta_answer_storage_retain_into(base, &a));
    assert(cetta_answer_storage_retain_into(base, &b));
    assert(cetta_mam_block_prepend(cetta_term_block_alloc, &a, &field, 1, suffix, &first));
    for (size_t i = 0; i < 301; ++i)
        assert(cetta_mam_block_append(&writer, cetta_term_block_alloc, &b, word));
    CettaMamPlace second = cetta_mam_block_finish(&writer, suffix);
    cetta_answer_storage_release(base);
    assert(cetta_mam_block_next(&first, &word));
    assert(atom_is_symbol(cetta_term_block_atom(&a, word), "block_leaf"));
    assert(cetta_mam_place_same(first, suffix));
    arena_free(&a);
    assert(owner.shares == 2);
    assert(cetta_mam_place_same(cetta_mam_block_drop(second, 301), suffix));
    assert(cetta_mam_block_next(&suffix, &word) && ppn_word_int(word) == 7);
    arena_free(&b);
    assert(owner.shares == 1);
    cetta_answer_storage_account_release(account);
}

/* The block payload does not choose a constructor spelling. A receiver
 * can view the same word sequence with a different nil and cell. */
static void block_presentations(void) {
    Arena source, copy, scratch;
    arena_init_detached(&source);
    arena_init_detached(&copy);
    arena_init_detached(&scratch);
    Atom *empty = atom_symbol(&source, "[]");
    Atom *cons = atom_symbol(&source, "[|]");
    Atom *dot = atom_symbol(&source, ".");
    CettaTermConstructors one = {atom_symbol_current_id(empty), atom_symbol_current_id(cons), true};
    CettaTermConstructors two = {one.nil, atom_symbol_current_id(dot), false};
    Atom *xs = cetta_term_nil(&source, one);
    for (size_t i = 4097; i; --i) {
        Atom *head = i % 2 ? atom_int(&source, (int64_t)i) : atom_symbol(&source, "same");
        xs = atom_expr3(&source, cons, head, xs);
        assert(xs);
    }
    const CettaTermBlocks *saved = NULL;
    assert(cetta_term_blocks_store(&source, one, xs, &saved));
    assert(saved && saved->pinned && saved->length == 4097);
    size_t held = arena_accounted_live_bytes(&source);
    assert(cetta_term_blocks_copy(&source, saved) == saved);
    assert(arena_accounted_live_bytes(&source) == held);
    Atom *original = cetta_term_blocks_list(&copy, &scratch, one, saved->first, NULL);
    assert(original && atom_eq(xs, original));
    ArenaMark mark = arena_mark(&copy);
    const CettaTermBlocks *moved = cetta_term_blocks_copy(&copy, saved);
    assert(moved == saved && moved->length == 4097);
    held = arena_accounted_live_bytes(&copy);
    assert(held >= arena_mark_accounted_live_bytes(mark) + 4097 * sizeof(uint64_t));
    assert(cetta_term_blocks_copy(&copy, moved) == moved);
    assert(arena_accounted_live_bytes(&copy) == held);
    arena_reset(&copy, mark);
    assert(arena_accounted_live_bytes(&copy) < held);
    moved = cetta_term_blocks_copy(&copy, saved);
    assert(moved == saved);
    const Atom *at = xs;
    for (size_t i = 4097; i > CETTA_MAM_BLOCK_WORDS; --i)
        at = at->expr.elems[2];
    const CettaTermBlocks *edge = NULL;
    assert(cetta_term_blocks_store(&source, one, at, &edge) && edge && edge->pinned);
    at = at->expr.elems[2];
    assert(cetta_term_blocks_store(&source, one, at, &edge) && edge && !edge->pinned);
    const CettaTermBlocks *small = cetta_term_blocks_copy(&copy, edge);
    assert(small && small != edge && small->length == CETTA_MAM_BLOCK_WORDS - 1);
    const CettaTermBlocks *ignored = saved;
    assert(cetta_term_blocks_store(&source, two, xs, &ignored) && !ignored);
    Atom *open = atom_expr3(&source, cons, empty, atom_var(&source, "tail"));
    open = atom_expr3(&source, cons, empty, open);
    assert(cetta_term_blocks_store(&source, one, open, &ignored) && !ignored);
    Atom *mixed = atom_expr3(&source, cons, atom_float(&source, 1.0), xs);
    assert(cetta_term_blocks_store(&source, one, mixed, &ignored) && !ignored);
    arena_free(&source);
    Atom *last = cetta_term_blocks_list(&copy, &scratch, one, small->first, NULL);
    assert(last && atom_eq(last, cetta_term_blocks_list(&copy, &scratch, one,
        cetta_mam_block_drop(moved->first, moved->length - small->length), NULL)));
    Atom *suffix = cetta_term_blocks_list(&copy, &scratch, two,
                                         cetta_mam_block_drop(moved->first, 503), NULL);
    for (size_t i = 504; i <= 4097; ++i) {
        assert(suffix && suffix->kind == ATOM_EXPR && suffix->expr.len == 3);
        assert(atom_symbol_current_id(suffix->expr.elems[0]) == two.cell);
        Atom *value = suffix->expr.elems[1];
        assert(i % 2 ? atom_is_plain_integer(value) && value->ground.ival == (int64_t)i
                     : atom_is_symbol(value, "same"));
        suffix = suffix->expr.elems[2];
    }
    assert(cetta_term_is_nil(suffix, two));
    arena_free(&scratch);
    arena_free(&copy);
}

static void repeated_integers(void) {
    Arena source, copy, scratch;
    arena_init_detached(&source);
    arena_init_detached(&copy);
    arena_init_detached(&scratch);
    CettaTermConstructors lists = {atom_symbol_current_id(atom_symbol(&source, "[]")),
                                   atom_symbol_current_id(atom_symbol(&source, "[|]")), true};
    CettaMamBlockBuilder writer = {0};
    /* Each of the last three numbers has the same low byte. */
    const int64_t keys[] = {17, 0, -1, 255, PPN_INT_WORD_MAX};
    for (unsigned i = 0; i < 2048; ++i) {
        uint64_t word;
        assert(ppn_word_from_int(keys[i % 5], &word));
        assert(cetta_mam_block_append(&writer, cetta_term_block_alloc, &source, word));
    }
    CettaMamPlace first = cetta_mam_block_finish(&writer, (CettaMamPlace){0});
    Atom *tail = atom_var(&copy, "tail");
    Atom *xs = cetta_term_blocks_list(&copy, &scratch, lists, first, tail);
    arena_free(&source);
    arena_free(&scratch);
    Atom *leaf = NULL, *cell = NULL;
    for (unsigned i = 0; i < 2048; ++i) {
        assert(xs && xs->kind == ATOM_EXPR && xs->expr.len == 3);
        Atom *v = xs->expr.elems[1];
        assert(atom_is_plain_integer(v) && v->ground.ival == keys[i % 5]);
        if (i % 5 == 0) {
            assert((!leaf || leaf == v) && cell != xs);
            leaf = v;
            cell = xs;
        }
        xs = xs->expr.elems[2];
    }
    assert(xs == tail);
    arena_free(&copy);
}

static void closed_images(void) {
    Arena source, store, reader;
    arena_init_detached(&source);
    arena_init_detached(&store);
    arena_init_detached(&reader);
    Atom *tag = atom_symbol(&source, "pair");
    Atom *x = atom_expr2(&source, tag, atom_int(&source, -17));
    Atom *y = atom_expr2(&source, tag, atom_int(&source, -17));
    assert(x && y && x != y);
    Atom *pair = atom_expr3(&source, tag, x, x);
    CettaMamPlace chain = {0};
    assert(cetta_term_block_save(&store, pair, &chain) == CETTA_BLOCK_SAVED);
    assert(cetta_term_block_save(&store, atom_expr3(&source, tag, x, y), &chain) ==
           CETTA_BLOCK_SAVED);
    CettaMamPlace before = chain;
    Atom *bad[] = {atom_var(&source, "free"), atom_float(&source, 1),
                   atom_int(&source, INT64_MAX), atom_string(&source, "text")};
    for (size_t i = 0; i < sizeof(bad) / sizeof(*bad); ++i) {
        assert(cetta_term_block_save(&store, atom_expr2(&source, tag, bad[i]), &chain) ==
               CETTA_BLOCK_DECLINED);
        assert(chain.syntax == before.syntax && chain.context == before.context);
    }
    Atom *items[CETTA_MAM_BLOCK_WORDS];
    for (unsigned i = 0; i < CETTA_MAM_BLOCK_WORDS; ++i)
        items[i] = tag;
    Atom *full = atom_expr(&source, items, CETTA_MAM_BLOCK_WORDS - 2);
    assert(cetta_term_block_save(&store, full, &chain) == CETTA_BLOCK_SAVED);
    assert(cetta_mam_block_count(chain) == CETTA_MAM_BLOCK_WORDS);
    assert(cetta_term_block_save(&store, atom_expr2(&source, tag, full), &chain) ==
           CETTA_BLOCK_DECLINED);
    arena_free(&source);
    Atom *wide = cetta_term_block_restore(&reader, chain);
    assert(wide && wide->expr.len == CETTA_MAM_BLOCK_WORDS - 2);
    chain = cetta_mam_block_tail(chain);
    Atom *separate = cetta_term_block_restore(&reader, chain);
    Atom *shared = cetta_term_block_restore(&reader, cetta_mam_block_tail(chain));
    arena_free(&store);
    assert(shared && separate && atom_eq(shared, separate));
    assert(separate->expr.elems[1] != separate->expr.elems[2]);
    assert(shared->expr.elems[1] == shared->expr.elems[2]);
    assert(shared->expr.elems[1] != separate->expr.elems[1]);
    assert(shared->expr.elems[1]->expr.elems[1]->ground.ival == -17);
    arena_free(&reader);
}

int main(void) {
    SymbolTable symbols;
    VarInternTable variables;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&variables);
    g_symbols = &symbols;
    g_var_intern = &variables;
    shared_blocks();
    block_presentations();
    repeated_integers();
    closed_images();
    puts("PASS: scalar blocks preserve shared suffixes, ownership and allocation refusal");

    CettaAnswerStorageAccount *account = NULL;
    CettaAnswerStorage *storage = cetta_answer_storage_new(&account);
    CettaAnswerStorage *other = cetta_answer_storage_new(&account);
    assert(storage && other && account->shares == 3u);
    assert(!cetta_answer_storage_account_retain(NULL));
    CettaAnswerStorageAccount *replacement_account = account;
    assert(cetta_answer_storage_account_retain(replacement_account));
    assert(account->shares == 4u);
    Atom *value = atom_int(&storage->arena, 41);
    Atom *record = atom_expr(&storage->arena, (Atom *[]){value, value}, 2u);
    assert(cetta_answer_storage_can_borrow(storage, record));
    assert(!cetta_answer_storage_can_borrow(other, record));
    Atom *other_value = atom_int(&other->arena, 29);
    Atom *mixed = atom_expr(&storage->arena, (Atom *[]){value, other_value}, 2u);
    assert(!cetta_answer_storage_can_borrow(storage, mixed));
    Atom *variable = atom_var(&storage->arena, "local");
    Atom *open = atom_expr(&storage->arena, (Atom *[]){variable, variable}, 2u);
    assert(!cetta_answer_storage_can_borrow(storage, open));
    ForeignProbe foreign = {
        .hold = {.retain = retain_foreign, .release = release_foreign},
        .shares = 1,
    };
    Atom *opaque = atom_foreign(&storage->arena, (CettaForeignValue *)&foreign);
    assert(opaque && foreign.shares == 2);
    assert(!cetta_answer_storage_can_borrow(storage, opaque));
    assert(!cetta_answer_storage_can_borrow(NULL, record));
    assert(!cetta_answer_storage_can_borrow(storage, NULL));

    Arena first, second;
    arena_init(&first);
    arena_init(&second);
    CettaVarMap source_slots, goal_slots, first_locals, second_locals;
    cetta_var_map_init(&source_slots);
    cetta_var_map_init(&goal_slots);
    cetta_var_map_init(&first_locals);
    cetta_var_map_init(&second_locals);
    const CettaVariantShapeOptions options = {
        .slot_policy = CETTA_VARIANT_SLOT_ORDINAL_NAME,
        .slot_name = "$P",
        .share_immutable = false,
    };
    Atom *canonical = variant_shape_canonicalize_atom(
        &storage->arena, open, &source_slots, NULL, &options);
    Atom *one = variant_shape_materialize_atom(&first, canonical, &goal_slots, &first_locals);
    Atom *two = variant_shape_materialize_atom(&second, canonical, &goal_slots, &second_locals);
    assert(one && two && var_id_eq(one->expr.elems[0]->var_id, one->expr.elems[1]->var_id));
    assert(var_id_eq(two->expr.elems[0]->var_id, two->expr.elems[1]->var_id));
    assert(!var_id_eq(one->expr.elems[0]->var_id, two->expr.elems[0]->var_id));
    cetta_var_map_free(&source_slots);
    cetta_var_map_free(&goal_slots);
    cetta_var_map_free(&first_locals);
    cetta_var_map_free(&second_locals);

    CettaAnswerStorageUsage before, retained, released;
    assert(cetta_answer_storage_account_usage(account, &before));
    assert(before.collections == 2u);
    assert(cetta_answer_storage_retain_into(storage, &first));
    assert(cetta_answer_storage_retain_into(storage, &second));
    assert(cetta_answer_storage_retain_into(storage, &first));
    assert(storage->shares == 3u);
    assert(cetta_answer_storage_account_usage(account, &retained));
    assert(retained.control_bytes == before.control_bytes);
    assert(retained.arena_live_bytes == before.arena_live_bytes);
    assert(retained.arena_reserved_bytes == before.arena_reserved_bytes);
    cetta_answer_storage_release(other);
    cetta_answer_storage_release(storage);
    cetta_answer_storage_account_release(account);
    account = replacement_account;
    assert(storage->shares == 2u);
    assert(cetta_answer_storage_account_usage(account, &retained));
    assert(retained.collections == 1u);
    assert(record->expr.elems[0]->ground.ival == 41);
    arena_free(&first);
    assert(storage->shares == 1u && foreign.shares == 2);
    assert(record->expr.elems[1]->ground.ival == 41);
    arena_free(&second);
    assert(foreign.shares == 1);
    assert(cetta_answer_storage_account_usage(account, &released));
    assert(released.collections == 0u && released.arena_live_bytes == 0u);
    assert(released.arena_reserved_bytes == 0u);
    cetta_answer_storage_account_release(account);

    /* The collection's own account share also protects it when its store
     * handle is retired before the final receiver releases it. */
    account = NULL;
    storage = cetta_answer_storage_new(&account);
    arena_init(&first);
    assert(cetta_answer_storage_retain_into(storage, &first));
    cetta_answer_storage_release(storage);
    cetta_answer_storage_account_release(account);
    assert(storage->shares == 1u);
    arena_free(&first);

    nested_receivers();
    puts("PASS: nested answer storage releases deep paths and preserves a shared leaf");
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    puts("PASS: immutable ground answer admission and independent variable freshening");
    puts("PASS: retired answer storage survives independent cancellation and is counted once");
    puts("PASS: final receiver releases storage, resources and a retired account");
    return 0;
}
