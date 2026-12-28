#include <assert.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>

#include "atom.h"
#include "symbol.h"
#include "tests/test_runtime_stats_stubs.h"

/* An integer leaf hashes as
 * ((((5381 * 33 ^ kind) * 33 ^ gkind) * 33 ^ low32) * 33) ^ high32, so an
 * integer below 2^32 (high half 0) whose low word is that prefix times 33
 * folds to 0. */
static uint32_t integer_leaf_prefix(void) {
    uint32_t h = 5381u;
    h = (h * 33u) ^ (uint32_t)ATOM_GROUNDED;
    h = (h * 33u) ^ (uint32_t)GV_INT;
    return h * 33u;
}

/* 33's inverse modulo 2^32. */
#define HASH_STEP_INVERSE UINT32_C(0x3e0f83e1)

/* An integer below 2^32 whose leaf hash, before spelling, is `target`. */
static Atom *integer_hashing_to(Arena *arena, uint32_t target) {
    uint32_t low = (target * HASH_STEP_INVERSE) ^ integer_leaf_prefix();
    return atom_int(arena, (int64_t)(uint64_t)low);
}

/* The inverse of the finish an expression's hash takes after its fold. */
static uint32_t hash_unfinish(uint32_t h) {
    h ^= h >> 16;
    h *= 0x7ed1b41du;
    h ^= (h >> 13) ^ (h >> 26);
    h *= 0xa5cb9243u;
    h ^= h >> 16;
    return h;
}

static Atom *fresh_copy(Arena *arena, Atom *atom) {
    if (atom->kind != ATOM_EXPR)
        return atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_INT
            ? atom_int(arena, atom->ground.ival) : atom;
    Atom *elems[8];
    assert(atom->expr.len <= 8u);
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        elems[i] = fresh_copy(arena, atom->expr.elems[i]);
    return atom_expr(arena, elems, atom->expr.len);
}

/* A hash whose computation folds to 0 is spelled as one nonzero word, and
 * a cached node contributes to its parent what a recomputed one does. */
static void test_zero_spelling(Arena *arena) {
    Atom *zero = integer_hashing_to(arena, 0u);
    uint32_t spelled = atom_hash(zero);
    assert(spelled != 0u);
    assert(atom_hash_cache_load(zero) == spelled);
    assert(atom_hash(integer_hashing_to(arena, 0u)) == spelled);

    Atom *f = atom_symbol(arena, "f");
    Atom *cached_first = atom_expr2(arena, f, zero);
    Atom *uncached = atom_expr2(arena, f, integer_hashing_to(arena, 0u));
    assert(atom_hash(cached_first) == atom_hash(uncached));

    /* (f n) folds to X ^ hash(n) for a fixed X before its finish; a child
     * hashing to X makes the expression itself fold to 0. */
    Atom *probe = atom_expr2(arena, f, atom_int(arena, 7));
    uint32_t x = hash_unfinish(atom_hash(probe)) ^
        atom_hash(probe->expr.elems[1]);
    Atom *zero_expr = atom_expr2(arena, f, integer_hashing_to(arena, x));
    uint32_t zero_expr_hash = atom_hash(zero_expr);
    assert(zero_expr_hash == spelled);

    /* The same nesting hashed bottom up (each node cached first) and in one
     * fold over fresh nodes. */
    Atom *g = atom_symbol(arena, "g");
    Atom *deep = zero_expr;
    for (int level = 0; level < 40; level++)
        deep = atom_expr2(arena, g, deep);
    Atom *walk = zero_expr;
    for (int level = 0; level < 40; level++) {
        walk = atom_expr2(arena, g, walk);
        (void)atom_hash(walk);
    }
    assert(atom_hash(fresh_copy(arena, deep)) == atom_hash(walk));
}

enum { SHARED_ATOMS = 4096, HASHING_THREADS = 8 };

typedef struct {
    Atom **atoms;
    uint32_t hashes[SHARED_ATOMS];
    unsigned offset;
} HashingThread;

static void *hash_shared(void *raw) {
    HashingThread *thread = raw;
    for (unsigned i = 0u; i < SHARED_ATOMS; i++) {
        unsigned index = (i + thread->offset) % SHARED_ATOMS;
        thread->hashes[index] = atom_hash(thread->atoms[index]);
    }
    return NULL;
}

/* Threads that hash the same unhashed atoms agree with each other and with
 * a sequential pass over equal fresh atoms. */
static void test_shared_hashing(Arena *arena) {
    static Atom *atoms[SHARED_ATOMS];
    static HashingThread threads[HASHING_THREADS];
    Atom *pair = atom_symbol(arena, "pair");
    for (unsigned i = 0u; i < SHARED_ATOMS; i++) {
        Atom *inner = atom_expr2(arena, pair, atom_int(arena, (int64_t)i));
        atoms[i] = atom_expr3(arena, pair, inner,
                              atom_expr2(arena, pair, inner));
    }
    pthread_t ids[HASHING_THREADS];
    for (unsigned t = 0u; t < HASHING_THREADS; t++) {
        threads[t].atoms = atoms;
        threads[t].offset = t * (SHARED_ATOMS / HASHING_THREADS);
        assert(pthread_create(&ids[t], NULL, hash_shared, &threads[t]) == 0);
    }
    for (unsigned t = 0u; t < HASHING_THREADS; t++)
        assert(pthread_join(ids[t], NULL) == 0);
    for (unsigned i = 0u; i < SHARED_ATOMS; i++) {
        uint32_t expected = atom_hash(fresh_copy(arena, atoms[i]));
        for (unsigned t = 0u; t < HASHING_THREADS; t++)
            assert(threads[t].hashes[i] == expected);
        assert(atom_hash_cache_load(atoms[i]) == expected);
    }
}

/* A number's hash reads both halves of its 64 bits: floats of few
 * significant bits, whose low halves are all zero, hash apart, and so do
 * integers whose low halves agree. */
static void test_number_halves(Arena *arena) {
    const double floats[] = {1.0, 2.0, 3.0, 0.5, 1.5, -1.0, 1024.0};
    enum { FLOATS = sizeof(floats) / sizeof(floats[0]) };
    for (unsigned i = 0u; i < FLOATS; i++)
        for (unsigned j = i + 1u; j < FLOATS; j++)
            assert(atom_hash(atom_float(arena, floats[i])) !=
                   atom_hash(atom_float(arena, floats[j])));
    const int64_t ints[] = {
        1, (int64_t)1 + ((int64_t)1 << 32), -1, (int64_t)UINT32_MAX,
        INT64_MIN, 0, (int64_t)1 << 32,
    };
    enum { INTS = sizeof(ints) / sizeof(ints[0]) };
    for (unsigned i = 0u; i < INTS; i++)
        for (unsigned j = i + 1u; j < INTS; j++)
            assert(atom_hash(atom_int(arena, ints[i])) !=
                   atom_hash(atom_int(arena, ints[j])));
    /* Equal numbers still hash alike. */
    assert(atom_hash(atom_float(arena, 2.0)) ==
           atom_hash(atom_float(arena, 2.0)));
    assert(atom_hash(atom_int(arena, (int64_t)1 + ((int64_t)1 << 32))) ==
           atom_hash(atom_int(arena, (int64_t)1 + ((int64_t)1 << 32))));
}

static void test_borrowed_symbol(Arena *arena) {
    const char *names[] = {"borrowed-head", "&borrowed-resource", "True", "Empty"};
    for (unsigned i = 0u; i < sizeof(names) / sizeof(names[0]); i++) {
        SymbolId symbol = symbol_intern_cstr(g_symbols, names[i]);
        Atom borrowed;
        atom_init_symbol(&borrowed, symbol);
        Atom *owned = atom_symbol_id(arena, symbol);
        assert(!borrowed.arena_id && borrowed.flags == owned->flags &&
            borrowed.structural_facts == owned->structural_facts &&
            var_id_is_none(borrowed.var_id));
        assert(atom_eq(&borrowed, owned) && atom_hash(&borrowed) == atom_hash(owned));
        assert(!atom_eq(&borrowed, atom_int(arena, i)));
    }
}

static bool tag_cmp_scalar(void *ctx, const char *site, uint64_t a, uint64_t b) {
    (void)ctx; (void)site;
    return a == b;
}
static bool tag_cmp_identity(void *ctx, const char *site,
                             CettaCheckpointIdentityRole role,
                             uint64_t a, uint64_t b) {
    (void)ctx; (void)site; (void)role;
    return a == b;
}
static bool tag_cmp_address(void *ctx, const char *site,
                            const void *a, const void *b) {
    (void)ctx; (void)site; (void)a; (void)b;
    return true;
}
static bool tag_cmp_arena(void *ctx, const char *site,
                          const Arena *a, const Arena *b) {
    (void)ctx; (void)site;
    return a == b;
}
static bool tag_cmp_atom(void *ctx, const char *site,
                         const Atom *a, const Atom *b) {
    (void)ctx; (void)site;
    return a == b || (a && b && atom_eq((Atom *)a, (Atom *)b));
}
static bool tag_cmp_physical(void *ctx, const char *site, uint64_t a, uint64_t b) {
    (void)ctx; (void)site; (void)a; (void)b;
    return true;
}
static bool tag_cmp_bytes(void *ctx, const char *site,
                          const void *a, size_t n, const void *b, size_t m) {
    (void)ctx; (void)site;
    return n == m && (!n || memcmp(a, b, n) == 0);
}
static bool tag_cmp_service(void *ctx, const char *site, size_t work, size_t bytes) {
    (void)ctx; (void)site; (void)work; (void)bytes;
    return true;
}

static void test_internal_tag_flags_and_checkpoint_admission(Arena *arena) {
    /* Item 9: checkpoint admission covers every declared tag (1..26) and
     * rejects undeclared / out-of-range tags. */
    for (int64_t tag = 1; tag <= (int64_t)CETTA_INTERNAL_TAG_TCALC_ACTIVATE; tag++)
        assert(atom_checkpoint_internal_tag_admitted(tag));
    assert(!atom_checkpoint_internal_tag_admitted(0));
    assert(!atom_checkpoint_internal_tag_admitted(-1));
    assert(!atom_checkpoint_internal_tag_admitted(
        (int64_t)CETTA_INTERNAL_TAG_TCALC_ACTIVATE + 1));

    CettaCheckpointCompare cmp = {
        .context = NULL,
        .scalar = tag_cmp_scalar,
        .identity = tag_cmp_identity,
        .address = tag_cmp_address,
        .arena = tag_cmp_arena,
        .atom = tag_cmp_atom,
        .physical = tag_cmp_physical,
        .bytes = tag_cmp_bytes,
        .service = tag_cmp_service,
    };
    const CettaInternalTag new_tags[] = {
        CETTA_INTERNAL_TAG_PETTA_TYPE_EVIDENCE,
        CETTA_INTERNAL_TAG_TCALC_LAMBDA,
        CETTA_INTERNAL_TAG_TCALC_BOUND,
        CETTA_INTERNAL_TAG_TCALC_NAME,
        CETTA_INTERNAL_TAG_TCALC_APPLY,
        CETTA_INTERNAL_TAG_TCALC_QUOTE,
        CETTA_INTERNAL_TAG_TCALC_ACTIVATE,
    };
    for (size_t i = 0u; i < sizeof(new_tags) / sizeof(new_tags[0]); i++) {
        Atom *a = atom_internal_tag(arena, new_tags[i]);
        Atom *b = atom_internal_tag(arena, new_tags[i]);
        assert(a && b && atom_checkpoint_leaf_compare(a, b, &cmp));
    }
    /* Negative: an unknown internal tag value must be refused by leaf compare. */
    Atom bad = *atom_internal_tag(arena, CETTA_INTERNAL_TAG_TCALC_ACTIVATE);
    bad.ground.ival = (int64_t)CETTA_INTERNAL_TAG_TCALC_ACTIVATE + 1;
    assert(!atom_checkpoint_leaf_compare(&bad, &bad, &cmp));

    /* Item 10: heap-allocated term-stable internal tags carry HASH_STABLE and
     * HASHCONS_ELIGIBLE flags and intern through hashcons; non-stable tags and
     * evidence-bearing partial tags stay out of the hashcons. */
    HashConsTable hc;
    hashcons_init(&hc);
    Arena hc_arena;
    arena_init(&hc_arena);
    arena_set_hashcons(&hc_arena, &hc);

    const CettaInternalTag stable_tags[] = {
        CETTA_INTERNAL_TAG_PETTA_PARTIAL,
        CETTA_INTERNAL_TAG_PETTA_CALLABLE_IDENTITY,
        CETTA_INTERNAL_TAG_PETTA_NULLARY_CALLABLE,
        CETTA_INTERNAL_TAG_TCALC_LAMBDA,
        CETTA_INTERNAL_TAG_TCALC_BOUND,
        CETTA_INTERNAL_TAG_TCALC_NAME,
        CETTA_INTERNAL_TAG_TCALC_APPLY,
        CETTA_INTERNAL_TAG_TCALC_QUOTE,
        CETTA_INTERNAL_TAG_TCALC_ACTIVATE,
    };
    const uint32_t expected_stable =
        ATOM_FLAG_HASH_STABLE | ATOM_FLAG_HASHCONS_ELIGIBLE |
        ATOM_FLAG_ARENA_CLOSED;
    for (size_t i = 0u; i < sizeof(stable_tags) / sizeof(stable_tags[0]); i++) {
        Atom *plain = atom_internal_tag(arena, stable_tags[i]);
        assert(plain && plain->flags == expected_stable);
        Atom *interned1 = atom_internal_tag(&hc_arena, stable_tags[i]);
        Atom *interned2 = atom_internal_tag(&hc_arena, stable_tags[i]);
        Atom *via_get = hashcons_get(&hc, plain);
        assert(interned1 && interned1 == interned2 && interned1 == via_get);
        assert(interned1->arena_id == 0u && interned1->flags == expected_stable);
        Atom *expr1 = atom_expr2(&hc_arena, interned1, atom_symbol(&hc_arena, "x"));
        Atom *expr2 = atom_expr2(&hc_arena, interned2, atom_symbol(&hc_arena, "x"));
        assert(expr1 && expr1 == expr2 && expr1->arena_id == 0u);
    }

    const CettaInternalTag nonstable_tags[] = {
        CETTA_INTERNAL_TAG_PETTA_PROLOG_COMPOUND,
        CETTA_INTERNAL_TAG_PETTA_OPEN_CONS,
        CETTA_INTERNAL_TAG_HE_DTT_TAKES,
        CETTA_INTERNAL_TAG_PETTA_TYPE_EVIDENCE,
    };
    for (size_t i = 0u; i < sizeof(nonstable_tags) / sizeof(nonstable_tags[0]); i++) {
        Atom *t1 = atom_internal_tag(&hc_arena, nonstable_tags[i]);
        Atom *t2 = atom_internal_tag(&hc_arena, nonstable_tags[i]);
        assert(t1 && t2 && t1 != t2 && t1->arena_id == hc_arena.identity);
        assert((t1->flags & (ATOM_FLAG_HASH_STABLE | ATOM_FLAG_HASHCONS_ELIGIBLE)) == 0u);
        assert(hashcons_get(&hc, t1) == t1);
    }

    /* Evidence-bearing partial tag must remain outside hashcons despite
     * carrying the PETTA_PARTIAL tag value. */
    Atom *ev_tag = atom_petta_partial_tag_with_evidence(&hc_arena, atom_int(&hc_arena, 7));
    assert(ev_tag && ev_tag->arena_id == hc_arena.identity);
    assert(hashcons_get(&hc, ev_tag) == ev_tag);

    arena_free(&hc_arena);
    hashcons_free(&hc);
}

int main(void) {
    SymbolTable symbols;
    Arena arena;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
    arena_init(&arena);
    arena_set_runtime_kind(&arena, CETTA_ARENA_RUNTIME_KIND_EVAL);

    test_zero_spelling(&arena);
    test_shared_hashing(&arena);
    test_number_halves(&arena);
    test_borrowed_symbol(&arena);
    test_internal_tag_flags_and_checkpoint_admission(&arena);

    arena_free(&arena);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    puts("PASS: a computed zero hash is spelled alike cached or folded, threads hashing shared atoms agree, and numbers hash by both halves");
    return 0;
}
