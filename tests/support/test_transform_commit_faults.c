/* A firing's takes commit together or not at all, and its reads are checked
 * at the commit.  A host that refuses one removal call, at every position a
 * commit makes one (a copy within a group, a later group, the publication of
 * a prepared selection), leaves the store holding the atoms it held: what the
 * commit took before the refusal is added back.  Code that removes an atom
 * the firing read, after the read and before the commit, leaves the firing
 * unfired.  A firing into a space commits its takes and its makes together:
 * a make the host's admission refuses leaves the store untouched, and one
 * the host refuses at the write, at every position, is undone with the
 * takes before it. */
#include "../../src/embedding.c"
#include "transform_core.h"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>

typedef struct {
    Space *space;
    Arena *errors;
    size_t calls, fail_at;  /* removal calls; the refused one, 0 for none */
    size_t add_calls, add_fail_at; /* additions; the refused one, 0 for none */
    size_t admitted;        /* admission calls */
    size_t removed, added;  /* copies */
    size_t prepared, committed, discarded;
    bool prepare;           /* offer the prepared take */
    Atom *drop;             /* the atom a let's code removes, or NULL */
} Store;

typedef struct {
    Atom *atom;
    size_t copies;
} Prepared;

static Atom *refusal(Store *store, Atom *atom) {
    return atom_error(store->errors, atom, atom_symbol(store->errors, "TestRefusal"));
}

static bool resolve(void *context, Atom *reference, Space **space) {
    (void)reference;
    *space = ((Store *)context)->space;
    return true;
}

static void remove_copies(Store *store, Atom *atom, size_t copies) {
    for (size_t i = 0u; i < copies; i++) {
        assert(space_remove(store->space, atom));
        store->removed++;
    }
}

static Atom *remove_one(void *context, Atom *reference, Atom *atom) {
    (void)reference;
    Store *store = context;
    if (++store->calls == store->fail_at)
        return refusal(store, atom);
    remove_copies(store, atom, 1u);
    return NULL;
}

static Atom *take(void *context, Atom *reference, Atom *atom, size_t copies) {
    (void)reference;
    Store *store = context;
    if (++store->calls == store->fail_at)
        return refusal(store, atom);
    remove_copies(store, atom, copies);
    return NULL;
}

static Atom *add(void *context, Atom *reference, Atom *atom) {
    (void)reference;
    Store *store = context;
    if (++store->add_calls == store->add_fail_at)
        return refusal(store, atom);
    space_add(store->space, atom);
    store->added++;
    return NULL;
}

/* The destination refuses an atom headed by `vault`, before anything is
 * written. */
static Atom *admit_add(void *context, Atom *reference, Atom *atom) {
    (void)reference;
    Store *store = context;
    store->admitted++;
    return atom->kind == ATOM_EXPR && atom->expr.len > 0u &&
           atom_is_symbol(atom->expr.elems[0], "vault")
        ? refusal(store, atom) : NULL;
}

static size_t stored(Space *space, Atom *atom) {
    size_t count = 0u;
    for (CettaIndex i = 0u; i < space_length64(space); i++)
        count += atom_alpha_eq(space_get_at64(space, i), atom) ? 1u : 0u;
    return count;
}

static bool prepare_take(void *context, Atom *reference, Atom *atom,
                         size_t copies, void **prepared_out, size_t *stored_out) {
    (void)reference;
    Store *store = context;
    *prepared_out = NULL;
    *stored_out = 0u;
    if (!store->prepare)
        return false;
    Prepared *prepared = malloc(sizeof(*prepared));
    assert(prepared);
    *prepared = (Prepared){atom, copies};
    *prepared_out = prepared;
    *stored_out = stored(store->space, atom);
    store->prepared++;
    return true;
}

static Atom *commit_take(void *context, void *handle) {
    Store *store = context;
    Prepared *prepared = handle;
    Atom *error = NULL;
    if (++store->calls == store->fail_at)
        error = refusal(store, prepared->atom);
    else
        remove_copies(store, prepared->atom, prepared->copies);
    store->committed++;
    free(prepared);
    return error;
}

static void discard_take(void *context, void *handle) {
    ((Store *)context)->discarded++;
    free(handle);
}

/* A let's code: it removes the atom the trial drops, and answers one value. */
static bool let_code(void *context, Arena *arena, Atom *expression,
                     Atom ***results, size_t *count, Atom **error) {
    (void)expression;
    Store *store = context;
    if (store->drop)
        assert(space_remove(store->space, store->drop));
    *error = NULL;
    *results = malloc(sizeof(**results));
    assert(*results);
    (*results)[0] = atom_symbol(arena, "ok");
    *count = 1u;
    return true;
}

static Atom *parse_one(Arena *arena, const char *text) {
    Atom **forms = NULL;
    int count = parse_metta_text(text, arena, &forms);
    assert(count == 1 && forms);
    Atom *atom = forms[0];
    free(forms);
    return atom;
}

typedef struct {
    cetta_engine_t *engine;
    EmbeddingScope scope;
    Arena request;
    Store store;
    CettaTransformHost host;
} Trial;

static void trial_open(Trial *t, CettaTransformDialect dialect, const char *atoms) {
    cetta_engine_config_t config = {sizeof(config), CETTA_EMBED_ABI_VERSION,
        "petta", NULL, NULL};
    assert(cetta_embed_engine_new(&config, &t->engine) == CETTA_OK);
    assert(engine_enter(t->engine, &t->scope) == CETTA_OK);
    arena_init_detached(&t->request);
    t->store = (Store){.space = &t->engine->session.space, .errors = &t->request};
    Atom **forms = NULL;
    int count = parse_metta_text(atoms, &t->engine->persistent, &forms);
    assert(count > 0 && forms);
    for (int i = 0; i < count; i++)
        space_add(t->store.space, forms[i]);
    free(forms);
    t->host = (CettaTransformHost){.context = &t->store, .dialect = dialect,
        .resolve_space = resolve, .remove_atom = remove_one, .take_atom = take,
        .add_atom = add, .admit_add = admit_add, .evaluate = let_code, .prepare_take = prepare_take,
        .commit_take = commit_take, .discard_take = discard_take};
}

static CettaTransformOutcome trial_fire(Trial *t, const char *call, Atom **answer) {
    *answer = NULL;
    return cetta_transform_fire(t->store.space, &t->request,
                                parse_one(&t->request, call), &t->host, answer);
}

static size_t trial_count(Trial *t, const char *atom) {
    return stored(t->store.space, parse_one(&t->request, atom));
}

static void trial_close(Trial *t) {
    arena_free(&t->request);
    engine_leave(t->engine, &t->scope);
    cetta_embed_engine_close(t->engine);
    cetta_embed_engine_release(t->engine);
}

/* (job a) twice, (job b) and (job c), all four taken by one firing: in HE,
 * four removals of one copy each; in PeTTa, one take per atom, the first
 * through its prepared selection where PREPARE.  FAIL_AT refuses that call,
 * 0 none.  Answers the number of removal calls made. */
static size_t commit_trial(CettaTransformDialect dialect, bool prepare, size_t fail_at) {
    Trial t;
    trial_open(&t, dialect, "(job a) (job a) (job b) (job c)");
    t.store.prepare = prepare;
    t.store.fail_at = fail_at;
    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire &self ((take (job a)) (take (job a)) (take (job b)) (take (job c))) done)",
        &answer);
    size_t calls = t.store.calls;
    assert(t.store.prepared == t.store.committed + t.store.discarded);
    if (fail_at == 0u) {
        assert(outcome == CETTA_TRANSFORM_FIRED && answer);
        assert(t.store.removed == 4u && t.store.added == 0u);
        assert(space_length64(t.store.space) == 0u);
    } else {
        assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
        assert(atom_is_symbol(answer->expr.elems[2], "TestRefusal"));
        assert(calls == fail_at);
        /* Every copy the commit took before the refusal is back. */
        assert(t.store.added == t.store.removed);
        assert(space_length64(t.store.space) == 4u);
        assert(trial_count(&t, "(job a)") == 2u && trial_count(&t, "(job b)") == 1u &&
               trial_count(&t, "(job c)") == 1u);
    }
    trial_close(&t);
    return calls;
}

/* (lock) read and (job left) taken, or (lock) read alone, with a let whose
 * code removes (lock) where DROP: the read is gone at the commit, which
 * then fires nothing and takes nothing. */
static void read_trial(CettaTransformDialect dialect, bool takes, bool drop) {
    Trial t;
    trial_open(&t, dialect, "(lock) (job left)");
    if (drop)
        t.store.drop = parse_one(&t.engine->persistent, "(lock)");
    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t, takes
        ? "(tf:fire &self ((read (lock)) (take (job left)) (let $_ (code))) done)"
        : "(tf:fire &self ((read (lock)) (let $_ (code))) seen)", &answer);
    assert(t.store.added == 0u);
    assert(trial_count(&t, "(lock)") == (drop ? 0u : 1u));
    if (drop) {
        assert(outcome == CETTA_TRANSFORM_NONE && !answer);
        assert(t.store.removed == 0u && trial_count(&t, "(job left)") == 1u);
    } else {
        assert(outcome == CETTA_TRANSFORM_FIRED && answer);
        assert(t.store.removed == (takes ? 1u : 0u));
        assert(trial_count(&t, "(job left)") == (takes ? 0u : 1u));
    }
    trial_close(&t);
}

/* (job a) twice and (job b), (job a) and (job b) taken by a firing into the
 * space that makes three atoms there.  ADD_FAIL_AT refuses that addition, 0
 * none; REFUSED makes the third a `vault`, which the admission refuses. */
static void into_trial(CettaTransformDialect dialect, size_t add_fail_at, bool refused) {
    Trial t;
    trial_open(&t, dialect, "(job a) (job a) (job b)");
    t.store.add_fail_at = add_fail_at;
    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t, refused
        ? "(tf:fire-into &self ((take (job a)) (take (job b))) (, (made a) (made b) (vault c)) &self)"
        : "(tf:fire-into &self ((take (job a)) (take (job b))) (, (made a) (made b) (made c)) &self)",
        &answer);
    assert(t.store.admitted == 3u);
    if (!refused && add_fail_at == 0u) {
        assert(outcome == CETTA_TRANSFORM_FIRED && answer);
        assert(trial_count(&t, "(job a)") == 1u && trial_count(&t, "(job b)") == 0u);
        assert(trial_count(&t, "(made a)") == 1u && trial_count(&t, "(made b)") == 1u &&
               trial_count(&t, "(made c)") == 1u);
    } else {
        assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
        assert(atom_is_symbol(answer->expr.elems[2], "TestRefusal"));
        if (refused)
            assert(t.store.removed == 0u && t.store.added == 0u);
        /* Nothing made stays, and every copy taken is back. */
        assert(space_length64(t.store.space) == 3u);
        assert(trial_count(&t, "(job a)") == 2u && trial_count(&t, "(job b)") == 1u);
    }
    trial_close(&t);
}

int main(void) {
    struct { CettaTransformDialect dialect; bool prepare; const char *name; } routes[] = {
        {CETTA_TRANSFORM_DIALECT_HE, false, "HE removals of one copy"},
        {CETTA_TRANSFORM_DIALECT_PETTA, false, "PeTTa takes"},
        {CETTA_TRANSFORM_DIALECT_PETTA, true, "PeTTa takes, the first prepared"},
    };
    for (size_t r = 0u; r < sizeof(routes) / sizeof(routes[0]); r++) {
        size_t calls = commit_trial(routes[r].dialect, routes[r].prepare, 0u);
        for (size_t fail_at = 1u; fail_at <= calls; fail_at++)
            commit_trial(routes[r].dialect, routes[r].prepare, fail_at);
        printf("PASS: %s: a refusal at each of %zu removal calls leaves the store as it was\n",
               routes[r].name, calls);
    }
    for (int d = 0; d < 2; d++) {
        CettaTransformDialect dialect = d ? CETTA_TRANSFORM_DIALECT_PETTA
                                          : CETTA_TRANSFORM_DIALECT_HE;
        for (int takes = 0; takes < 2; takes++) {
            read_trial(dialect, takes, false);
            read_trial(dialect, takes, true);
        }
    }
    puts("PASS: an atom a firing read and its code removed before the commit leaves it unfired, in HE and PeTTa, with and without takes");
    for (int d = 0; d < 2; d++) {
        CettaTransformDialect dialect = d ? CETTA_TRANSFORM_DIALECT_PETTA
                                          : CETTA_TRANSFORM_DIALECT_HE;
        into_trial(dialect, 0u, false);
        into_trial(dialect, 0u, true);
        for (size_t fail_at = 1u; fail_at <= 3u; fail_at++)
            into_trial(dialect, fail_at, false);
    }
    puts("PASS: a firing into a space commits its takes and its makes together, in HE and PeTTa: a make the admission refuses takes nothing, and one refused at each of 3 writes is undone with the takes");
    return 0;
}
