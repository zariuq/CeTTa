/* A firing's takes commit together or not at all, and its reads are checked
 * at the commit.  A take the host's admission refuses is refused before any
 * removal call: the store holds the same occurrences in the same positions.
 * A host that refuses one removal call after admitting it, at every position
 * a commit makes one (a copy within a group, a later group, the publication
 * of a prepared selection), leaves the store holding the atoms it held: what
 * the commit took before the refusal is added back, after the atoms that
 * stayed.  Code that removes an atom the firing read, after the read and
 * before the commit, leaves the firing unfired.  A firing into a space
 * commits its takes and its makes together: a make the host's admission
 * refuses leaves the store untouched, and one the host refuses at the write,
 * at every position, is undone with the takes before it.  The undo goes
 * through the host's add and remove, which may refuse in turn: the firing
 * then answers (Error TEMPLATE (TransformUndoIncomplete CAUSE (lost ...)
 * (left ...))), and the store it leaves is the store it found less exactly
 * the copies the error lists as lost, plus exactly the atoms it lists as
 * left.  Into a map or a set space, whose admission foresees what each make
 * does, the undo takes away only what a make added: a make the space held
 * already is passed over, and the atom a make displaced (a map's replace) is
 * put back in its place.  A firing that edits parts of atoms (transform_core.h,
 * parts) is undone by what each edit's write did: an occurrence edited where
 * it stands holds its atom there again, however the space then stores it,
 * and one the write moved loses the version, unless the space held it
 * already, gets back the atom the version displaced, and gets its atom back. */
#include "../../src/embedding.c"
#include "transform_core.h"
#include "transform_tcalc.h"
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>

typedef struct {
    Space *space;
    Space *other;           /* the space &m names, or NULL */
    Arena *errors;
    size_t calls, fail_at;  /* removal calls; the refused one, 0 for none */
    size_t add_calls, add_fail_at; /* additions; the refused one, 0 for none */
    size_t add_fail_again_at;      /* a second refused addition, 0 for none */
    size_t admitted;        /* admission calls of makes */
    size_t take_admitted;   /* admission calls of takes */
    Atom *deny;             /* the atom whose take the admission refuses, or NULL */
    Atom *admission_adds;   /* an atom the takes' first admission adds, or NULL */
    Space *admission_space; /* NULL uses the store's default space */
    size_t removed, added;  /* copies */
    size_t prepared, committed, discarded;
    bool prepare;           /* offer the prepared take */
    bool expect_cut;
    Atom *drop;             /* the atom a let's code removes, or NULL */
    CettaEvalEpisode *episode;
    unsigned decided, evaluations, answers;
} Store;

typedef struct {
    Atom *atom;
    size_t copies;
} Prepared;

static Atom *refusal(Store *store, Atom *atom) {
    return atom_error(store->errors, atom, atom_symbol(store->errors, "TestRefusal"));
}

static Space *space_of(Store *store, Atom *reference) {
    return store->other && reference && atom_is_symbol(reference, "&m")
        ? store->other : store->space;
}

static bool resolve(void *context, Atom *reference, Space **space) {
    *space = space_of(context, reference);
    return true;
}

/* COPIES of ATOM removed from SPACE: false where it holds fewer, which the
 * host refuses, as PeTTa's take of copies the space does not hold. */
static void expect_publication(const Store *store) {
    if (store->expect_cut && CETTA_COORDINATION_ACTIVE()) {
        assert(cetta_guard_held(&store->space->guard, CETTA_GUARD_WRITE));
        assert(cetta_guard_held(&store->other->guard, CETTA_GUARD_WRITE));
    }
}

static bool remove_copies(Store *store, Space *space, Atom *atom, size_t copies) {
    expect_publication(store);
    for (size_t i = 0u; i < copies; i++) {
        if (!space_remove(space, atom))
            return false;
        store->removed++;
    }
    return true;
}

static Atom *remove_one(void *context, Atom *reference, Atom *atom) {
    Store *store = context;
    if (++store->calls == store->fail_at ||
        !remove_copies(store, space_of(store, reference), atom, 1u))
        return refusal(store, atom);
    return NULL;
}

static Atom *take(void *context, Atom *reference, Atom *atom, size_t copies) {
    Store *store = context;
    if (++store->calls == store->fail_at ||
        !remove_copies(store, space_of(store, reference), atom, copies))
        return refusal(store, atom);
    return NULL;
}

static Atom *add(void *context, Atom *reference, Atom *atom) {
    Store *store = context;
    expect_publication(store);
    store->add_calls++;
    if (store->add_calls == store->add_fail_at ||
        store->add_calls == store->add_fail_again_at)
        return refusal(store, atom);
    space_add(space_of(store, reference), atom);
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

static Atom *admit_add_removing_read(void *context, Atom *reference, Atom *atom) {
    Store *store = context;
    assert(store->other && space_remove(store->other, store->drop));
    return admit_add(context, reference, atom);
}

/* The takes' admission refuses the atom the trial denies, before anything
 * is removed.  The first admission adds the atom the trial names, as code
 * run to answer it could. */
static Atom *admit_take(void *context, Atom *reference, Atom *atom) {
    (void)reference;
    Store *store = context;
    if (store->expect_cut && CETTA_COORDINATION_ACTIVE()) {
        assert(!space_guard_held(store->space));
        assert(!space_guard_held(store->other));
    }
    if (store->take_admitted++ == 0u && store->admission_adds)
        space_add(store->admission_space ? store->admission_space : store->space,
                  store->admission_adds);
    return store->deny && atom_alpha_eq(atom, store->deny)
        ? refusal(store, atom) : NULL;
}

/* The makes into the map or set REFERENCE names, foreseen as the space
 * admits them (space_admits_firing): a refused one is the firing's answer,
 * and the space's holds and displacements are the makes' effects. */
static Atom *admit_makes(void *context, Atom *reference, Atom *const *made,
                         size_t made_count, const CettaTransformTake *takes,
                         size_t take_count, CettaTransformMake *effects) {
    Store *store = context;
    Space *space = space_of(store, reference);
    Atom **gone = calloc(take_count ? take_count : 1u, sizeof(*gone));
    SpaceMake *foreseen = calloc(made_count ? made_count : 1u, sizeof(*foreseen));
    assert(gone && foreseen);
    size_t gone_count = 0u, refused = 0u;
    for (size_t j = 0u; j < take_count; j++)
        if (takes[j].space == space)
            gone[gone_count++] = takes[j].atom;
    bool admitted = space_admits_firing(space, gone, gone_count, made,
                                        made_count, foreseen, &refused);
    Atom *answer = admitted ? NULL : refusal(store, made[refused]);
    for (size_t i = 0u; admitted && i < made_count; i++) {
        if (foreseen[i].effect == SPACE_MAKE_HOLDS)
            effects[i] = (CettaTransformMake){CETTA_TRANSFORM_MAKE_HOLDS, NULL};
        else if (foreseen[i].effect == SPACE_MAKE_DISPLACES)
            effects[i] = (CettaTransformMake){CETTA_TRANSFORM_MAKE_DISPLACES,
                atom_deep_copy(store->errors, term_universe_get_atom(
                    space->native.universe, foreseen[i].displaced))};
    }
    free(gone);
    free(foreseen);
    return answer;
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
    if (++store->calls == store->fail_at ||
        !remove_copies(store, store->space, prepared->atom, prepared->copies))
        error = refusal(store, prepared->atom);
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
    ++store->evaluations;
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
    if (prepare) assert(t.store.prepared == 1u);
    if (fail_at == 0u) {
        assert(outcome == CETTA_TRANSFORM_FIRED && answer);
        assert(t.store.removed == 4u && t.store.added == 0u);
        assert(space_length64(t.store.space) == 0u);
    } else {
        assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
        assert(atom_is_symbol(answer->expr.elems[2], "TestRefusal"));
        assert(!cetta_transform_error_undo_incomplete(answer));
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

/* (job a), (lock), (job a), (job b) and (job c), the four jobs taken by one
 * firing whose takes the host admits first.  DENIED: the admission refuses
 * (job b), the third take: the firing is refused with no removal call made,
 * and each position of the store holds the term it held. */
static void admission_trial(CettaTransformDialect dialect, bool prepare, bool denied) {
    Trial t;
    trial_open(&t, dialect, "(job a) (lock) (job a) (job b) (job c)");
    t.host.admit_take = admit_take;
    t.store.prepare = prepare;
    if (denied)
        t.store.deny = parse_one(&t.engine->persistent, "(job b)");
    AtomId before[5];
    assert(space_length64(t.store.space) == 5u);
    for (CettaIndex i = 0u; i < 5u; i++)
        before[i] = space_get_atom_id_at64(t.store.space, i);
    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire &self ((take (job a)) (take (job a)) (take (job b)) (take (job c))) done)",
        &answer);
    assert(t.store.prepared == t.store.committed + t.store.discarded);
    if (denied) {
        assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
        assert(atom_is_symbol(answer->expr.elems[2], "TestRefusal"));
        /* The groups are asked in footprint order, up to the refused one. */
        assert(t.store.take_admitted == 2u);
        assert(t.store.calls == 0u && t.store.removed == 0u && t.store.added == 0u);
        assert(space_length64(t.store.space) == 5u);
        for (CettaIndex i = 0u; i < 5u; i++)
            assert(space_get_atom_id_at64(t.store.space, i) == before[i]);
    } else {
        assert(outcome == CETTA_TRANSFORM_FIRED && answer);
        assert(t.store.take_admitted == 3u);
        assert(t.store.removed == 4u && t.store.added == 0u);
        assert(space_length64(t.store.space) == 1u && trial_count(&t, "(lock)") == 1u);
    }
    trial_close(&t);
}

/* The firing of admission_trial, whose first admission writes the store it
 * is asked about.  The firing was validated on the store before that write,
 * so it removes nothing from the store after it: it answers
 * TransformReadViewInvalidated with no removal call made, every position
 * holding the term it held and the admission's atom after them. */
static void admission_write_trial(CettaTransformDialect dialect, bool prepare) {
    Trial t;
    trial_open(&t, dialect, "(job a) (lock) (job a) (job b) (job c)");
    t.host.admit_take = admit_take;
    t.store.prepare = prepare;
    t.store.admission_adds = parse_one(&t.engine->persistent, "(written while admitting)");
    AtomId before[5];
    for (CettaIndex i = 0u; i < 5u; i++)
        before[i] = space_get_atom_id_at64(t.store.space, i);
    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire &self ((take (job a)) (take (job a)) (take (job b)) (take (job c))) done)",
        &answer);
    assert(t.store.prepared == t.store.committed + t.store.discarded);
    assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
    assert(atom_is_symbol(answer->expr.elems[2], "TransformReadViewInvalidated"));
    assert(t.store.take_admitted == 3u);
    assert(t.store.calls == 0u && t.store.removed == 0u && t.store.added == 0u);
    assert(space_length64(t.store.space) == 6u);
    for (CettaIndex i = 0u; i < 5u; i++)
        assert(space_get_atom_id_at64(t.store.space, i) == before[i]);
    assert(trial_count(&t, "(written while admitting)") == 1u);
    trial_close(&t);
}

static void absence_admission_trial(CettaTransformDialect dialect, bool prepare,
                                    bool change_read_space) {
    Trial t;
    trial_open(&t, dialect, "(job left)");
    Space guard, unrelated;
    space_init_with_universe(&guard, t.store.space->native.universe);
    space_init_with_universe(&unrelated, t.store.space->native.universe);
    t.store.other = &guard;
    t.store.prepare = prepare;
    t.store.admission_space = change_read_space ? &guard : &unrelated;
    t.store.admission_adds = parse_one(&t.engine->persistent, "(blocked)");
    t.host.admit_take = admit_take;

    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire &self ((absent &m (blocked)) (take (job left))) done)",
        &answer);
    assert(t.store.take_admitted == 1u);
    assert(t.store.prepared == t.store.committed + t.store.discarded);
    assert(space_length64(t.store.admission_space) == 1u);
    if (change_read_space) {
        assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
        assert(atom_is_symbol(answer->expr.elems[2], "TransformReadViewInvalidated"));
        assert(t.store.calls == 0u && trial_count(&t, "(job left)") == 1u);
    } else {
        assert(outcome == CETTA_TRANSFORM_FIRED && t.store.removed == 1u);
        assert(trial_count(&t, "(job left)") == 0u);
    }
    space_free(&unrelated);
    space_free(&guard);
    trial_close(&t);
}

static void into_read_admission_trial(CettaTransformDialect dialect) {
    Trial t;
    trial_open(&t, dialect, "(destination)");
    Space source;
    space_init_with_universe(&source, t.store.space->native.universe);
    t.store.other = &source;
    t.store.drop = parse_one(&t.engine->persistent, "(ready)");
    space_add(&source, t.store.drop);
    t.host.admit_add = admit_add_removing_read;

    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire-into &self ((read &m (ready))) (made) &self)", &answer);
    assert(t.store.admitted == 1u && space_length64(&source) == 0u);
    assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
    assert(atom_is_symbol(answer->expr.elems[2], "TransformReadViewInvalidated"));
    assert(t.store.add_calls == 0u && trial_count(&t, "(made)") == 0u);
    space_free(&source);
    trial_close(&t);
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

/* A firing into a map space of policy POLICY that is also its source: (a 1),
 * (b 2) and (k 0) held, (a 1) taken, and (k 9), (b 2) and (m 5) made.  (k 9)
 * displaces (k 0) in its place under replace and is refused before anything
 * is taken under refuse; (b 2) the map holds already.  ADD_FAIL_AT refuses
 * that write, 0 none: the undo puts (k 0) back where (k 9) stood, passes
 * over (b 2), and adds (a 1) back after the atoms that stayed. */
static void map_trial(CettaTransformDialect dialect, SpaceMapPolicy policy,
                      size_t add_fail_at) {
    Trial t;
    trial_open(&t, dialect, "(session)");
    Space *map = calloc(1u, sizeof(*map));
    assert(map);
    space_init_with_universe(map, t.store.space->native.universe);
    map->kind = SPACE_KIND_MAP;
    space_set_map_policy(map, policy);
    t.store.space = map;
    const char *held[] = {"(a 1)", "(b 2)", "(k 0)"};
    for (size_t i = 0u; i < 3u; i++)
        space_add(map, parse_one(&t.engine->persistent, held[i]));
    t.host.admit_makes = admit_makes;
    t.store.add_fail_at = add_fail_at;
    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire-into &self ((take (a 1))) (, (k 9) (b 2) (m 5)) &self)", &answer);
    const char *after[3] = {"(b 2)", "(k 9)", "(m 5)"};
    if (policy == SPACE_MAP_REFUSE) {
        /* Refused before anything is taken: each place holds what it held. */
        assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
        assert(t.store.calls == 0u && t.store.add_calls == 0u);
        for (size_t i = 0u; i < 3u; i++)
            after[i] = held[i];
    } else if (add_fail_at == 0u) {
        assert(outcome == CETTA_TRANSFORM_FIRED && answer);
    } else {
        assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
        assert(atom_is_symbol(answer->expr.elems[2], "TestRefusal"));
        assert(!cetta_transform_error_undo_incomplete(answer));
        after[0] = "(b 2)";
        after[1] = "(k 0)";
        after[2] = "(a 1)";
    }
    assert(space_length64(map) == 3u);
    for (CettaIndex i = 0u; i < 3u; i++)
        assert(atom_alpha_eq(space_get_at64(map, i),
                             parse_one(&t.request, after[i])));
    space_free(map);
    free(map);
    trial_close(&t);
}

/* A firing into a set space that is also its source: (a 1) and (b 2) held,
 * (a 1) taken, and (c 3), (b 2), (d 4) and (a 1) made.  The set holds (b 2)
 * already, so its make adds nothing, and (a 1), gone with the take, comes
 * back with its make.  ADD_FAIL_AT refuses that write, 0 none: the undo
 * takes away only what the makes before it added, keeps (b 2), and puts
 * (a 1) back. */
static void set_trial(CettaTransformDialect dialect, size_t add_fail_at) {
    Trial t;
    trial_open(&t, dialect, "(session)");
    Space *set = calloc(1u, sizeof(*set));
    assert(set);
    space_init_with_universe(set, t.store.space->native.universe);
    set->kind = SPACE_KIND_SET;
    t.store.space = set;
    const char *held[] = {"(a 1)", "(b 2)"};
    for (size_t i = 0u; i < 2u; i++)
        space_add(set, parse_one(&t.engine->persistent, held[i]));
    t.host.admit_makes = admit_makes;
    t.store.add_fail_at = add_fail_at;
    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire-into &self ((take (a 1))) (, (c 3) (b 2) (d 4) (a 1)) &self)", &answer);
    if (add_fail_at == 0u) {
        assert(outcome == CETTA_TRANSFORM_FIRED && answer);
        assert(trial_count(&t, "(a 1)") == 1u && trial_count(&t, "(b 2)") == 1u &&
               trial_count(&t, "(c 3)") == 1u && trial_count(&t, "(d 4)") == 1u);
        assert(space_length64(set) == 4u);
    } else {
        assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
        assert(atom_is_symbol(answer->expr.elems[2], "TestRefusal"));
        assert(!cetta_transform_error_undo_incomplete(answer));
        /* The set holds what it held: (b 2) kept, (a 1) back. */
        assert(trial_count(&t, "(a 1)") == 1u && trial_count(&t, "(b 2)") == 1u);
        assert(trial_count(&t, "(c 3)") == 0u && trial_count(&t, "(d 4)") == 0u);
        assert(space_length64(set) == 2u);
    }
    space_free(set);
    free(set);
    trial_close(&t);
}

/* The copies of ATOM the firing's error lists under NAME (`lost` or `left`),
 * each entry (SPACE ATOM COPIES) naming the space the call named. */
static size_t undone(Trial *t, Atom *answer, const char *name, const char *atom) {
    assert(cetta_transform_error_undo_incomplete(answer));
    Atom *reason = answer->expr.elems[2];
    assert(reason->kind == ATOM_EXPR && reason->expr.len == 4u);
    assert(atom_is_symbol(reason->expr.elems[0], "TransformUndoIncomplete"));
    Atom *list = reason->expr.elems[strcmp(name, "lost") == 0 ? 2 : 3];
    assert(list->kind == ATOM_EXPR && list->expr.len >= 1u &&
           atom_is_symbol(list->expr.elems[0], name));
    Atom *wanted = parse_one(&t->request, atom);
    size_t copies = 0u;
    for (CettaExprIndex i = 1u; i < list->expr.len; i++) {
        Atom *entry = list->expr.elems[i];
        assert(entry->kind == ATOM_EXPR && entry->expr.len == 3u);
        assert(atom_is_symbol(entry->expr.elems[0], "&self"));
        assert(entry->expr.elems[2]->kind == ATOM_GROUNDED &&
               entry->expr.elems[2]->ground.gkind == GV_INT &&
               entry->expr.elems[2]->ground.ival > 0);
        if (atom_alpha_eq(entry->expr.elems[1], wanted))
            copies += (size_t)entry->expr.elems[2]->ground.ival;
    }
    return copies;
}

/* The entries the error lists under `lost` and under `left`. */
static size_t undone_entries(Atom *answer, int list) {
    return (size_t)answer->expr.elems[2]->expr.elems[list]->expr.len - 1u;
}

/* The firing of commit_trial with its last removal call refused, so that
 * the three copies taken before it go back, (job a), (job a), (job b) in
 * the order they left, and the host refusing the restoring addition REFUSE,
 * and ALSO when not 0: a copy the host does not take back is gone from the
 * store and named in the error, with the error the firing met, and no other
 * atom is touched.  With neither refused the firing answers its own error
 * alone. */
static void lost_trial(CettaTransformDialect dialect, bool prepare,
                       size_t refuse, size_t also) {
    Trial t;
    trial_open(&t, dialect, "(job a) (job a) (job b) (job c)");
    t.store.prepare = prepare;
    t.store.fail_at = dialect == CETTA_TRANSFORM_DIALECT_HE ? 4u : 3u;
    t.store.add_fail_at = refuse;
    t.store.add_fail_again_at = also;
    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire &self ((take (job a)) (take (job a)) (take (job b)) (take (job c))) done)",
        &answer);
    assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
    assert(t.store.calls == t.store.fail_at && t.store.add_calls == 3u);
    size_t lost_a = (refuse == 1u || refuse == 2u ? 1u : 0u) +
                    (also == 1u || also == 2u ? 1u : 0u);
    size_t lost_b = refuse == 3u || also == 3u ? 1u : 0u;
    if (lost_a + lost_b == 0u) {
        assert(!cetta_transform_error_undo_incomplete(answer));
        assert(atom_is_symbol(answer->expr.elems[2], "TestRefusal"));
    } else {
        /* The error is the firing's: its template, the error it met, and
         * each lost atom once, with its copies. */
        assert(atom_is_symbol(answer->expr.elems[1], "done"));
        Atom *cause = answer->expr.elems[2]->expr.elems[1];
        assert(atom_is_error(cause) && atom_is_symbol(cause->expr.elems[2], "TestRefusal"));
        assert(atom_alpha_eq(cause->expr.elems[1], parse_one(&t.request, "(job c)")));
        assert(undone(&t, answer, "lost", "(job a)") == lost_a);
        assert(undone(&t, answer, "lost", "(job b)") == lost_b);
        assert(undone(&t, answer, "lost", "(job c)") == 0u);
        assert(undone_entries(answer, 2) == (lost_a ? 1u : 0u) + (lost_b ? 1u : 0u));
        assert(undone_entries(answer, 3) == 0u);
    }
    /* The store is the store the firing found, less exactly what is lost. */
    assert(trial_count(&t, "(job a)") == 2u - lost_a);
    assert(trial_count(&t, "(job b)") == 1u - lost_b);
    assert(trial_count(&t, "(job c)") == 1u);
    assert(space_length64(t.store.space) == 4u - lost_a - lost_b);
    trial_close(&t);
}

/* The firing of into_trial with its second make refused at the write, so
 * that (made a) leaves the destination again, the third removal call, and
 * (job a) and (job b) go back, the third and fourth additions.  STAYS: the
 * host refuses that removal; REFUSE: it refuses that addition, 0 for none.
 * The made atom that stays is listed as left, the copy that does not go
 * back as lost, and the store differs from the one the firing found by
 * exactly those. */
static void into_lost_trial(CettaTransformDialect dialect, bool stays, size_t refuse) {
    Trial t;
    trial_open(&t, dialect, "(job a) (job a) (job b)");
    t.store.add_fail_at = 2u;
    t.store.add_fail_again_at = refuse;
    t.store.fail_at = stays ? 3u : 0u;
    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire-into &self ((take (job a)) (take (job b))) (, (made a) (made b) (made c)) &self)",
        &answer);
    assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
    assert(t.store.calls == 3u && t.store.add_calls == 4u);
    size_t lost_a = refuse == 3u ? 1u : 0u, lost_b = refuse == 4u ? 1u : 0u;
    size_t left_a = stays ? 1u : 0u;
    if (lost_a + lost_b + left_a == 0u) {
        assert(!cetta_transform_error_undo_incomplete(answer));
        assert(atom_is_symbol(answer->expr.elems[2], "TestRefusal"));
    } else {
        assert(atom_alpha_eq(answer->expr.elems[1],
                             parse_one(&t.request, "(, (made a) (made b) (made c))")));
        Atom *cause = answer->expr.elems[2]->expr.elems[1];
        assert(atom_is_error(cause) && atom_is_symbol(cause->expr.elems[2], "TestRefusal"));
        assert(atom_alpha_eq(cause->expr.elems[1], parse_one(&t.request, "(made b)")));
        assert(undone(&t, answer, "lost", "(job a)") == lost_a);
        assert(undone(&t, answer, "lost", "(job b)") == lost_b);
        assert(undone(&t, answer, "left", "(made a)") == left_a);
        assert(undone_entries(answer, 2) == lost_a + lost_b);
        assert(undone_entries(answer, 3) == left_a);
    }
    assert(trial_count(&t, "(job a)") == 2u - lost_a);
    assert(trial_count(&t, "(job b)") == 1u - lost_b);
    assert(trial_count(&t, "(made a)") == left_a);
    assert(trial_count(&t, "(made b)") == 0u && trial_count(&t, "(made c)") == 0u);
    assert(space_length64(t.store.space) == 3u - lost_a - lost_b + left_a);
    trial_close(&t);
}

/* The atoms SPACE holds are EXPECTED, in their order where ORDERED, else
 * each once. */
static void expect_held(Trial *t, Space *space, const char *const *expected,
                        size_t len, bool ordered) {
    assert(space_length64(space) == len);
    for (CettaIndex i = 0u; i < len; i++) {
        Atom *atom = parse_one(&t->request, expected[i]);
        assert(ordered ? atom_alpha_eq(space_get_at64(space, i), atom)
                       : stored(space, atom) == 1u);
    }
}

/* A firing that edits parts of atoms in a set space, &self, and in a map
 * space of policy replace, &m, whose last edit is refused at its write: the
 * first of the map's two edits puts its version, of the key of the second's
 * atom, in that atom's place, so the second finds no occurrence.  The set
 * holds (n a), (n h), (n c) and (n y); its edits are (n a) to (n x) where it
 * stands, (n c) to (n a) where it stands, the set holding (n a) no longer,
 * and (n h) to (n y), which the set holds already, so that the occurrence
 * only leaves.  The undo, newest first: (j 2) back in the place of (j 9),
 * and (k 1) back; (n h) back, (n y) kept; (n c) back for (n a), which no
 * longer stands where it was written (the occurrence of (n h) left before
 * it), so it is taken away and (n c) made; and (n a) back where (n x)
 * stands.  Each space holds what it held, the map in its order.  FAULT
 * refuses the removal of (n a): the set holds it still when (n x) is
 * restored, so the restore only takes (n x) away, and the error lists (n a)
 * as left, and nothing else. */
static void edit_trial(CettaTransformDialect dialect, bool fault) {
    Trial t;
    trial_open(&t, dialect, "(session)");
    Space *set = calloc(1u, sizeof(*set));
    Space *map = calloc(1u, sizeof(*map));
    assert(set && map);
    space_init_with_universe(set, t.store.space->native.universe);
    set->kind = SPACE_KIND_SET;
    space_init_with_universe(map, t.store.space->native.universe);
    map->kind = SPACE_KIND_MAP;
    space_set_map_policy(map, SPACE_MAP_REPLACE);
    t.store.space = set;
    t.store.other = map;
    const char *set_held[] = {"(n a)", "(n h)", "(n c)", "(n y)"};
    const char *map_held[] = {"(k 1)", "(j 2)", "(m 3)"};
    for (size_t i = 0u; i < 4u; i++)
        space_add(set, parse_one(&t.engine->persistent, set_held[i]));
    for (size_t i = 0u; i < 3u; i++)
        space_add(map, parse_one(&t.engine->persistent, map_held[i]));
    t.host.parts = true;
    t.host.admit_makes = admit_makes;
    t.store.fail_at = fault ? 1u : 0u;
    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire &self ((take (part:match a)) (take (part:match c)) (take (part:match h)) "
        "(take &m (part:match (k 1))) (take &m (part:match (j 2)))) (, x a y (j 9) (k 8)))",
        &answer);
    assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
    /* The removal of (n a), and the additions of (j 2), (k 1), (n h) and
     * (n c). */
    assert(t.store.calls == 1u && t.store.add_calls == 4u);
    Atom *refused = parse_one(&t.request, "(PartEditRefused absent)");
    if (!fault) {
        assert(!cetta_transform_error_undo_incomplete(answer));
        assert(atom_alpha_eq(answer->expr.elems[2], refused));
    } else {
        Atom *cause = answer->expr.elems[2]->expr.elems[1];
        assert(atom_is_error(cause) && atom_alpha_eq(cause->expr.elems[2], refused));
        assert(undone(&t, answer, "left", "(n a)") == 1u);
        assert(undone_entries(answer, 2) == 0u && undone_entries(answer, 3) == 1u);
    }
    const char *map_after[] = {"(j 2)", "(m 3)", "(k 1)"};
    expect_held(&t, set, set_held, 4u, false);
    expect_held(&t, map, map_after, 3u, true);
    if (!fault)
        assert(atom_alpha_eq(space_get_at64(set, 0u), parse_one(&t.request, "(n a)")));
    space_free(set);
    free(set);
    space_free(map);
    free(map);
    trial_close(&t);
}

static bool debit(void *context, uint64_t units) {
    return cetta_eval_episode_step(((Store *)context)->episode, units);
}

static CettaTransformOutcome decide(void *context, Arena *arena,
        const CettaTransformFiring *firing, Atom **error) {
    for (size_t i = 0; i < firing->port_count; ++i)
        if (firing->ports[i].answered) ++((Store *)context)->answers;
    CettaTransformOutcome status = cetta_transform_tcalc_decide(NULL, arena, firing, error);
    if (status == CETTA_TRANSFORM_FIRED)
        ((Store *)context)->decided++;
    return status;
}

/* A call is made once in the dialect. Selection can check the observed
 * row again, including its input, without repeating the effect. */
static void answer_trial(CettaTransformDialect dialect, bool drop) {
    Trial t;
    trial_open(&t, dialect, "(lock) (job left)");
    t.host.decide_firing = decide;
    if (drop) t.store.drop = parse_one(&t.engine->persistent, "(lock)");
    Atom *answer = NULL;
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire &self ((read (lock)) (take (job $x)) (let $y (code $x))) (out $x $y))",
        &answer);
    assert(t.store.evaluations == 1u);
    if (drop) {
        assert(outcome == CETTA_TRANSFORM_NONE && !answer && !t.store.removed);
        assert(trial_count(&t, "(job left)") == 1u);
    } else {
        assert(outcome == CETTA_TRANSFORM_FIRED && answer && t.store.removed == 1u);
        assert(trial_count(&t, "(job left)") == 0u);
        assert(t.store.decided == 1u && t.store.answers == 1u);
    }

    /* Read the same variable through two different call positions.
     * Altering the answer or trying to consume it cannot be admitted. */
    Atom *out = parse_one(&t.request, "ok");
    CettaTransformPort read = {.answered = CETTA_TRANSFORM_CALL, .pattern = parse_one(&t.request, "($x (code $x))"),
        .receipt = parse_one(&t.request, "(ok (code ok))")};
    CettaTransformFiring firing = {.dialect = dialect, .ports = &read, .port_count = 1u,
        .publication = out, .expected = &out, .expected_count = 1u};
    Atom *error = NULL;
    assert(cetta_transform_tcalc_decide(NULL, &t.request, &firing, &error) == CETTA_TRANSFORM_FIRED);
    read.take = true;
    assert(cetta_transform_tcalc_decide(NULL, &t.request, &firing, &error) == CETTA_TRANSFORM_NONE);
    read.take = false;
    read.receipt = parse_one(&t.request, "(ok (code changed))");
    assert(cetta_transform_tcalc_decide(NULL, &t.request, &firing, &error) == CETTA_TRANSFORM_NONE);

    /* Equality of pattern and receipt is insufficient. Cardinality and
     * the mode of the region still constrain the admitted read. */
    Atom *empty = parse_one(&t.request, "()");
    Atom *single = parse_one(&t.request, "(value)");
    Atom *twice = parse_one(&t.request, "(value value)");
    read.space = t.store.space;
    read.view = space_read_token(read.space);
    read.answered = CETTA_TRANSFORM_SINGLETON;
    read.pattern = read.receipt = twice;
    assert(cetta_transform_tcalc_decide(NULL, &t.request, &firing, &error) == CETTA_TRANSFORM_NONE);
    read.pattern = read.receipt = empty;
    assert(cetta_transform_tcalc_decide(NULL, &t.request, &firing, &error) == CETTA_TRANSFORM_NONE);
    read.pattern = read.receipt = single;
    assert(cetta_transform_tcalc_decide(NULL, &t.request, &firing, &error) == CETTA_TRANSFORM_FIRED);
    read.answered = CETTA_TRANSFORM_ABSENCE;
    assert(cetta_transform_tcalc_decide(NULL, &t.request, &firing, &error) == CETTA_TRANSFORM_NONE);
    read.pattern = read.receipt = empty;
    assert(cetta_transform_tcalc_decide(NULL, &t.request, &firing, &error) == CETTA_TRANSFORM_FIRED);
    read.answered = CETTA_TRANSFORM_COLLECTION;
    read.pattern = read.receipt = twice;
    assert(cetta_transform_tcalc_decide(NULL, &t.request, &firing, &error) == CETTA_TRANSFORM_FIRED);
    read.take = true;
    assert(cetta_transform_tcalc_decide(NULL, &t.request, &firing, &error) == CETTA_TRANSFORM_NONE);
    assert(t.store.evaluations == 1u);
    trial_close(&t);
}

/* A host pull lends a value under the requested demand. Observing the
 * cursor between pulls does not spend the source purse. */
static uint64_t completion_trial(CettaTransformDialect dialect, CettaTransformDemand demand,
                                 int budget, bool cuts_after_first) {
    Trial t;
    trial_open(&t, dialect, "(job a) (job b) (job c)");
    CettaEvalEpisode episode = cetta_eval_episode_begin(NULL, budget);
    t.store.episode = &episode;
    t.host.decide_firing = decide;
    if (budget >= 0)
        t.host.spend = debit;
    Atom *sources = NULL, *instance = NULL, *error = NULL;
    assert(cetta_transform_prepare(&t.request, parse_one(&t.request, "(take (job $j))"),
        parse_one(&t.request, "(done $j)"), dialect, false, false, NULL, &sources, &instance, &error));
    Atom *self = parse_one(&t.request, "&self");
    CettaTransformRun *cursor = cetta_transform_run_open(self, sources, instance, self,
                                                          &t.host, demand);
    assert(cursor);
    CettaTransformObservation status = cetta_transform_run_observation(cursor);
    assert(status.demand == demand && status.completion == CETTA_TRANSFORM_PENDING);
    Atom *value = NULL;
    assert(cetta_transform_run_next(cursor, &value) == CETTA_TRANSFORM_FIRED && value);
    uint64_t spent = episode.steps_spent;
    status = cetta_transform_run_observation(cursor);
    assert(status.demand == demand && status.completion == CETTA_TRANSFORM_PENDING);
    assert(episode.steps_spent == spent && t.store.removed == 1u);
    if (cuts_after_first) {
        assert(episode.budget_remaining == 0u);
        assert(cetta_transform_run_next(cursor, &value) == CETTA_TRANSFORM_INTERRUPTED);
        assert(cetta_transform_run_next(cursor, &value) == CETTA_TRANSFORM_NONE);
        status = cetta_transform_run_observation(cursor);
        assert(status.completion == CETTA_TRANSFORM_INCOMPLETE &&
               status.stop == CETTA_TRANSFORM_INTERRUPTED);
        assert(episode.completion == CETTA_EVAL_INCOMPLETE_FUEL && episode.steps_spent == spent);
        assert(t.store.removed == 1u && t.store.decided == 0u);
    } else if (demand == CETTA_TRANSFORM_FIRST_FIRING) {
        assert(cetta_transform_run_next(cursor, &value) == CETTA_TRANSFORM_NONE);
        status = cetta_transform_run_observation(cursor);
        assert(status.completion == CETTA_TRANSFORM_SELECTED_FIRING_COMPLETE &&
               status.stop == CETTA_TRANSFORM_NONE && t.store.removed == 1u);
    } else {
        while (cetta_transform_run_next(cursor, &value) == CETTA_TRANSFORM_FIRED)
            assert(value);
        status = cetta_transform_run_observation(cursor);
        assert(status.completion == CETTA_TRANSFORM_EXHAUSTED &&
               status.stop == CETTA_TRANSFORM_NONE && t.store.removed == 3u);
    }
    if (budget < 0)
        assert(t.store.decided > 0u);
    assert(status.demand == demand);
    cetta_transform_run_close(cursor);
    trial_close(&t);
    return spent;
}

/* A destination need not occur in a premise. Even then, a change to
 * it during admission invalidates the selection. A stable firing holds
 * both guards until the last write, including any restoration. */
static void publication_trial(CettaTransformDialect dialect, bool concurrent, bool change, bool fail) {
    Trial t;
    trial_open(&t, dialect, "(job left)");
    Space destination;
    space_init_with_universe(&destination, t.store.space->native.universe);
    t.store.other = &destination;
    t.store.expect_cut = true;
    t.host.admit_take = admit_take;
    if (change) {
        t.store.admission_space = &destination;
        t.store.admission_adds = parse_one(&t.engine->persistent, "(outside)");
    }
    if (fail) t.store.add_fail_at = 1u;
    Atom *answer = NULL;
    if (concurrent) cetta_shared_transition_scope_enter();
    CettaTransformOutcome outcome = trial_fire(&t,
        "(tf:fire-into &self ((take (job $x))) (done $x) &m)", &answer);
    assert(!space_guard_held(t.store.space) && !space_guard_held(&destination));
    if (concurrent) cetta_shared_transition_scope_leave();
    if (change) {
        assert(outcome == CETTA_TRANSFORM_ERROR && answer && atom_is_error(answer));
        assert(atom_is_symbol(answer->expr.elems[2], "TransformReadViewInvalidated"));
        assert(t.store.removed == 0 && t.store.added == 0);
        assert(stored(&destination, t.store.admission_adds) == 1u);
    } else if (fail) {
        assert(outcome == CETTA_TRANSFORM_ERROR && t.store.removed == 1u);
        assert(!space_length64(&destination));
    } else {
        assert(outcome == CETTA_TRANSFORM_FIRED && t.store.removed == 1u && t.store.added == 1u);
        assert(stored(&destination, parse_one(&t.request, "(done left)")) == 1u);
    }
    assert(trial_count(&t, "(job left)") == (change || fail ? 1u : 0u));
    space_free(&destination);
    trial_close(&t);
}

int main(void) {
    for (int d = 0; d < 2; d++) {
        CettaTransformDialect dialect = d ? CETTA_TRANSFORM_DIALECT_PETTA : CETTA_TRANSFORM_DIALECT_HE;
        for (int concurrent = 0; concurrent < 2; ++concurrent) {
            publication_trial(dialect, concurrent, false, false);
            publication_trial(dialect, concurrent, false, true);
            publication_trial(dialect, concurrent, true, false);
        }
        answer_trial(dialect, false);
        answer_trial(dialect, true);
        (void)completion_trial(dialect, CETTA_TRANSFORM_FIRST_FIRING, -1, false);
        (void)completion_trial(dialect, CETTA_TRANSFORM_COLLECT, -1, false);
        uint64_t debit_first = completion_trial(dialect, CETTA_TRANSFORM_COLLECT, 1024, false);
        assert(debit_first > 0u && debit_first < 1024u);
        (void)completion_trial(dialect, CETTA_TRANSFORM_COLLECT, (int)debit_first, true);
    }
    puts("PASS: Transform reports selected firing, exhaustion and source interruption separately");
    struct { CettaTransformDialect dialect; bool prepare; const char *name; } routes[] = {
        {CETTA_TRANSFORM_DIALECT_HE, false, "HE removals of one copy"},
        {CETTA_TRANSFORM_DIALECT_PETTA, false, "PeTTa takes"},
        {CETTA_TRANSFORM_DIALECT_PETTA, true, "PeTTa takes, the first prepared"},
    };
    for (size_t r = 0u; r < sizeof(routes) / sizeof(routes[0]); r++) {
        size_t calls = commit_trial(routes[r].dialect, routes[r].prepare, 0u);
        for (size_t fail_at = 1u; fail_at <= calls; fail_at++)
            commit_trial(routes[r].dialect, routes[r].prepare, fail_at);
        printf("PASS: %s: a refusal at each of %zu removal calls leaves the store holding the atoms it held\n",
               routes[r].name, calls);
    }
    for (size_t r = 0u; r < sizeof(routes) / sizeof(routes[0]); r++) {
        admission_trial(routes[r].dialect, routes[r].prepare, false);
        admission_trial(routes[r].dialect, routes[r].prepare, true);
        admission_write_trial(routes[r].dialect, routes[r].prepare);
        absence_admission_trial(routes[r].dialect, routes[r].prepare, false);
        absence_admission_trial(routes[r].dialect, routes[r].prepare, true);
        into_read_admission_trial(routes[r].dialect);
    }
    puts("PASS: a take the admission refuses is refused before any removal call, each position of the store holding the term it held, in HE and PeTTa, with and without a prepared first take; an admission that writes the store leaves the firing unfired, nothing removed from a store it was not validated on");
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
    for (int d = 0; d < 2; d++) {
        CettaTransformDialect dialect = d ? CETTA_TRANSFORM_DIALECT_PETTA
                                          : CETTA_TRANSFORM_DIALECT_HE;
        map_trial(dialect, SPACE_MAP_REFUSE, 0u);
        for (size_t fail_at = 0u; fail_at <= 3u; fail_at++)
            map_trial(dialect, SPACE_MAP_REPLACE, fail_at);
    }
    puts("PASS: a firing into a map space that is also its source, in HE and PeTTa: a make whose key another atom holds is refused before anything is taken; under replace, one refused at each of 3 writes is undone exactly, the displaced atom back in its place and an atom the map held already kept");
    for (int d = 0; d < 2; d++) {
        CettaTransformDialect dialect = d ? CETTA_TRANSFORM_DIALECT_PETTA
                                          : CETTA_TRANSFORM_DIALECT_HE;
        for (size_t fail_at = 0u; fail_at <= 4u; fail_at++)
            set_trial(dialect, fail_at);
    }
    puts("PASS: a firing into a set space that is also its source, in HE and PeTTa: one refused at each of 4 writes is undone exactly, an atom the set held already kept and the taken atom back");
    for (size_t r = 0u; r < sizeof(routes) / sizeof(routes[0]); r++) {
        lost_trial(routes[r].dialect, routes[r].prepare, 0u, 0u);
        for (size_t refuse = 1u; refuse <= 3u; refuse++) {
            lost_trial(routes[r].dialect, routes[r].prepare, refuse, 0u);
            for (size_t also = refuse + 1u; also <= 3u; also++)
                lost_trial(routes[r].dialect, routes[r].prepare, refuse, also);
        }
    }
    for (int d = 0; d < 2; d++) {
        CettaTransformDialect dialect = d ? CETTA_TRANSFORM_DIALECT_PETTA
                                          : CETTA_TRANSFORM_DIALECT_HE;
        for (int stays = 0; stays < 2; stays++)
            for (size_t refuse = 0u; refuse <= 4u; refuse += refuse ? 1u : 3u)
                into_lost_trial(dialect, stays != 0, refuse);
    }
    puts("PASS: a copy the host does not take back, at each of 3 restoring additions alone and in pairs, and a made atom it does not give up, are named in the firing's error with the error it met, and the store differs from the one the firing found by exactly those, in HE and PeTTa");
    for (int d = 0; d < 2; d++) {
        CettaTransformDialect dialect = d ? CETTA_TRANSFORM_DIALECT_PETTA
                                          : CETTA_TRANSFORM_DIALECT_HE;
        edit_trial(dialect, false);
        edit_trial(dialect, true);
    }
    puts("PASS: a firing that edits parts in a set and a map space, refused at its last write, is undone by what each write did, in HE and PeTTa: a version the set held already kept, a displaced atom back in its place, an occurrence that moved since its write restored by a take and a make; a restore that finds its atom held already only takes the version away, and the error names no atom the store does not hold");
    return 0;
}
