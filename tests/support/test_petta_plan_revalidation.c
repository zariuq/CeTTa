#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "eval.h"
#include "parser.h"
#include "petta_program.h"
#include "symbol.h"

static Atom *parse(Arena *arena, const char *source) {
    Atom **forms = NULL;
    int count = parse_metta_text(source, arena, &forms);
    assert(count == 1 && forms);
    Atom *atom = forms[0];
    free(forms);
    return atom;
}

static void add_atom(PettaProgram *program, Space *space, Atom *equation) {
    const PettaPlanNode *plan = petta_program_plan_dynamic_add(program, equation);
    assert(plan);
    CettaCount before = space_length64(space);
    space_add(space, equation);
    assert(space_length64(space) == before + 1u);
    assert(petta_program_note_add(program, space, space_get_at64(space, before), plan));
}

static void add(PettaProgram *program, Space *space, Arena *arena,
                const char *source) {
    add_atom(program, space, parse(arena, source));
}

static PettaCandidateSnapshotLease take_lease(PettaProgram *program, Space *space,
                                          Arena *arena, const char *name) {
    PettaCandidateSnapshotLease lease = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, space,
        symbol_intern_cstr(g_symbols, name), &lease, NULL));
    if (lease.len != 1u || !lease.items[0].rhs_plan) fprintf(stderr, "%s len=%zu plan=%p\n", name, lease.len, lease.len ? (void *)lease.items[0].rhs_plan : NULL);
    assert(lease.len == 1u && lease.items[0].rhs_plan);
    return lease;
}

static const PettaPlanNode *body_plan(const PettaCandidateSnapshotLease *lease,
                                     bool graded) {
    const PettaPlanNode *rhs = lease->items[0].rhs_plan;
    return graded ? petta_plan_child(rhs, 1u) : rhs;
}

static void check(bool live, const char *declaration, bool graded) {
    Arena arena;
    Space space;
    arena_init(&arena);
    space_init(&space);
    PettaProgram *program = petta_program_new();
    assert(program);
    if (graded)
        petta_program_enable_graded_equations(program);
    if (live)
        assert(petta_program_enable_plan_revalidation(program));
    assert(petta_program_synchronize_space(program, &space));
    add(program, &space, &arena, declaration);
    add(program, &space, &arena, "(= (unrelated) (inert 1))");
    Atom *element = parse(&arena, "(future 1)");
    add_atom(program, &space, atom_expr3(&arena, atom_symbol(&arena, "="),
        parse(&arena, "(held)"), atom_list(&arena, &element, 1u)));
    PettaCandidateSnapshotLease old = take_lease(program, &space, &arena, "caller");
    PettaCandidateSnapshotLease unrelated = take_lease(program, &space, &arena, "unrelated");
    PettaCandidateSnapshotLease held = take_lease(program, &space, &arena, "held");
    const PettaPlanNode *old_plan = body_plan(&old, graded);
    assert(old_plan->role == PETTA_PLAN_DATA);
    assert(held.items[0].rhs_plan->role == PETTA_PLAN_VALUE);
    add(program, &space, &arena, "(= (elsewhere) 9)");
    PettaCandidateSnapshotLease same = take_lease(program, &space, &arena, "caller");
    assert(body_plan(&same, graded) == old_plan);
    petta_program_candidate_snapshot_lease_release(&same);

    /* Publish a new callable name. The old invocation remains intact. */
    add(program, &space, &arena, "(= (future $x) (+ $x 1))");
    PettaCandidateSnapshotLease current = take_lease(program, &space, &arena, "caller");
    assert(body_plan(&current, graded)->role ==
           (live ? PETTA_PLAN_STATIC_CALL : PETTA_PLAN_DATA));
    assert((body_plan(&current, graded) == old_plan) == !live);
    assert(body_plan(&old, graded) == old_plan && old_plan->role == PETTA_PLAN_DATA);
    assert(current.items[0].occurrence.read.instance_id == old.items[0].occurrence.read.instance_id);
    assert(current.items[0].occurrence.logical_index == old.items[0].occurrence.logical_index);
    if (graded) {
        SpaceEquationOccurrence authored;
        Atom *grade = NULL, *admission = NULL;
        assert(space_rule_occurrence_resolve_view(current.items[0].occurrence,
            CETTA_RULE_SYNTAX_ORDINARY, true, &authored));
        assert(authored.equation->expr.len == parse(&arena, declaration)->expr.len);
        assert(space_equation_view(authored.equation, true, NULL, NULL, &grade));
        if (atom_is_symbol_id(authored.equation->expr.elems[0], g_builtin_syms.equals)) {
            Atom *where = authored.equation->expr.elems[3];
            assert(where->kind == ATOM_EXPR);
            if (where->expr.len == 3u)
                admission = where->expr.elems[2];
        } else if (authored.equation->expr.len == 5u) {
            admission = authored.equation->expr.elems[4];
        }
        assert(atom_eq(grade, atom_int(&arena, 2)));
        assert((admission != NULL) == (strstr(declaration, "admit") != NULL));
        if (admission)
            assert(atom_is_symbol(space_grade_admission_predicate(admission), "allow"));
    }
    const PettaPlanNode *argument = petta_plan_child(body_plan(&current, graded), 1u);
    assert(argument && (graded || argument->has_equation_variable_slot));

    PettaCandidateSnapshotLease other = take_lease(program, &space, &arena, "unrelated");
    PettaCandidateSnapshotLease held_after = take_lease(program, &space, &arena, "held");
    assert(other.items[0].rhs_plan == unrelated.items[0].rhs_plan);
    assert(held_after.items[0].rhs_plan == held.items[0].rhs_plan);

    /* New immutable views publish the same current plan. */
    PettaProgramRevisionView *view = petta_program_revision_view_capture(program, &space);
    assert(view);
    PettaProgramRevisionProjection projection = {0};
    assert(petta_program_revision_view_bind(view, &space, &projection));
    PettaCandidateSnapshotLease projected = {0};
    assert(petta_program_revision_view_source_candidate_lease(&projection, &space,
        symbol_intern_cstr(g_symbols, "caller"), &projected, NULL));
    assert(projected.len == 1u);
    assert(projected.items[0].rhs_plan == current.items[0].rhs_plan);
    petta_program_candidate_snapshot_lease_release(&projected);
    petta_program_revision_view_free(view);
    petta_program_candidate_snapshot_lease_release(&held_after);
    petta_program_candidate_snapshot_lease_release(&other);
    petta_program_candidate_snapshot_lease_release(&current);
    petta_program_candidate_snapshot_lease_release(&held);
    petta_program_candidate_snapshot_lease_release(&unrelated);
    petta_program_candidate_snapshot_lease_release(&old);
    petta_program_free(program);
    space_free(&space);
    arena_free(&arena);
}

static void check_mutations(void) {
    Arena arena;
    Space space, replacement;
    arena_init(&arena);
    space_init(&space);
    space_init(&replacement);
    PettaProgram *program = petta_program_new();
    assert(petta_program_enable_plan_revalidation(program));
    assert(petta_program_synchronize_space(program, &space));
    Atom *prefix = parse(&arena, "(= (prefix) 0)");
    Atom *future = parse(&arena, "(= (future $x) (+ $x 1))");
    add_atom(program, &space, prefix);
    add(program, &space, &arena, "(= (caller) (future 1))");
    add_atom(program, &space, future);
    PettaCandidateSnapshotLease saved = take_lease(program, &space, &arena, "caller");
    assert(saved.items[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);

    /* Removing a lower catalog position moves its neighbour's record too. */
    assert(space_remove(&space, prefix));
    petta_program_note_remove_one(program, &space, prefix);
    assert(space_remove(&space, future));
    petta_program_note_remove_one(program, &space, future);
    PettaCandidateSnapshotLease removed = take_lease(program, &space, &arena, "caller");
    assert(removed.items[0].rhs_plan->role == PETTA_PLAN_DATA);
    assert(saved.items[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);

    /* Compact revalidated and newly appended atoms together. */
    add_atom(program, &space, prefix);
    add_atom(program, &space, prefix);
    add_atom(program, &space, future);
    while (space_remove(&space, prefix)) {}
    petta_program_note_remove_all(program, &space, prefix);
    PettaCandidateSnapshotLease restored = take_lease(program, &space, &arena, "caller");
    assert(restored.items[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);

    /* Replacement must not reuse the previous catalog's revalidation. */
    assert(petta_program_synchronize_space(program, &replacement));
    add(program, &replacement, &arena, "(= (caller) (second 2))");
    while (space_length64(&space))
        assert(space_remove(&space, space_get_at64(&space, 0u)));
    for (CettaIndex i = 0u; i < space_length64(&replacement); i++)
        space_add(&space, space_get_at64(&replacement, i));
    assert(petta_program_replace_space(program, &space, &replacement));
    PettaCandidateSnapshotLease replaced = take_lease(program, &space, &arena, "caller");
    assert(replaced.items[0].rhs_plan->role == PETTA_PLAN_DATA);
    assert(restored.items[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);
    add(program, &space, &arena, "(= (second $x) (+ $x 2))");
    PettaCandidateSnapshotLease latest = take_lease(program, &space, &arena, "caller");
    assert(latest.items[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(replaced.items[0].rhs_plan->role == PETTA_PLAN_DATA);

    petta_program_candidate_snapshot_lease_release(&latest);
    petta_program_candidate_snapshot_lease_release(&replaced);
    petta_program_candidate_snapshot_lease_release(&restored);
    petta_program_candidate_snapshot_lease_release(&removed);
    petta_program_candidate_snapshot_lease_release(&saved);
    petta_program_free(program);
    space_free(&replacement);
    space_free(&space);
    arena_free(&arena);
}

typedef struct {
    const char *refuse_site;
    bool allow_different_rows;
    size_t atom_reads, head_bytes, scratch;
} SnapshotRead;

static bool snapshot_scalar(void *context, const char *site,
                            uint64_t left, uint64_t right) {
    SnapshotRead *read = context;
    (void)left; (void)right;
    if (!strcmp(site, "program.plan.refresh.head.byte"))
        read->head_bytes++;
    return !read->refuse_site || strcmp(site, read->refuse_site);
}

static bool snapshot_atom(void *context, const char *site,
                          const Atom *left, const Atom *right) {
    SnapshotRead *read = context;
    (void)site;
    read->atom_reads++;
    return read->allow_different_rows || left == right;
}

static bool snapshot_service(void *context, const char *site,
                             size_t work, size_t scratch) {
    SnapshotRead *read = context;
    (void)site; (void)work;
    assert(scratch <= SIZE_MAX - read->scratch);
    read->scratch += scratch;
    return true;
}

static void snapshot_release(void *context, size_t scratch) {
    SnapshotRead *read = context;
    assert(scratch <= read->scratch);
    read->scratch -= scratch;
}

static int compare_programs(PettaProgram *left, Space *left_space,
                            PettaProgram *right, Space *right_space,
                            SnapshotRead *context) {
    CettaCheckpointCompare read = {.context=context, .scalar=snapshot_scalar,
        .atom=snapshot_atom, .service=snapshot_service,
        .service_release=snapshot_release};
    int result = petta_program_snapshot_semantics_compare(
        left, left_space, right, right_space, &read);
    assert(!context->scratch);
    return result;
}

static PettaProgram *snapshot_program(Space *space, bool live) {
    PettaProgram *program = petta_program_new();
    assert(program);
    petta_program_enable_graded_equations(program);
    if (live)
        assert(petta_program_enable_plan_revalidation(program));
    assert(petta_program_prepare_space(program, space));
    return program;
}

static void check_snapshot_observation(void) {
    Arena arena;
    Space space;
    arena_init(&arena);
    space_init(&space);
    PettaProgram *left = snapshot_program(&space, true);
    add(left, &space, &arena, "(= (plain $x) (future $x))");
    add(left, &space, &arena, "(=w (graded $x) (future $x) 2)");
    add(left, &space, &arena, "(=w (guarded $x) (future $x) 2 (admit allow))");
    add(left, &space, &arena, "(= (where-graded $x) (future $x) (where 2 (admit allow)))");
    assert(petta_program_prepare_space(left, &space));
    PettaProgram *right = snapshot_program(&space, true);
    SnapshotRead read = {0};
    assert(compare_programs(left, &space, right, &space, &read) == 1);
    /* Only authored rows must be copy-map edges. Each program constructs its
     * own lowered syntax and canonical equation-variable templates. */
    assert(read.atom_reads == space_length64(&space));
    read = (SnapshotRead){.refuse_site="program.plan.refresh.expression"};
    assert(compare_programs(left, &space, right, &space, &read) == -1);
    read = (SnapshotRead){0};
    assert(compare_programs(left, &space, right, &space, &read) == 1);
    PettaProgram *frozen = snapshot_program(&space, false);
    read = (SnapshotRead){0};
    assert(compare_programs(left, &space, frozen, &space, &read) == 0);
    petta_program_free(frozen);
    petta_program_free(right);
    petta_program_free(left);
    space_free(&space);
    arena_free(&arena);
}

static void check_unregistered_heads(bool held) {
    Arena arena;
    Space spaces[2];
    PettaProgram *programs[2];
    Atom *heads[2];
    const char *names[] = {"late-unregistered-a", "late-unregistered-b"};
    arena_init(&arena);
    for (size_t i = 0u; i < 2u; i++) {
        space_init(&spaces[i]);
        programs[i] = snapshot_program(&spaces[i], true);
        heads[i] = atom_symbol_data(&arena, names[i]);
        Atom *rhs = atom_expr2(&arena, heads[i], atom_int(&arena, 1));
        if (held)
            rhs = atom_list(&arena, &rhs, 1u);
        Atom *fields[] = {atom_symbol(&arena, "=w"),
            parse(&arena, "(latent-caller)"), rhs, atom_int(&arena, 2)};
        add_atom(programs[i], &spaces[i], atom_expr(&arena, fields, 4u));
        assert(petta_program_synchronize_space(programs[i], &spaces[i]));
        assert((atom_symbol_current_id(heads[i]) == SYMBOL_ID_NONE)
               == (CETTA_MANAGED_SYMBOLS != 0));
    }
    PettaProgram *peer = snapshot_program(&spaces[0], true);
    SnapshotRead read = {0};
    assert(compare_programs(programs[0], &spaces[0], peer, &spaces[0], &read) == 1);
    assert((read.head_bytes != 0u) == (!held && CETTA_MANAGED_SYMBOLS));
    if (!held && CETTA_MANAGED_SYMBOLS) {
        read = (SnapshotRead){.refuse_site="program.plan.refresh.head.byte"};
        assert(compare_programs(programs[0], &spaces[0], peer, &spaces[0], &read) == -1);
        read = (SnapshotRead){0};
        assert(compare_programs(programs[0], &spaces[0], peer, &spaces[0], &read) == 1);
    }
    /* A deliberately permissive row visitor isolates the refresh footprint.
     * It is not an admitted source-image relation. Equal missing IDs cannot
     * hide distinct future callable names; held values expose neither name. */
    read = (SnapshotRead){.allow_different_rows=true};
    assert(compare_programs(programs[0], &spaces[0], programs[1], &spaces[1], &read)
           == (held ? 1 : 0));
    assert((read.head_bytes != 0u) == (!held && CETTA_MANAGED_SYMBOLS));
    petta_program_free(peer);
    for (size_t i = 0u; i < 2u; i++) {
        petta_program_free(programs[i]);
        space_free(&spaces[i]);
    }
    arena_free(&arena);
}

/* The catalog is populated by the Space here, without any prebuilt
 * occurrence plans. Read only a subset before changing the interpretation. */
static void check_demand(void) {
    Arena arena;
    Space space;
    arena_init(&arena);
    space_init(&space);
    PettaProgram *program = petta_program_new();
    assert(petta_program_enable_plan_revalidation(program));
    space_add(&space, parse(&arena, "(= (entry $x) (later $x))"));
    space_add(&space, parse(&arena, "(= (later $x) (missing $x))"));
    space_add(&space, parse(&arena, "(= (snapshot $x) (missing $x))"));
    space_add(&space, parse(&arena, "(= (unused $x) (other $x))"));
    assert(petta_program_synchronize_space(program, &space));

    PettaCandidateSnapshotLease first = take_lease(program, &space, &arena, "entry");
    assert(first.items[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(first.items[0].equation_template);
    const PettaPlanNode *arg = petta_plan_child(first.items[0].rhs_plan, 1u);
    assert(arg && arg->has_equation_variable_slot);

    /* A new head is visible when an as yet unread body is entered. */
    Atom *inserted = parse(&arena, "(= (missing $x) $x)");
    space_add(&space, inserted);
    assert(petta_program_synchronize_space(program, &space));
    PettaCandidateSnapshotLease active = take_lease(program, &space, &arena, "later");
    assert(active.items[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);

    /* Capture forces all remaining bodies. A source lease outlives the
     * interpretation it borrowed, and the next live call is reclassified. */
    PettaProgramRevisionView *view = petta_program_revision_view_capture(program, &space);
    PettaProgramRevisionProjection projection = {0};
    assert(view && petta_program_revision_view_bind(view, &space, &projection));
    PettaCandidateSnapshotLease saved = {0};
    assert(petta_program_revision_view_source_candidate_lease(&projection, &space,
        atom_symbol_current_id(atom_symbol(&arena, "snapshot")), &saved, NULL));
    assert(saved.len == 1u && saved.items[0].rhs_plan &&
           saved.items[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(space_remove(&space, inserted));
    assert(petta_program_synchronize_space(program, &space));
    PettaCandidateSnapshotLease current = take_lease(program, &space, &arena, "snapshot");
    assert(current.items[0].rhs_plan->role == PETTA_PLAN_DATA);
    assert(current.items[0].source_root == saved.items[0].source_root);
    assert(saved.items[0].rhs_plan->role == PETTA_PLAN_STATIC_CALL);
    assert(!petta_program_revision_projection_current(&projection, &space));

    /* Exact and wildcard occurrences interleave in source order. */
    space_add(&space, parse(&arena, "(= ($head $arg) wildcard)"));
    space_add(&space, parse(&arena, "(= (entry $x) (later $x))"));
    assert(petta_program_synchronize_space(program, &space));
    PettaCandidateSnapshotLease ordered = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(program, &space,
        atom_symbol_current_id(atom_symbol(&arena, "entry")), &ordered, NULL));
    assert(ordered.len == 3u && ordered.items[0].source_root == first.items[0].source_root);
    for (size_t i = 0u; i < ordered.len; ++i) {
        assert(ordered.items[i].rhs_plan);
        if (i) assert(ordered.items[i - 1].occurrence.logical_index <
                      ordered.items[i].occurrence.logical_index);
    }
    assert(ordered.items[0].source_root != ordered.items[2].source_root);
    petta_program_candidate_snapshot_lease_release(&ordered);
    petta_program_candidate_snapshot_lease_release(&current);
    petta_program_candidate_snapshot_lease_release(&saved);
    petta_program_revision_view_free(view);
    petta_program_candidate_snapshot_lease_release(&active);
    petta_program_candidate_snapshot_lease_release(&first);
    petta_program_free(program);
    space_free(&space);
    arena_free(&arena);
    puts("PASS: live catalog demand, unentered definitions, captures and wildcard order");
}

/* ── Definitions of one's own ───────────────────────────────────────────────
 *
 * A transaction works on copies of spaces, and what it defines there is
 * callable for it alone.  Whoever calls takes the plan that the definitions
 * he sees give, however the calls of several viewers take turns. */

enum { VIEWED = 3, VIEWERS = 3, NESTED = 3, LARGE = 68, NAMES = 4 };

typedef struct Copies {
    struct Copies *around;
    Space *of[VIEWED], *copy[VIEWED];
    PettaTransactionCatalog *catalog[VIEWED];
    size_t count;
} Copies;

typedef struct {
    Copies *copies;     /* of the innermost transaction; NULL: public */
    unsigned depth;
    PettaProgramPrivateScope scope;
} Viewer;

typedef struct {
    PettaProgram *program;
    Space spaces[VIEWED];
    Viewer viewers[VIEWERS];
    Arena arena;
    uint64_t draws;
    unsigned compared[4];
} Views;

static PettaTransactionCatalog *viewed_catalog(void *raw, const Space *space) {
    for (Copies *at = ((Viewer *)raw)->copies; at; at = at->around)
        for (size_t i = 0u; i < at->count; i++)
            if (at->copy[i] == space)
                return at->catalog[i];
    return NULL;
}

static Space *viewed(void *raw, Space *space) {
    for (Space *before = NULL; before != space;) {
        before = space;
        for (Copies *at = ((Viewer *)raw)->copies; at; at = at->around)
            for (size_t i = 0u; i < at->count; i++)
                if (at->of[i] == space)
                    space = at->copy[i];
    }
    return space;
}

static Space *viewed_copy_at(void *raw, size_t index) {
    for (Copies *at = ((Viewer *)raw)->copies; at; at = at->around) {
        if (index < at->count)
            return at->copy[index];
        index -= at->count;
    }
    return NULL;
}

static void view_begin(Views *views, Viewer *viewer) {
    viewer->scope = (PettaProgramPrivateScope){.program = views->program, .context = viewer,
        .catalog = viewed_catalog, .map = viewed, .image_at = viewed_copy_at};
    petta_program_private_scope_enter(&viewer->scope);
}

static void view_end(Viewer *viewer) {
    petta_program_private_scope_leave(&viewer->scope);
}

/* Where the viewer writes: in a transaction its own copy, made when it is first needed. */
static Space *written(Views *views, Viewer *viewer, unsigned index) {
    Space *space = viewed(viewer, &views->spaces[index]);
    Copies *own = viewer->copies;
    for (size_t i = 0u; own && i < own->count; i++)
        if (own->copy[i] == space)
            return space;
    if (!own)
        return space;
    size_t i = own->count;
    own->of[i] = space;
    own->copy[i] = space_heap_clone_shallow(space);
    assert(own->copy[i]);
    own->catalog[i] = petta_program_transaction_catalog_new(views->program, space, own->copy[i], true);
    assert(own->catalog[i]);
    own->count++;
    return own->copy[i];
}

static void transaction_begin(Viewer *viewer) {
    Copies *copies = calloc(1u, sizeof(*copies));
    assert(copies);
    copies->around = viewer->copies;
    viewer->copies = copies;
    viewer->depth++;
}

static void transaction_end(Views *views, Viewer *viewer, bool commit) {
    Copies *copies = viewer->copies;
    assert(petta_program_transaction_reserve_publication(views->program, copies->count));
    for (size_t i = 0u; commit && i < copies->count; i++) {
        space_replace_contents(copies->of[i], copies->copy[i]);
        petta_program_transaction_catalog_publish(views->program, copies->of[i], copies->catalog[i]);
    }
    viewer->copies = copies->around;
    viewer->depth--;
    for (size_t i = 0u; i < copies->count; i++) {
        petta_program_transaction_catalog_free(copies->catalog[i]);
        petta_program_forget_space(views->program, copies->copy[i]);
        space_free(copies->copy[i]);
        free(copies->copy[i]);
    }
    free(copies);
}

static Views *views_open(void) {
    Views *views = calloc(1u, sizeof(*views));
    assert(views);
    arena_init(&views->arena);
    views->program = petta_program_new();
    assert(petta_program_enable_plan_revalidation(views->program));
    for (unsigned i = 0u; i < VIEWED; i++)
        space_init(&views->spaces[i]);
    return views;
}

static void views_close(Views *views) {
    for (unsigned who = 0u; who < VIEWERS; who++)
        while (views->viewers[who].copies) {
            view_begin(views, &views->viewers[who]);
            transaction_end(views, &views->viewers[who], false);
            view_end(&views->viewers[who]);
        }
    petta_program_free(views->program);
    /* The first may import the last. */
    for (unsigned i = 0u; i < VIEWED; i++)
        space_free(&views->spaces[i]);
    arena_free(&views->arena);
    free(views);
}

static void define(Views *views, Viewer *viewer, unsigned index, const char *source) {
    Space *space = written(views, viewer, index);
    CettaCount before = space_length64(space);
    space_add(space, parse(&views->arena, source));
    assert(petta_program_note_add(views->program, space, space_get_at64(space, before), NULL));
}

/* The plan of the one equation of NAME, for a viewer who asks now. */
static const PettaPlanNode *viewer_plan(Views *views, Viewer *viewer, unsigned index, const char *name) {
    view_begin(views, viewer);
    PettaCandidateSnapshotLease lease = take_lease(
        views->program, viewed(viewer, &views->spaces[index]), &views->arena, name);
    const PettaPlanNode *plan = lease.items[0].rhs_plan;
    petta_program_candidate_snapshot_lease_release(&lease);
    view_end(viewer);
    return plan;
}

static void check_own_definitions(void) {
    Views *views = views_open();
    Viewer *public = &views->viewers[0], *own = &views->viewers[1];
    define(views, public, 0u, "(= (wrap $x) (later $x))");
    define(views, public, 1u, "(= (other $x) $x)");
    /* The function's space is no part of the transaction, another one is:
     * inside first, outside at the same clock, and inside again. */
    transaction_begin(own);
    view_begin(views, own);
    define(views, own, 1u, "(= (later $x) $x)");
    view_end(own);
    uint64_t clock = space_global_program_epoch();
    const PettaPlanNode *inside = viewer_plan(views, own, 0u, "wrap");
    const PettaPlanNode *outside = viewer_plan(views, public, 0u, "wrap");
    assert(inside->relation_head_admitted && !outside->relation_head_admitted);
    /* Calls by turns make no further plans. */
    for (unsigned turn = 0u; turn < 4u; turn++) {
        assert(viewer_plan(views, own, 0u, "wrap") == inside);
        assert(viewer_plan(views, public, 0u, "wrap") == outside);
    }
    assert(space_global_program_epoch() == clock);
    /* A copy of the function's space, made with what was decided outside. */
    view_begin(views, own);
    (void)written(views, own, 0u);
    view_end(own);
    assert(viewer_plan(views, own, 0u, "wrap")->relation_head_admitted);
    view_begin(views, own);
    transaction_end(views, own, false);
    view_end(own);
    assert(!viewer_plan(views, public, 0u, "wrap")->relation_head_admitted);

    /* Both spaces are copied before either changes.  The function keeps its
     * plan while its own copy grows, and loses it when the other defines the
     * name. */
    transaction_begin(own);
    view_begin(views, own);
    (void)written(views, own, 0u);
    (void)written(views, own, 1u);
    view_end(own);
    static const char *const unrelated[] = {
        "(= (unrelated-a) 1)", "(= (unrelated-b) 1)", "(= (unrelated-c) 1)", "(= (unrelated-d) 1)"};
    for (unsigned i = 0u; i < 4u; i++) {
        assert(!viewer_plan(views, own, 0u, "wrap")->relation_head_admitted);
        view_begin(views, own);
        define(views, own, 0u, unrelated[i]);
        view_end(own);
    }
    assert(!viewer_plan(views, own, 0u, "wrap")->relation_head_admitted);
    view_begin(views, own);
    define(views, own, 1u, "(= (later $x) $x)");
    view_end(own);
    assert(viewer_plan(views, own, 0u, "wrap")->relation_head_admitted);
    /* One nested in it sees the same, and what it defines itself. */
    transaction_begin(own);
    assert(viewer_plan(views, own, 0u, "wrap")->relation_head_admitted);
    view_begin(views, own);
    transaction_end(views, own, true);
    transaction_end(views, own, true);
    view_end(own);
    assert(viewer_plan(views, public, 0u, "wrap")->relation_head_admitted);
    views_close(views);

    /* A space that the program has never read: its names are callable from
     * when the transaction reads it. */
    views = views_open();
    public = &views->viewers[0], own = &views->viewers[1];
    define(views, public, 0u, "(= (wrap $x) (later $x))");
    space_add(&views->spaces[1], parse(&views->arena, "(= (later $x) $x)"));
    transaction_begin(own);
    view_begin(views, own);
    Space *copy = written(views, own, 1u);
    view_end(own);
    assert(!viewer_plan(views, public, 0u, "wrap")->relation_head_admitted);
    view_begin(views, own);
    assert(petta_program_synchronize_space(views->program, copy));
    view_end(own);
    assert(viewer_plan(views, own, 0u, "wrap")->relation_head_admitted);
    assert(!viewer_plan(views, public, 0u, "wrap")->relation_head_admitted);
    views_close(views);

    /* Two transactions that have changed as much as each other, in copies
     * whose numbers have the same sums. */
    views = views_open();
    public = &views->viewers[0], own = &views->viewers[1];
    Viewer *other = &views->viewers[2];
    define(views, public, 0u, "(= (wrap $x) (later $x))");
    define(views, public, 1u, "(= (other $x) $x)");
    define(views, public, 2u, "(= (third $x) $x)");
    transaction_begin(own);
    transaction_begin(other);
    static const struct { unsigned who, space; const char *source; } edits[] = {
        {1u, 1u, "(= (later $x) $x)"}, {2u, 1u, "(= (elsewhere $x) $x)"},
        {2u, 2u, "(= (elsewhere $x) $x)"}, {1u, 2u, "(= (elsewhere $x) $x)"}};
    for (unsigned i = 0u; i < 4u; i++) {
        view_begin(views, &views->viewers[edits[i].who]);
        (void)written(views, &views->viewers[edits[i].who], edits[i].space);
        view_end(&views->viewers[edits[i].who]);
    }
    for (unsigned i = 0u; i < 4u; i++) {
        view_begin(views, &views->viewers[edits[i].who]);
        define(views, &views->viewers[edits[i].who], edits[i].space, edits[i].source);
        view_end(&views->viewers[edits[i].who]);
    }
    for (unsigned i = 0u; i < 4u; i++) {
        assert(viewer_plan(views, own, 0u, "wrap")->relation_head_admitted);
        define(views, public, 0u, unrelated[i]);
    }
    assert(viewer_plan(views, own, 0u, "wrap")->relation_head_admitted);
    assert(!viewer_plan(views, other, 0u, "wrap")->relation_head_admitted);
    views_close(views);
}

/* A large function that keeps changing is not prepared as a whole: each call
 * looks up its own equations, if no name in the patterns is a function. */
static void check_own_definitions_in_single_calls(bool pattern) {
    Views *views = views_open();
    Viewer *public = &views->viewers[0], *own = &views->viewers[1];
    char source[64];
    for (unsigned n = 0u; n <= LARGE; n++) {
        snprintf(source, sizeof(source), "(= (large %u (box $x)) (later $x))", n);
        define(views, public, 0u, source);
        (void)petta_program_function_changes(views->program, &views->spaces[0],
                                             symbol_intern_cstr(g_symbols, "large"));
    }
    define(views, public, 1u, "(= (other $x) $x)");
    transaction_begin(own);
    view_begin(views, own);
    define(views, own, 1u, pattern ? "(= (box $x) $x)" : "(= (later $x) $x)");
    view_end(own);
    Atom *call = parse(&views->arena, "(large 7 (box 1))");
    for (unsigned turn = 0u; turn < 4u; turn++) {
        const bool inside = turn % 2u;
        if (inside)
            view_begin(views, own);
        CettaRuleDescriptor rules[8];
        size_t count = 0u;
        bool found = petta_program_call_rules(views->program, &views->spaces[0], call, rules, 8u, &count);
        assert(found == !(pattern && inside));
        PettaCandidateSnapshotLease lease = {0};
        if (!pattern) {
            assert(count == 1u && petta_program_call_candidate_lease(
                views->program, &views->spaces[0], call, &lease));
            assert(lease.len == 1u && lease.items[0].rhs_plan->relation_head_admitted == inside);
            petta_program_candidate_snapshot_lease_release(&lease);
        }
        if (inside)
            view_end(own);
    }
    views_close(views);
}

static unsigned drawn(Views *views, unsigned below) {
    views->draws ^= views->draws << 13;
    views->draws ^= views->draws >> 7;
    views->draws ^= views->draws << 17;
    return (unsigned)((views->draws >> 11) % below);
}

static Atom *drawn_atom(Views *views, const char *format, unsigned a, unsigned b, unsigned c) {
    char source[96];
    snprintf(source, sizeof(source), format, a, b, c);
    return parse(&views->arena, source);
}

/* Read from the spaces alone. */
static bool viewer_defines(Views *views, Viewer *viewer, SymbolId head) {
    for (unsigned s = 0u; s < VIEWED; s++) {
        Space *space = viewed(viewer, &views->spaces[s]);
        for (CettaIndex i = 0u; i < space_length64(space); i++) {
            Atom *atom = space_get_at64(space, i);
            if (atom_head_symbol_id(atom) == g_builtin_syms.equals &&
                atom_head_symbol_id(atom->expr.elems[1]) == head)
                return true;
        }
    }
    return false;
}

/* PLAN calls each name of BODY that the viewer sees defined, and no other. */
static void check_viewer_plan(Views *views, Viewer *viewer, const Atom *body,
                              const PettaPlanNode *plan) {
    if (body->kind != ATOM_EXPR)
        return;
    assert(plan->child_count == body->expr.len);
    assert(plan->relation_head_admitted ==
           viewer_defines(views, viewer, atom_head_symbol_id(body)));
    for (CettaExprIndex i = 1u; i < body->expr.len; i++)
        check_viewer_plan(views, viewer, body->expr.elems[i], petta_plan_child(plan, i));
}

static void check_viewer_lease(Views *views, Viewer *viewer, Space *space,
                               const PettaCandidateSnapshotLease *lease, bool single) {
    for (size_t i = 0u; i < lease->len; i++) {
        const PettaEquationCandidate *item = &lease->items[i];
        /* An equation of a module that no catalog has is planned when it runs. */
        if (!item->rhs_plan)
            continue;
        check_viewer_plan(views, viewer, item->equation->expr.elems[2], item->rhs_plan);
        views->compared[single ? 2u : item->occurrence.read.space != space]++;
    }
}

static void viewer_calls(Views *views, Viewer *viewer) {
    Space *space = viewed(viewer, &views->spaces[drawn(views, VIEWED)]);
    char name[16];
    snprintf(name, sizeof(name), drawn(views, 4u) ? "wrap%u" : "large", drawn(views, NAMES));
    PettaCandidateSnapshotLease lease = {0};
    assert(petta_program_candidate_snapshot_lease_profiled(views->program, space,
        symbol_intern_cstr(g_symbols, name), &lease, NULL));
    check_viewer_lease(views, viewer, space, &lease, false);
    petta_program_candidate_snapshot_lease_release(&lease);

    /* A large function that keeps changing looks up the equations of a call,
     * if no name in its patterns is a function. */
    space = viewed(viewer, &views->spaces[0]);
    SymbolId large = symbol_intern_cstr(g_symbols, "large");
    for (unsigned n = 0u; n < 5u && petta_program_function_changes(views->program, space, large); n++) {
        Atom *call = drawn_atom(views, "(large %u (box%u 1))", drawn(views, LARGE), drawn(views, NAMES), 0u);
        CettaRuleDescriptor rules[8];
        size_t count = 0u;
        if (petta_program_call_rules(views->program, space, call, rules, 8u, &count)) {
            for (unsigned i = 0u; i < NAMES; i++) {
                snprintf(name, sizeof(name), "box%u", i);
                assert(!viewer_defines(views, viewer, symbol_intern_cstr(g_symbols, name)));
            }
            views->compared[3]++;
        }
        if (petta_program_call_candidate_lease(views->program, space, call, &lease)) {
            check_viewer_lease(views, viewer, space, &lease, true);
            petta_program_candidate_snapshot_lease_release(&lease);
        }
    }
}

static void viewer_defines_or_removes(Views *views, Viewer *viewer) {
    unsigned what = drawn(views, 8u);
    Space *space = written(views, viewer, what < 3u ? 0u : drawn(views, VIEWED));
    Atom *atom;
    if (what < 3u) {
        unsigned n = drawn(views, LARGE);
        atom = drawn_atom(views, "(= (large %u (box%u $x)) (later%u $x))", n, n % NAMES, drawn(views, NAMES));
    } else {
        atom = drawn_atom(views, what < 6u ? "(= (later%u $x) $x)" : "(= (box%u $x) $x)",
                          drawn(views, NAMES), 0u, 0u);
    }
    if (drawn(views, 5u) < 2u && space_remove(space, atom)) {
        petta_program_note_remove_one(views->program, space, atom);
        return;
    }
    CettaCount before = space_length64(space);
    space_add(space, atom);
    assert(petta_program_note_add(views->program, space, space_get_at64(space, before), NULL));
}

/* Any order of definitions, transactions, nested ones, and calls. */
static void check_viewers(void) {
    unsigned compared[4] = {0};
    for (unsigned seed = 1u; seed <= 60u; seed++) {
        Views *views = views_open();
        views->draws = seed * UINT64_C(0x9e3779b97f4a7c15);
        if (seed % 2u)
            assert(space_add_dependency(&views->spaces[0], &views->spaces[2]));
        Viewer *public = &views->viewers[0];
        for (unsigned s = 0u; s < VIEWED; s++)
            for (unsigned n = 0u; n < 2u * NAMES; n++) {
                Atom *atom = drawn_atom(views, n % 2u ? "(= (wrap%u $x) (later%u $x))"
                    : "(= (wrap%u $x) (pair (later%u $x) (later%u 1)))",
                    n / 2u, drawn(views, NAMES), drawn(views, NAMES));
                space_add(&views->spaces[s], atom);
            }
        for (unsigned n = 0u; n < LARGE; n++)
            space_add(&views->spaces[0], drawn_atom(views,
                "(= (large %u (box%u $x)) (later%u $x))", n, n % NAMES, drawn(views, NAMES)));
        for (unsigned s = 0u; s < VIEWED; s++)
            assert(petta_program_synchronize_space(views->program, &views->spaces[s]));
        for (unsigned step = 0u; step < 400u; step++) {
            Viewer *viewer = &views->viewers[drawn(views, VIEWERS)];
            view_begin(views, viewer);
            unsigned what = drawn(views, 20u);
            if (what < 13u) {
                viewer_calls(views, viewer);
            } else if (what < 17u) {
                viewer_defines_or_removes(views, viewer);
            } else if (what < 18u) {
                space_add(written(views, viewer, drawn(views, VIEWED)),
                          drawn_atom(views, "(fact %u)", step, 0u, 0u));
            } else if (what < 19u) {
                if (viewer != public && viewer->depth < NESTED) {
                    transaction_begin(viewer);
                    for (unsigned s = drawn(views, 2u) ? 0u : VIEWED; s < VIEWED; s++)
                        (void)written(views, viewer, s);
                }
            } else if (viewer->copies) {
                transaction_end(views, viewer, drawn(views, 2u));
            }
            view_end(viewer);
        }
        for (unsigned kind = 0u; kind < 4u; kind++)
            compared[kind] += views->compared[kind];
        views_close(views);
    }
    for (unsigned kind = 0u; kind < 4u; kind++)
        assert(compared[kind] > 100u);
}

int main(void) {
    SymbolTable symbols;
    VarInternTable variables;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&variables);
    g_symbols = &symbols;
    g_var_intern = &variables;
    eval_set_active_language_id(CETTA_LANGUAGE_PETTA);
    check(false, "(= (caller $x) (future $x))", false);
    check(true, "(= (caller $x) (future $x))", false);
    check(false, "(=w (caller $x) (future $x) 2)", true);
    check(true, "(=w (caller $x) (future $x) 2)", true);
    check(true, "(=w (caller $x) (future $x) 2 (admit allow))", true);
    check(true, "(= (caller $x) (future $x) (where 2 (admit allow)))", true);
    check_mutations();
    check_snapshot_observation();
    check_unregistered_heads(false);
    check_unregistered_heads(true);

    check_demand();
    check_own_definitions();
    check_own_definitions_in_single_calls(false);
    check_own_definitions_in_single_calls(true);
    check_viewers();
    bindings_thread_cache_free();
    var_intern_free(&variables);
    symbol_table_free(&symbols);
    puts("PASS: translation refresh preserves graded source identity, old leases and frame slots; snapshot reads preserve modes, latent names, opacity and refusal");

    puts("PASS: plan revalidation preserves old leases, unrelated plans, held data and frame slots");
    puts("PASS: a call takes the plan of the definitions its caller sees, in nested transactions, beside others and by turns");
    return 0;
}
