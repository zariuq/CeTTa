#include "exec_saturation.h"

#include "equation_presentation.h"
#include "eval.h"
#include "shared_transition.h"
#include "space_match_scan.h"
#include "match.h"
#include "stats.h"
#include "symbol.h"
#include "transform_core.h"
#include "u64_index.h"
#include "var_index.h"

#include <stdlib.h>
#include <string.h>

/* The library presentation this realization replaces (lib/lib_exec.metta). */
static const char *const EXEC_SATURATE_EQUATIONS[] = {
    "(= (exec:saturate $facts $directives)"
    "   (let* (($before (exec:size $facts))"
    "          ($_round (exec:round $facts $directives)))"
    "      (if (== $before (exec:size $facts))"
    "          ()"
    "          (exec:saturate $facts $directives))))",
};
static const char *const EXEC_ROUND_EQUATIONS[] = {
    "(= (exec:round $facts $directives)"
    "   (let $pending (new-space)"
    "      (let $_planned"
    "            (collapse"
    "               (let (exec $key $query $templates) (superpose $directives)"
    "                  (let (, $outputs) (decons-atom $templates)"
    "                     (match $facts $query (exec:emit $pending $outputs)))))"
    "         (exec:publish $facts $pending))))",
};
static const char *const EXEC_SIZE_EQUATIONS[] = {
    "(= (exec:size $facts)"
    "   (let $atoms (collapse (get-atoms $facts)) (size-atom $atoms)))",
};
static const char *const EXEC_EMIT_EQUATIONS[] = {
    "(= (exec:emit $pending $items)"
    "   (if-equal $items () ()"
    "      (let ($head $tail) (decons-atom $items)"
    "         (let $_ (add-atom-nodup $pending $head)"
    "            (exec:emit $pending $tail)))))",
};
static const char *const EXEC_PUBLISH_EQUATIONS[] = {
    "(= (exec:publish $facts $pending)"
    "   (collapse (match $pending $atom (add-atom-nodup $facts $atom))))",
};

typedef struct {
    const char *head;
    const char *const *sources;
    size_t count;
    const char *type;
} ExecSaturationPresentation;

static const ExecSaturationPresentation EXEC_SATURATION_PRESENTATION[] = {
    {"exec:saturate", EXEC_SATURATE_EQUATIONS, 1u, "(-> Atom Atom %Undefined%)"},
    {"exec:round", EXEC_ROUND_EQUATIONS, 1u, "(-> Atom Atom %Undefined%)"},
    {"exec:size", EXEC_SIZE_EQUATIONS, 1u, "(-> Atom %Undefined%)"},
    {"exec:emit", EXEC_EMIT_EQUATIONS, 1u, "(-> Atom Atom %Undefined%)"},
    {"exec:publish", EXEC_PUBLISH_EQUATIONS, 1u, "(-> Atom Atom %Undefined%)"},
    {"exec", NULL, 0u, "(-> Atom Atom Atom Atom)"},
};

/* Equations, declarations and imported boundaries of the presentation. */
static _Thread_local struct {
    SpaceTheoryReads reads;
    SpaceTypeReading type_reading;
    bool admitted;
} g_exec_saturation_presentation;

/* CETTA_EXEC_SATURATION_REFERENCE=1 runs the authored rounds, so the two can
 * be compared. */
static bool exec_saturation_reference(void) {
    static _Thread_local int reference = -1;
    if (reference < 0) {
        const char *setting = getenv("CETTA_EXEC_SATURATION_REFERENCE");
        reference = setting && strcmp(setting, "1") == 0;
    }
    return reference != 0;
}

bool cetta_exec_saturation_presentation_admitted(Space *program) {
    if (!program || exec_saturation_reference())
        return false;
    CETTA_SCOPED_SPACE_DEFINITIONS(observation, program);
    SpaceTypeReading type_reading = cetta_type_reading(eval_current_language_id
        ? eval_current_language_id() : CETTA_LANGUAGE_HE);
    if (g_exec_saturation_presentation.type_reading == type_reading &&
        space_theory_reads_current(&g_exec_saturation_presentation.reads, program))
        return g_exec_saturation_presentation.admitted;
    SpaceTheoryReads reads = {0};
    Arena scratch;
    arena_init(&scratch);
    bool admitted = true;
    size_t count = sizeof(EXEC_SATURATION_PRESENTATION) /
                   sizeof(EXEC_SATURATION_PRESENTATION[0]);
    for (size_t i = 0u; admitted && i < count; i++) {
        const ExecSaturationPresentation *part =
            &EXEC_SATURATION_PRESENTATION[i];
        space_theory_reads_note(&reads, symbol_intern_cstr(g_symbols, part->head));
        admitted = part->count == 0u || cetta_equation_presentation_exact(
            &scratch, program, part->head, part->sources, part->count);
        Atom **types = NULL;
        uint32_t ntypes = space_declared_types(
            program, type_reading, &scratch,
            atom_symbol(&scratch, part->head), &types);
        Atom *expected = cetta_presentation_parse_one(&scratch, part->type);
        admitted = admitted && expected && ntypes == 1u &&
            atom_alpha_eq(types[0], expected);
        free(types);
    }
    /* Directives are data: no equation may rewrite one. */
    SpaceEquationCursor cursor;
    SymbolId exec = symbol_intern_cstr(g_symbols, "exec");
    Atom *directive = cetta_presentation_parse_one(
        &scratch, "(exec $key $query $templates)");
    if (admitted && (!directive || exec == SYMBOL_ID_NONE ||
                     !cetta_presentation_open_cursor(program, exec, &cursor)))
        admitted = false;
    while (admitted) {
        SpaceEquationOccurrenceId occurrence_id;
        SpaceEquationCursorStep step =
            space_equation_cursor_next(&cursor, &occurrence_id);
        if (step == SPACE_EQUATION_CURSOR_END)
            break;
        SpaceEquationOccurrence occurrence;
        if (step != SPACE_EQUATION_CURSOR_ITEM ||
            !space_rule_occurrence_resolve(occurrence_id, CETTA_RULE_SYNTAX_FORMS, &occurrence) ||
            cetta_patterns_overlap(occurrence.lhs, directive))
            admitted = false;
    }
    arena_free(&scratch);
    if (!admitted) reads.broad = true;
    space_theory_reads_capture(&reads, space_view(program));
    if (getenv("CETTA_TRANSFORM_TRACE"))
        fprintf(stderr, "[transform] checked saturation presentation: %s\n", admitted ? "admitted" : "refused");
    g_exec_saturation_presentation.reads = reads;
    g_exec_saturation_presentation.type_reading = type_reading;
    g_exec_saturation_presentation.admitted = admitted;
    return admitted;
}

static bool exec_saturation_is_connective(Atom *atom) {
    return atom && atom->kind == ATOM_EXPR && atom->expr.len >= 1u &&
           (atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.comma) ||
            atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.pipe));
}

/* `(, x1 ... xn)`: its elements, or false. */
static bool exec_saturation_tuple(Atom *tuple, Atom ***items_out,
                                  CettaExprLen *len_out) {
    if (!tuple || tuple->kind != ATOM_EXPR || tuple->expr.len < 1u ||
        !atom_is_symbol_id(tuple->expr.elems[0], g_builtin_syms.comma))
        return false;
    *items_out = tuple->expr.elems + 1u;
    *len_out = tuple->expr.len - 1u;
    return true;
}

bool cetta_exec_directive_read(Atom *directive, CettaExecDirective *rule) {
    if (!directive || directive->kind != ATOM_EXPR ||
        directive->expr.len != 4u ||
        !atom_is_symbol(directive->expr.elems[0], "exec") ||
        !exec_saturation_tuple(directive->expr.elems[2], &rule->patterns,
                               &rule->npatterns) ||
        !exec_saturation_tuple(directive->expr.elems[3], &rule->templates,
                               &rule->ntemplates))
        return false;
    rule->key = directive->expr.elems[1];
    for (CettaExprLen i = 0u; i < rule->npatterns; i++) {
        Atom *pattern = rule->patterns[i];
        if (!pattern || pattern->kind == ATOM_VAR ||
            exec_saturation_is_connective(pattern))
            return false;
    }
    for (CettaExprLen i = 0u; i < rule->ntemplates; i++) {
        Atom *head = rule->templates[i] &&
                rule->templates[i]->kind == ATOM_EXPR &&
                rule->templates[i]->expr.len > 0u
            ? rule->templates[i]->expr.elems[0] : rule->templates[i];
        if (!head || atom_has_vars(head) ||
            atom_is_symbol(head, "=") || atom_is_symbol(head, ":"))
            return false;
    }
    return true;
}

typedef struct {
    Atom **variables;
    uint32_t length;
    size_t capacity;
    CettaVarIndex index;
    bool reading;
    bool failed;
} ExecSaturationLicense;

/* A deliberately recognizable first-order data signature. Private views,
 * executable constructors and mutable/opaque leaves retain their existing
 * realization. Every produced variable must occur in a read. */
static bool exec_saturation_refuses_node(const Atom *atom, void *context) {
    ExecSaturationLicense *license = context;
    if (atom->kind == ATOM_EXPR) {
        if (atom_is_carrier(atom) || atom_petta_value_representation(atom) != PETTA_VALUE_ORDINARY)
            return true;
        return atom->expr.len &&
            (atom->expr.elems[0]->kind != ATOM_SYMBOL ||
             symbol_id_is_builtin_for(atom_symbol_current_id(atom->expr.elems[0]),
                                      eval_current_language_id()));
    }
    if (atom->kind == ATOM_GROUNDED)
        return atom->ground.gkind != GV_INT && atom->ground.gkind != GV_BOOL &&
            atom->ground.gkind != GV_STRING;
    if (atom->kind != ATOM_VAR)
        return false;
    if (cetta_var_index_find_atom(&license->index, license->variables,
                                  license->length, atom->var_id) != UINT32_MAX)
        return false;
    if (!license->reading)
        return true;
    if (license->length == UINT32_MAX) {
        license->failed = true;
        return true;
    }
    if (license->length == license->capacity) {
        size_t capacity = license->capacity ? license->capacity * 2u : 16u;
        if (capacity < license->capacity || capacity > SIZE_MAX / sizeof(Atom *)) {
            license->failed = true;
            return true;
        }
        Atom **variables = realloc(license->variables, capacity * sizeof(*variables));
        if (!variables) { license->failed = true; return true; }
        license->variables = variables;
        license->capacity = capacity;
    }
    license->variables[license->length++] = (Atom *)atom;
    if (!cetta_var_index_note_atom(&license->index, license->variables, license->length)) {
        license->failed = true;
        return true;
    }
    return false;
}

static bool exec_saturation_licensed_term(ExecSaturationLicense *license, Atom *term) {
    bool complete = false;
    bool refused = atom_graph_any_checked(term, exec_saturation_refuses_node,
                                           NULL, license, SIZE_MAX, &complete);
    return complete && !refused && !license->failed;
}

/* SetStoreSyntax.Propagates and a ground seed, on a fixed native set world.
 * The existing no-take/no-tell exec grammar supplies positive reads only.
 * This is an admission recognizer, not a proof of the C implementation. */
static bool exec_saturation_set_license(Space *facts,
                                        const CettaExecDirective *rules, CettaExprLen nrules) {
    if (!space_is_set(facts) || facts->module_own_view || facts->overlay_base || facts->imported_len || facts->dep_count ||
        facts->match_backend.kind != SPACE_ENGINE_NATIVE || !space_contains_only_exact_atoms(facts))
        return false;
    ExecSaturationLicense license = {0};
    bool accepted = true;
    CettaCount length = space_length64(facts);
    for (CettaIndex i = 0u; accepted && i < length; i++) {
        Atom *atom = space_get_at64(facts, i);
        accepted = atom && !atom_has_vars(atom) && exec_saturation_licensed_term(&license, atom);
    }
    for (CettaExprLen i = 0u; accepted && i < nrules; i++) {
        license.length = 0u;
        license.reading = true;
        for (CettaExprLen j = 0u; accepted && j < rules[i].npatterns; j++)
            accepted = exec_saturation_licensed_term(&license, rules[i].patterns[j]);
        license.reading = false;
        for (CettaExprLen j = 0u; accepted && j < rules[i].ntemplates; j++)
            accepted = exec_saturation_licensed_term(&license, rules[i].templates[j]);
    }
    cetta_var_index_free(&license.index);
    free(license.variables);
    return accepted;
}

static SymbolId exec_saturation_head(Atom *term) {
    if (term->kind == ATOM_SYMBOL) return atom_symbol_current_id(term);
    if (term->kind == ATOM_EXPR && term->expr.len && term->expr.elems[0]->kind == ATOM_SYMBOL)
        return atom_symbol_current_id(term->expr.elems[0]);
    return SYMBOL_ID_NONE;
}

/* A disjoint constructor head cannot be a new premise. Unknown heads and
 * empty-premise rules are always retained; the actual delta queries still
 * enumerate every hot instance, including its duplicate derivations. */
static bool exec_saturation_hot_rule(const CettaExecDirective *rule,
                                     const CettaU64Index *heads) {
    if (!rule->npatterns) return true;
    for (CettaExprLen j = 0u; j < rule->npatterns; j++) {
        SymbolId head = exec_saturation_head(rule->patterns[j]);
        uint32_t ignored;
        if (head == SYMBOL_ID_NONE || cetta_u64_index_find(heads, head, &ignored))
            return true;
    }
    return false;
}

bool cetta_exec_saturation_admitted(Space *program, Atom *call, Space *facts) {
    if (!program || !facts || facts == program || !call ||
        call->kind != ATOM_EXPR || call->expr.len != 3u ||
        !atom_is_symbol_id(call->expr.elems[0], g_builtin_syms.exec_saturate) ||
        !call->expr.elems[2] || call->expr.elems[2]->kind != ATOM_EXPR ||
        !cetta_exec_saturation_presentation_admitted(program))
        return false;
    Atom *directives = call->expr.elems[2];
    for (CettaExprLen i = 0u; i < directives->expr.len; i++) {
        CettaExecDirective rule;
        if (!cetta_exec_directive_read(directives->expr.elems[i], &rule))
            return false;
    }
    return true;
}

typedef struct {
    Atom **items;
    size_t len, cap;
} ExecSaturationAtoms;

static bool exec_saturation_push(ExecSaturationAtoms *list, Atom *atom) {
    if (list->len == list->cap) {
        size_t cap = list->cap ? list->cap * 2u : 64u;
        Atom **items = realloc(list->items, cap * sizeof(*items));
        if (!items)
            return false;
        list->items = items;
        list->cap = cap;
    }
    list->items[list->len++] = atom;
    return true;
}

bool cetta_exec_directive_solutions(Space *facts, Space *delta, Arena *a,
                               const CettaExecDirective *rule,
                               CettaExecSolutionVisit visit, void *context) {
    if (rule->npatterns == 0u) {
        Bindings unit;
        bindings_init(&unit);
        bool completed = visit(context, rule, &unit);
        bindings_free(&unit);
        return completed;
    }
    if (!delta) {
        BindingSet solutions;
        binding_set_init(&solutions);
        space_query_conjunction(facts, a, rule->patterns, rule->npatterns,
                                NULL, &solutions);
        bool ok = true;
        for (CettaCount r = 0u; ok && r < solutions.len; r++)
            ok = visit(context, rule, &solutions.items[r]);
        binding_set_free(&solutions);
        return ok;
    }
    Atom **rest = rule->npatterns > 1u
        ? arena_alloc(a, sizeof(*rest) * (size_t)(rule->npatterns - 1u))
        : NULL;
    if (rule->npatterns > 1u && !rest)
        return false;
    bool ok = true;
    for (CettaExprLen i = 0u; ok && i < rule->npatterns; i++) {
        BindingSet seeds;
        binding_set_init(&seeds);
        space_query_conjunction(delta, a, &rule->patterns[i], 1u, NULL,
                                &seeds);
        CettaExprLen k = 0u;
        for (CettaExprLen j = 0u; j < rule->npatterns; j++)
            if (j != i)
                rest[k++] = rule->patterns[j];
        for (CettaCount s = 0u; ok && s < seeds.len; s++) {
            if (k == 0u) {
                ok = visit(context, rule, &seeds.items[s]);
                continue;
            }
            BindingSet solutions;
            binding_set_init(&solutions);
            space_query_conjunction(facts, a, rest, k, &seeds.items[s],
                                    &solutions);
            for (CettaCount r = 0u; ok && r < solutions.len; r++)
                ok = visit(context, rule, &solutions.items[r]);
            binding_set_free(&solutions);
        }
        binding_set_free(&seeds);
    }
    return ok;
}

typedef struct {
    Arena *arena;
    ExecSaturationAtoms *proposals;
} ExecSaturationProposer;

/* Every template instance under one atom of a directive's query. */
static bool exec_saturation_propose(void *context,
                                    const CettaExecDirective *rule,
                                    Bindings *solution) {
    ExecSaturationProposer *proposer = context;
    for (CettaExprLen i = 0u; i < rule->ntemplates; i++) {
        Atom *instance = bindings_apply(solution, proposer->arena,
                                        rule->templates[i]);
        if (!instance || !exec_saturation_push(proposer->proposals, instance))
            return false;
    }
    return true;
}

/* A positive closure observes only new ground conclusions. The snapshot
 * cursor can therefore own each new witness at its last new premise
 * (Specialization.DeltaProjection), even when several premises changed.
 * The ordered exec visitor retains its own multiplicity contract. */
typedef struct {
    VarId *columns;
    size_t width;
} ClosureProjection;

static ClosureProjection closure_projection(Arena *owner,
                                              const CettaExecDirective *rule) {
    size_t width = 0u;
    if (rule->npatterns < 2u)
        return (ClosureProjection){0};
    for (CettaExprIndex i = 0u; i < rule->ntemplates; ++i) {
        Atom *t = rule->templates[i];
        if (t->kind != ATOM_EXPR || !t->expr.len) return (ClosureProjection){0};
        for (CettaExprIndex j = 1u; j < t->expr.len; ++j) {
            Atom *field = t->expr.elems[j];
            if (field->kind == ATOM_VAR) ++width;
            else if (atom_has_vars(field)) return (ClosureProjection){0};
        }
    }
    if (!width || width > SIZE_MAX / sizeof(VarId)) return (ClosureProjection){0};
    VarId *columns = arena_alloc(owner, width * sizeof(*columns));
    if (!columns) return (ClosureProjection){0};
    size_t at = 0u;
    for (CettaExprIndex i = 0u; i < rule->ntemplates; ++i) {
        Atom *t = rule->templates[i];
        for (CettaExprIndex j = 1u; j < t->expr.len; ++j) {
            Atom *field = t->expr.elems[j];
            if (field->kind == ATOM_VAR) columns[at++] = field->var_id;
        }
    }
    return (ClosureProjection){columns, width};
}

typedef struct {
    const CettaExecDirective *rule;
    ExecSaturationProposer *out;
} ProjectedConclusion;

static bool closure_emit(Atom *const *values, size_t count, void *ctx) {
    ProjectedConclusion *emit = ctx;
    size_t at = 0u;
    for (CettaExprIndex i = 0u; i < emit->rule->ntemplates; ++i) {
        Atom *t = emit->rule->templates[i];
        Atom *instance = atom_expr_builder_begin(emit->out->arena, t->expr.len);
        if (!instance) return false;
        for (CettaExprIndex j = 0u; j < t->expr.len; ++j) {
            Atom *field = t->expr.elems[j];
            if (field->kind == ATOM_VAR) {
                if (at == count) return false;
                field = values[at++];
            }
            instance->expr.elems[j] = field;
        }
        Atom *answer = atom_expr_builder_finish(emit->out->arena, instance);
        if (!answer || !exec_saturation_push(emit->out->proposals, answer)) return false;
    }
    return at == count;
}

static bool closure_project(const SpaceHeadSnapshot *snapshot,
        const SpaceMatchProjectionPrefix *before, const ClosureProjection *plan,
        const CettaExecDirective *rule, ExecSaturationProposer *out) {
    if (!snapshot || !plan->width) return false;
    for (CettaExprIndex i = 0; i < rule->npatterns; ++i)
        if (space_dense_may_meet(snapshot->cursor.space, rule->patterns[i]))
            return false;
    SpaceMatchProjectionCursor *cursor = before
        ? space_match_projection_open_delta(snapshot, *before, rule->patterns,
              rule->npatterns, plan->columns, plan->width)
        : space_match_projection_open(snapshot, rule->patterns, rule->npatterns,
              plan->columns, plan->width);
    if (!cursor) return false;
    size_t mark = out->proposals->len;
    ProjectedConclusion emit = {rule, out};
    SpaceMatchProjectionStatus status = space_match_projection_advance(
        cursor, UINT64_MAX, closure_emit, &emit, NULL);
    space_match_projection_free(cursor);
    if (status == SPACE_MATCH_PROJECTION_DONE) return true;
    /* All rows are provisional until completion. */
    out->proposals->len = mark;
    return false;
}

/* Both the MM2 adapter and positive Transform closure evaluate exactly this
 * round. What differs is their publication contract, not their join engine. */
static bool positive_round(Space *facts, Space *delta, Arena *a,
        const CettaExecDirective *rules, CettaExprLen count,
        const CettaU64Index *delta_heads, ExecSaturationAtoms *proposals, uint64_t *cold,
        const ClosureProjection *plans, const SpaceHeadSnapshot *snapshot,
        const SpaceMatchProjectionPrefix *before) {
    ExecSaturationProposer proposer = {a, proposals};
    for (CettaExprIndex i = 0; i < count; ++i) {
        if (delta_heads && !exec_saturation_hot_rule(&rules[i], delta_heads)) {
            ++*cold; continue;
        }
        if (snapshot && closure_project(snapshot, before, &plans[i], &rules[i], &proposer))
            continue;
        if (!cetta_exec_directive_solutions(facts, delta, a, &rules[i],
                                       exec_saturation_propose, &proposer)) return false;
    }
    return true;
}

/* A named transform (NAME CLAUSE ...) has any number of clauses. It is data
 * here, so nothing says transform: that is the operation. Collect the
 * premises and conclusions separately: even a make written first reads the
 * bindings of the entire premise. Borrow a single group's elements directly. */
static bool positive_transform(Arena *owner, Atom *source, CettaExecDirective *rule) {
    if (!source || source->kind != ATOM_EXPR || source->expr.len < 1) return false;
    CettaExprLen lengths[2] = {0};
    Atom **items[2] = {NULL, NULL};
    bool join[2] = {false, false};
    for (CettaExprIndex i = 1; i < source->expr.len; ++i) {
        Atom *group = source->expr.elems[i];
        if (!group || group->kind != ATOM_EXPR || !group->expr.len) return false;
        unsigned phase = !atom_is_symbol(group->expr.elems[0], "read");
        if (phase && !atom_is_symbol(group->expr.elems[0], "make")) return false;
        CettaExprLen n = group->expr.len - 1u;
        if (!n) continue;
        if (n > UINT64_MAX - lengths[phase]) return false;
        join[phase] |= lengths[phase] != 0;
        lengths[phase] += n;
        items[phase] = group->expr.elems + 1;
    }
    ExecSaturationLicense vars = {.reading = true};
    bool ok = true;
    for (unsigned phase = 0; ok && phase < 2; ++phase) {
        if (join[phase]) {
            if (!cetta_expr_len_mul_fits_size(lengths[phase], sizeof(Atom *)) ||
                !(items[phase] = arena_alloc(owner, lengths[phase] * sizeof(Atom *)))) {
                ok = false; break;
            }
            size_t pos = 0;
            for (CettaExprIndex j = 1; j < source->expr.len; ++j) {
                Atom *group = source->expr.elems[j];
                if (!atom_is_symbol(group->expr.elems[0], phase ? "make" : "read")) continue;
                size_t n = group->expr.len - 1u;
                memcpy(items[phase] + pos, group->expr.elems + 1, n * sizeof(Atom *));
                pos += n;
            }
        }
        vars.reading = phase == 0;
        for (CettaExprIndex i = 0; ok && i < lengths[phase]; ++i) {
            Atom *atom = items[phase][i];
            SymbolId head = exec_saturation_head(atom);
            ok = head != SYMBOL_ID_NONE && !space_theory_is_theory_head(head) &&
                exec_saturation_licensed_term(&vars, atom);
        }
    }
    cetta_var_index_free(&vars.index);
    free(vars.variables);
    if (ok) *rule = (CettaExecDirective){source->expr.elems[0], items[0], lengths[0],
                                        items[1], lengths[1]};
    return ok;
}

static bool closure_seed_admitted(Space *facts, CettaExecDirective *rules,
                                  CettaExprLen count) {
    for (CettaIndex i = 0; i < space_length64(facts); ++i) {
        Atom *atom = space_get_at64(facts, i);
        if (!atom) return false;
        SymbolId head = exec_saturation_head(atom);
        if (head == SYMBOL_ID_NONE && atom_has_vars(atom)) return false;
        for (CettaExprIndex r = 0; r < count; ++r)
            for (CettaExprIndex j = 0; j < rules[r].npatterns; ++j)
                if (head == exec_saturation_head(rules[r].patterns[j])) {
                    ExecSaturationLicense data = {0};
                    if (!exec_saturation_licensed_term(&data, atom)) return false;
                    goto next;
                }
next:   ;
    }
    return true;
}

/* An unbounded maintained view needs a finite active domain: a variable
 * may be copied into an argument. Constructed outputs containing variables
 * are also finite when no premise reads their predicate.
 * The private directive notation is shared with the authored view runner. */
Atom *cetta_transform_view_rules(Arena *a, Space *facts, Atom *call, Atom *sources) {
    if (!facts || !sources || sources->kind != ATOM_EXPR)
        return atom_error(a, call, atom_symbol(a, "InvalidViewArguments"));
    CETTA_SCOPED_SPACE_OBSERVE(observe, facts);
    CettaExprLen n = sources->expr.len;
    CettaExecDirective *rules = arena_alloc(a, (n ? n : 1u) * sizeof(*rules));
    Atom *list = atom_expr_builder_begin(a, n);
    if (!list || !rules) return atom_error(a, call, atom_symbol(a, "ViewResourceLimit"));
    for (CettaExprIndex i = 0; i < n; ++i) {
        Atom *src = sources->expr.elems[i];
        if (!positive_transform(a, src, &rules[i]) || atom_has_vars(rules[i].key))
            return atom_error(a, src, atom_symbol(a, "NotPositiveTransform"));
    }
    for (CettaExprIndex i = 0; i < n; ++i) {
        Atom *src = sources->expr.elems[i];
        for (CettaExprIndex j = 0; j < rules[i].ntemplates; ++j) {
            Atom *t = rules[i].templates[j];
            if (t->kind != ATOM_EXPR) continue;
            for (CettaExprIndex k = 1; k < t->expr.len; ++k)
                if (t->expr.elems[k]->kind == ATOM_EXPR && atom_has_vars(t->expr.elems[k]))
                    for (CettaExprIndex r = 0; r < n; ++r)
                        for (CettaExprIndex h = 0; h < rules[r].npatterns; ++h)
                            if (exec_saturation_head(t) == exec_saturation_head(rules[r].patterns[h]))
                                return atom_error(a, src, atom_symbol(a, "ViewRequiresFiniteDomain"));
        }
        Atom *pieces[4] = {atom_symbol(a, "exec"), rules[i].key};
        for (unsigned j = 2; j < 4; ++j) {
            CettaExprLen len = j == 2 ? rules[i].npatterns : rules[i].ntemplates;
            Atom **items = j == 2 ? rules[i].patterns : rules[i].templates;
            if (len == UINT64_MAX) return atom_error(a, call, atom_symbol(a, "ViewResourceLimit"));
            Atom *tuple = atom_expr_builder_begin(a, len + 1u);
            if (!tuple) return atom_error(a, call, atom_symbol(a, "ViewResourceLimit"));
            tuple->expr.elems[0] = atom_symbol_id(a, g_builtin_syms.comma);
            for (CettaExprIndex k = 0; k < len; ++k)
                tuple->expr.elems[k + 1u] = items[k];
            pieces[j] = atom_expr_builder_finish(a, tuple);
        }
        list->expr.elems[i] = atom_expr(a, pieces, 4);
    }
    if (!closure_seed_admitted(facts, rules, n))
        return atom_error(a, call, atom_symbol(a, "NotPositiveFactSpace"));
    return atom_expr2(a, atom_symbol(a, "view:transforms"), atom_expr_builder_finish(a, list));
}

Atom *cetta_transform_saturate(Arena *answers, Space *facts, Atom *call,
        Atom *sources, uint64_t fuel, CettaClosureWriteCheck check) {
    if (!facts || !sources || sources->kind != ATOM_EXPR || !check)
        return atom_error(answers, call, atom_symbol(answers, "InvalidSaturationArguments"));
    CettaExprLen n = sources->expr.len;
    CettaExecDirective *rules = arena_alloc(answers, (n ? n : 1u) * sizeof(*rules));
    if (!rules) return atom_error(answers, call, atom_symbol(answers, "SaturationResourceLimit"));
    for (CettaExprIndex i = 0; i < n; ++i)
        if (!positive_transform(answers, sources->expr.elems[i], &rules[i]))
            return atom_error(answers, sources->expr.elems[i], atom_symbol(answers, "NotPositiveTransform"));
    if (!fuel) return atom_symbol(answers, "fuel-exhausted");
    ClosureProjection *plans = NULL, *projections = NULL;
    SpaceMatchProjectionPrefix before = {0};
    SpaceReadToken version = {0};
    Space delta;
    bool has_delta = false, planned = false;
    Atom *answer = NULL;
    for (uint64_t round = 0; round < fuel && !answer; ++round) {
        CETTA_SCOPED_SPACE_WRITE(publication, facts);
        /* A round reads what the last one added.  The first, and one that
         * finds the space written by another thread since, reads all of it:
         * the rules are positive, so what was concluded stands. */
        if (!round || !space_read_token_matches_live_space(version, facts)) {
            if (has_delta) { space_free(&delta); has_delta = false; }
            version = space_read_token(facts);
            if (!space_publish_fresh_data(facts, NULL, 0) || !closure_seed_admitted(facts, rules, n)) {
                answer = atom_error(answers, call, atom_symbol(answers, "NotPositiveFactSpace")); break;
            }
            plans = NULL;
            if (!exec_saturation_reference() && n && space_is_set(facts) &&
                space_plan_plain_bag(facts) && space_match_scan_reads_as_engine(facts) &&
                !space_has_marks(facts) && !space_reads_type_evidence(facts) &&
                cetta_expr_len_mul_fits_size(n, sizeof(*plans))) {
                if (!planned) {
                    planned = true;
                    projections = arena_alloc(answers, n * sizeof(*projections));
                    bool any = false;
                    for (CettaExprIndex i = 0; projections && i < n; ++i) {
                        projections[i] = closure_projection(answers, &rules[i]);
                        any |= projections[i].width != 0u;
                    }
                    if (!any) projections = NULL;
                }
                plans = projections;
            }
        }
        Arena a; arena_init(&a);
        ExecSaturationAtoms proposals = {0};
        SpaceHeadSnapshot snapshot;
        SpaceMatchProjectionPrefix current;
        bool pinned = plans && space_head_snapshot_init(facts, &snapshot);
        bool project = pinned && space_match_projection_prefix(&snapshot, &current);
        bool ok = positive_round(facts, has_delta ? &delta : NULL, &a,
                                 rules, n, NULL, &proposals, NULL, plans,
                                 project ? &snapshot : NULL, has_delta ? &before : NULL);
        if (pinned) space_head_snapshot_release(&snapshot);
        if (project) before = current;
        else plans = NULL;
        AtomId *ids = proposals.len ? calloc(proposals.len, sizeof(*ids)) : NULL;
        size_t fresh = 0;
        CettaU64Index seen = {0};
        ok = ok && (!proposals.len || ids);
        term_universe_collection_inhibit_enter(facts->native.universe);
        for (size_t i = 0; ok && i < proposals.len; ++i) {
            Atom *p = proposals.items[i];
            if (space_contains_for_add_nodup(facts, p)) {
                space_note_wanted(facts, CETTA_ATOM_ID_NONE, p);
                continue;
            }
            AtomId id = term_universe_store_atom_id(facts->native.universe, NULL, p);
            if (id == CETTA_ATOM_ID_NONE) { ok = false; break; }
            CettaGsltU32IndexInsertResultV1 inserted = cetta_u64_index_insert(&seen, id, 0u);
            if (inserted == CETTA_GSLT_U32_INDEX_DUPLICATE_V1) continue;
            if (inserted != CETTA_GSLT_U32_INDEX_INSERTED_V1) { ok = false; break; }
            answer = check(answers, facts, call, p);
            if (answer) { ok = false; break; }
            ids[fresh++] = id;
        }
        if (has_delta) { space_free(&delta); has_delta = false; }
        if (ok && fresh && round+1u < fuel && !exec_saturation_reference()) {
            space_init_inner(&delta, facts->native.universe);
            has_delta = true;
            ok = space_add_atom_ids_batch(&delta, ids, fresh);
        }
        if (ok && !space_read_token_matches_live_space(version, facts)) {
            ok = false;
            answer = atom_error(answers, call, atom_symbol(answers, "StaleSpace"));
        }
        if (ok && fresh) ok = space_publish_fresh_data(facts, ids, fresh);
        term_universe_collection_inhibit_leave(facts->native.universe);
        version = space_read_token(facts);
        if (!ok && !answer) answer = atom_error(answers, call, atom_symbol(answers, "SaturationPublicationFailed"));
        if (ok && !fresh) answer = atom_symbol(answers, "complete");
        cetta_u64_index_free(&seen); free(ids); free(proposals.items); arena_free(&a);
    }
    if (has_delta) space_free(&delta);
    return answer ? answer : atom_symbol(answers, "fuel-exhausted");
}

/* The facts of one round beside other threads: ADDED becomes what FACTS
 * gained since READ_AT, whoever wrote it, and READ_AT this moment.  False
 * when that is not known: the round then reads all of FACTS.  The caller
 * holds FACTS for writing until the round has read. */
static bool exec_saturation_gained(Space *facts, Arena *a, SpaceEntry *read_at,
                                   ExecSaturationAtoms *added) {
    added->len = 0u;
    SpaceChanges changes = {0};
    bool known = read_at->space &&
        space_entry_changes(read_at, facts->dep_count, &changes);
    space_entry_close(read_at);
    if (!space_entry_open(facts, read_at))
        *read_at = (SpaceEntry){0};
    for (size_t i = 0u; known && i < changes.gained_len; i++) {
        Atom *atom = term_universe_copy_atom(facts->native.universe, a,
                                             changes.gained[i].id);
        known = atom && exec_saturation_push(added, atom);
    }
    space_changes_free(&changes);
    return known;
}

CettaExecSaturationOutcome cetta_exec_saturate(
    Space *program, Arena *a, Atom *call, Space *facts,
    const CettaExecSaturationHost *host, Atom **answer_out) {
    Atom *space_ref = call && call->kind == ATOM_EXPR &&
            call->expr.len == 3u ? call->expr.elems[1] : NULL;
    Atom *directives = space_ref ? call->expr.elems[2] : NULL;
    if (!a || !host || !host->add_nodup || !answer_out ||
        !cetta_exec_saturation_admitted(program, call, facts))
        return CETTA_EXEC_SATURATION_DECLINED;
    CettaExprLen nrules = directives->expr.len;
    CettaExecDirective *rules = nrules
        ? arena_alloc(a, sizeof(*rules) * (size_t)nrules) : NULL;
    if (nrules && !rules)
        return CETTA_EXEC_SATURATION_DECLINED;
    for (CettaExprLen i = 0u; i < nrules; i++)
        if (!cetta_exec_directive_read(directives->expr.elems[i], &rules[i]))
            return CETTA_EXEC_SATURATION_DECLINED;
    bool licensed = host->set_membership_publication &&
        cetta_transform_engine() == CETTA_TRANSFORM_ENGINE_TCALC &&
        exec_saturation_set_license(facts, rules, nrules);
    if (getenv("CETTA_TRANSFORM_TRACE"))
        fprintf(stderr, "[transform] saturate (engine %s) (fast-path %s) (observer completed-set)\n",
                licensed ? "tcalc" : "direct", licensed ? "bulk-set semi-naive" : "none");
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_EXEC_SATURATION_ADMITTED);

    ExecSaturationAtoms proposals = {0}, added = {0};
    Space delta;
    bool delta_live = false;
    bool first = true;
    CettaExecSaturationOutcome outcome = CETTA_EXEC_SATURATION_DONE;
    *answer_out = NULL;
    SpaceEntry read_at = {0};
    for (;;) {
        proposals.len = 0u;
        CETTA_SCOPED_SPACE_WRITE(moment, facts);
        if (CETTA_COORDINATION_ACTIVE() &&
            !exec_saturation_gained(facts, a, &read_at, &added))
            first = true;
        if (!first) {
            space_init_inner(&delta, facts->native.universe);
            delta_live = true;
            for (size_t i = 0u; i < added.len; i++)
                space_add(&delta, added.items[i]);
        }
        CettaU64Index heads = {0};
        bool indexed = licensed && !first;
        for (size_t i = 0u; indexed && i < added.len; i++) {
            SymbolId head = exec_saturation_head(added.items[i]);
            if (head == SYMBOL_ID_NONE) { indexed = false; break; }
            CettaGsltU32IndexInsertResultV1 inserted = cetta_u64_index_insert(&heads, head, 0u);
            indexed = inserted == CETTA_GSLT_U32_INDEX_INSERTED_V1 ||
                inserted == CETTA_GSLT_U32_INDEX_DUPLICATE_V1;
        }
        uint64_t cold = 0u;
        bool ok = positive_round(facts, first ? NULL : &delta, a, rules, nrules,
                                 indexed ? &heads : NULL, &proposals, &cold, NULL, NULL, NULL);
        cetta_u64_index_free(&heads);
        if (licensed && getenv("CETTA_TRANSFORM_TRACE"))
            fprintf(stderr, "[transform] saturation round (cold-rules %llu)\n", (unsigned long long)cold);
        if (delta_live) {
            space_free(&delta);
            delta_live = false;
        }
        cetta_guard_section_close(&moment);
        if (!ok) {
            *answer_out = atom_error(a, call,
                                     atom_symbol(a, "ExecSaturationFailed"));
            outcome = CETTA_EXEC_SATURATION_ERROR;
            break;
        }
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_EXEC_SATURATION_ROUND);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_EXEC_SATURATION_PROPOSAL,
            (uint64_t)proposals.len);
        /* The authored round collects each publication's answer and reads
         * none of them, so a refused addition adds nothing and saturation
         * goes on. */
        added.len = 0u;
        for (size_t i = 0u; i < proposals.len; i++) {
            Atom *stored = NULL;
            (void)host->add_nodup(host->context, space_ref,
                                  proposals.items[i], &stored);
            if (stored && !exec_saturation_push(&added, stored)) {
                *answer_out = atom_error(
                    a, call, atom_symbol(a, "ExecSaturationFailed"));
                outcome = CETTA_EXEC_SATURATION_ERROR;
                break;
            }
        }
        if (outcome != CETTA_EXEC_SATURATION_DONE || added.len == 0u)
            break;
        first = false;
    }
    space_entry_close(&read_at);
    free(proposals.items);
    free(added.items);
    if (outcome == CETTA_EXEC_SATURATION_DONE)
        *answer_out = atom_unit(a);
    return outcome;
}
