#include "internal.h"
#include "match_decision.h"
#include "ordered_partition.h"
#include "gc_budget.h"
#include "term_canon.h"
#include "activation.h"
#include "scalar_trie.h"
#include "eval.h"
#include <assert.h>

/* A compiled observation of one predicate. Each source reference is a
 * position in this immutable revision, including duplicate occurrences.
 * A session has one open query, so selection scratch has one owner. */
typedef struct PlHeadIndex {
    Space rows;
    Arena views;
    Pred *pred;
    uint64_t revision;
    CettaMatchDecisionSemanticIdentity meaning;
    CettaMatchDecision *decision;
    Atom *heads[];
} HeadIndex;

/* A nested call owns its position in the predicate and its cut boundary.
 * Only its retries advance the captured generation's cursor. */
typedef struct PlInvocation {
    Atom *const *inputs;
    Cursor cursor;
} Invocation;
typedef struct {
    Goal restore;
    ChoicePoint point;
    BindingsBuilderWriteMark writes;
    PlFrame *frames;
    CettaCycleEquation *equations;
    size_t retained;
    uint64_t issued;
} Saved;

/* Values outside ordinary constructor syntax require the general graph
 * importer. Neither a partial admission nor a probe executes any goal. */
static bool indirect(const Atom *a, void *ctx) {
    switch (a->kind) {
    case ATOM_SYMBOL:
        return !cetta_scalar_trie_valid_utf8((const uint8_t *)symbol_bytes(g_symbols, atom_symbol_current_id(a)),
                                             symbol_len(g_symbols, atom_symbol_current_id(a)));
    case ATOM_VAR: return false;
    case ATOM_EXPR:
        if (ctx && pl_swi(ctx) && cetta_term_is_nil(a, ((Pl *)ctx)->lists))
            return false;
        return !a->expr.len || (a->expr.len == 1 && (!ctx || !pl_swi(ctx))) ||
               a->expr.len > PL_MAX_ARITY + 1 || !a->expr.elems[0] ||
               a->expr.elems[0]->kind != ATOM_SYMBOL;
    case ATOM_GROUNDED:
        if (ctx && pl_swi(ctx) &&
            (a->ground.gkind == GV_BIGINT || a->ground.gkind == GV_FOREIGN || pl_is_reference(a)))
            return false;
        if (a->ground.gkind == GV_STRING && ctx && pl_swi(ctx))
            return !cetta_scalar_trie_valid_utf8((const uint8_t *)a->ground.sval,
                                                 atom_string_len(a));
        return a->ground.gkind != GV_INT && (a->ground.gkind != GV_FLOAT ||
                                             ((!ctx || !pl_swi(ctx)) && !isfinite(a->ground.fval)));
    }
    return true;
}
static bool accepts(SymbolId head, uint32_t arity, const Atom *leaf) {
    if (leaf)
        return !indirect(leaf, NULL);
    if (!head || arity > PL_MAX_ARITY)
        return false;
    if (!arity && !symbol_eq_cstr(g_symbols, head, "[]"))
        return false;
    return cetta_scalar_trie_valid_utf8((const uint8_t *)symbol_bytes(g_symbols, head),
                                        symbol_len(g_symbols, head));
}
static bool ordinary(Pl *p, const Atom *root) {
    if (root && atom_structural_has_rational(root)) {
        CettaTermMatchStatus status = term_graph_check_compounds((Atom *)root, p->lists, accepts);
        if (status == CETTA_TERM_MATCH_NO_MEMORY)
            pl_exhausted();
        return status == CETTA_TERM_MATCH_OK;
    }
    bool complete = false;
    if (!root)
        return false;
    bool outside = atom_graph_any_checked(root, indirect, NULL, p, SIZE_MAX, &complete);
    if (!complete)
        pl_exhausted();
    return !outside;
}

/* A comparison observes the oldest member of each variable class,
 * independent of the direction in which the binding store linked it.
 * Only observers of variable order need this index. */
typedef struct {
    VarId id;
    uint32_t parent;
} Age;
typedef struct AgeChange {
    struct AgeChange *previous;
    uint32_t slot, parent;
} AgeChange;
typedef struct PlAgePoint {
    AgeChange *last;
    PlFrame *through;
    size_t count;
    BindingsBuilderWriteMark writes;
    const void *origin;
} AgePoint;
typedef struct PlVariableOrder {
    CettaVarIndex index;
    Age *slots;
    size_t capacity;
    Arena *arena;
    AgePoint current;
} VariableOrder;

static size_t order_bytes(const VariableOrder *order) {
    return order ? sizeof(*order) + order->capacity * sizeof(Age) +
                       order->index.cap * sizeof(*order->index.slots) : 0;
}
static void forget_order(Scan *s) {
    if (!s->order)
        return;
    cetta_var_index_free(&s->order->index);
    free(s->order->slots);
    free(s->order);
    s->order = NULL;
}
static void restore_order(Scan *s, const AgePoint *point) {
    VariableOrder *o = s->order;
    if (!point || point->origin != o->current.origin) {
        forget_order(s);
        return;
    }
    /* The variable index validates proposals against the surviving
     * prefix. Undo just the parent edits made after this observation. */
    for (AgeChange *c = o->current.last; c != point->last; c = c->previous)
        o->slots[c->slot].parent = c->parent;
    o->current = *point;
}

size_t pl_scan_bytes(const struct PlScan *s) {
    if (!s)
        return 0;
    CettaAnswerStorageUsage answers;
    if (!cetta_answer_storage_account_usage(s->answers, &answers))
        return SIZE_MAX;
    return sizeof(*s) + order_bytes(s->order) + arena_accounted_live_bytes(&s->terms) +
           (s->survivor ? sizeof(Arena) + arena_accounted_live_bytes(s->survivor) : 0) +
           bindings_builder_owned_vector_bytes(&s->search.bindings) + answers.control_bytes +
           answers.arena_live_bytes;
}
/* The arena retains published identities. A discarded slot closes
 * its allocation sequence before another branch can create a sibling. */
static void close_locals(Scan *s) {
    if (!cetta_frame_identity_is_none(s->locals)) {
        cetta_frame_identity_release(s->locals);
        s->locals = CETTA_FRAME_IDENTITY_NONE;
    }
}
static void free_scan(Scan *s) {
    if (!s)
        return;
    forget_order(s);
    term_graph_assumptions_free(&s->numbers);
    close_locals(s);
    search_context_free(&s->search);
    arena_free(&s->terms);
    if (s->survivor) {
        arena_free(s->survivor);
        free(s->survivor);
    }
    cetta_answer_storage_account_release(s->answers);
    free(s);
}
void pl_close_scan(Pl *p) {
    free_scan(p->run.scan);
    p->run.scan = NULL;
}
static Scan *new_scan(void) {
    Scan *s = calloc(1, sizeof(*s));
    if (!s || !arena_try_init_detached(&s->terms)) {
        free(s);
        return NULL;
    }
    arena_set_block_recycling(&s->terms, true);
    if (!search_context_init(&s->search, NULL, &s->terms)) {
        arena_free(&s->terms);
        free(s);
        return NULL;
    }
    return s;
}
/* Output has stream effects but never returns bindings. The writer
 * may inspect the argument graph without taking over its continuation. */
static bool output_operation(Pl *p, Name name, unsigned arity) {
    if (*name != 'w' && *name != 'p' && *name != 'n' && *name != 'f')
        return false;
    if (arity <= 1 && (!strcmp(name, "nl") || !strcmp(name, "flush_output")))
        return true;
    if ((arity == 2 || arity == 3) && !strcmp(name, "write_term"))
        return true;
    return (arity == 1 || arity == 2) &&
           (!strcmp(name, "write") || !strcmp(name, "writeq") || !strcmp(name, "write_canonical") ||
            (pl_swi(p) && !strcmp(name, "writeln")) ||
            !strcmp(name, "put_char") || !strcmp(name, "put_code") || !strcmp(name, "put_byte"));
}
static bool database_operation(Pl *p, Name name, unsigned arity) {
    return pl_clause_operation(p, name, arity) ||
           (*name == 'e' && arity == 1 && pl_swi(p) && !strcmp(name, "erase"));
}
static bool text_slices(Pl *p, Name name, unsigned arity) {
    return arity == 5 && (!strcmp(name, "sub_atom") || (pl_swi(p) && !strcmp(name, "sub_string")));
}
/* Deterministic operations whose output arguments are closed on success.
 * The bit mask names just the bindings to project onto the caller. */
int pl_command_outputs(Pl *p, Name name, unsigned arity) {
    switch (*name) {
    case 'h':
        if (arity <= 1 && !strcmp(name, "halt"))
            return 0;
        break;
    case 'o':
        if (arity == 3 && !strcmp(name, "op"))
            return 0;
        if ((arity == 3 || arity == 4) && !strcmp(name, "open"))
            return 4;
        if (arity == 2 && pl_swi(p) && !strcmp(name, "open_string"))
            return 2;
        break;
    case 'c':
        if (arity == 1 && (!strcmp(name, "current_input") || !strcmp(name, "current_output")))
            return 1;
        if (((arity == 1 || arity == 2) && !strcmp(name, "close")) ||
            (arity == 2 && !strcmp(name, "char_conversion")))
            return 0;
        break;
    case 's':
        if (pl_swi(p)) {
            if (arity == 2 && (!strcmp(name, "string_codes") || !strcmp(name, "string_chars")))
                return 3;
            if (arity == 2 && !strcmp(name, "string_length"))
                return 2;
            if (arity == 4 && !strcmp(name, "split_string"))
                return 8;
        }
        if ((arity == 1 && (!strcmp(name, "set_input") || !strcmp(name, "set_output"))) ||
            (arity == 2 && (!strcmp(name, "set_stream_position") ||
                            !strcmp(name, "set_prolog_flag"))))
            return 0;
        break;
    case 'n':
    case 'b':
        if (arity == 2 && (!strcmp(name, "number_chars") || !strcmp(name, "number_codes")))
            return 3;
        if (!pl_swi(p))
            break;
        if ((arity == 1 && !strcmp(name, "nb_delete")) ||
            (arity == 2 && (!strcmp(name, "nb_setval") || !strcmp(name, "b_setval") ||
                            !strcmp(name, "nb_linkval"))))
            return 0;
        if (arity == 2 && (!strcmp(name, "nb_getval") || !strcmp(name, "b_getval") ||
                           !strcmp(name, "nb_current")))
            return 2;
        break;
    case 'a':
        if (arity <= 1 && !strcmp(name, "at_end_of_stream"))
            return 0;
        if (arity == 2 && pl_swi(p) && !strcmp(name, "atom_string"))
            return 3;
        break;
    case 'r':
        if (arity == 3 && pl_swi(p) && !strcmp(name, "read_string"))
            return 6;
        break;
    case 'g':
    case 'p':
        if (arity == 2 && pl_swi(p) && !strcmp(name, "prolog_load_context"))
            return 2;
        if ((arity == 1 || arity == 2) &&
            (!strncmp(name, "get_", 4) || !strncmp(name, "peek_", 5))) {
            Name type = strchr(name, '_') + 1;
            if (!strcmp(type, "char") || !strcmp(type, "code") || !strcmp(type, "byte"))
                return 1 << (arity - 1);
        }
        break;
    }
    if (pl_swi(p) && pl_path_name(name, arity)) {
        if (arity == 1 || !strcmp(name, "access_file"))
            return 0;
        if (arity == 2)
            return 2;
        /* absolute_file_name/3 can enumerate several solutions. The
         * other ternary relations also run backwards, with two outputs. */
        if (strcmp(name, "absolute_file_name"))
            return 7;
    }
    return -1;
}
/* once/1 calls its goal and commits to the first answer. In the SWI
 * profile not/1 is \+/1, forall(C,A) is \+ (call(C), \+ call(A)) and
 * ignore(G) is (call(G) -> true ; true). */
static bool first_success(Name name, unsigned arity) {
    return arity == 1 && !strcmp(name, "once");
}
static bool swi_control(Pl *p, Name name, unsigned arity) {
    return pl_swi(p) && ((arity == 1 && (!strcmp(name, "not") || !strcmp(name, "ignore"))) ||
                         (arity == 2 && !strcmp(name, "forall")) || pl_phrase_call(name, arity));
}
/* The input to a meta-call can contain already bound variables.
 * A variable still open at entry remains an implicit call/1 with
 * its own delimiter, even if an earlier conjunct later binds it. */
static bool open_control(Pl *p, Name name, unsigned arity) {
    Op op = pl_control_opcode(p, name, arity);
    return pl_branch(op) || op == META || op == NEGATE ||
           (pl_swi(p) && arity == 2 && !strcmp(name, ":")) || pl_collects(name, arity) ||
           pl_exception_op(name, arity) != CALL || pl_concatenates(name, arity) ||
           output_operation(p, name, arity) || (arity >= 2 && arity <= 8 && !strcmp(name, "call")) ||
           first_success(name, arity) || swi_control(p, name, arity) ||
           database_operation(p, name, arity) || pl_command_outputs(p, name, arity) >= 0 ||
           pl_environment_query(name, arity) != PL_INSPECT_NONE || text_slices(p, name, arity);
}
static Op syntax_opcode(Pl *p, const Atom *a) {
    if (a->kind == ATOM_VAR)
        return META;
    bool symbol = a->kind == ATOM_SYMBOL;
    SymbolId id = symbol ? atom_symbol_current_id(a) : atom_symbol_current_id(a->expr.elems[0]);
    Name name = symbol_bytes(g_symbols, id);
    if (strlen(name) != symbol_len(g_symbols, id))
        return CALL;
    return pl_control_opcode(p, name, symbol ? 0 : a->expr.len - 1);
}
/* A large shared spine or an invalid goal goes to the existing
 * validating normalizer before any branch can consume an effect. */
static Atom *control_spine(Pl *p, Atom *a, unsigned *remaining, bool resolve) {
    if (!*remaining)
        return NULL;
    --*remaining;
    if (resolve && a->kind == ATOM_VAR)
        a = (Atom *)pl_scan_resolve(p, a);
    if (a->kind == ATOM_VAR || a->kind == ATOM_SYMBOL)
        return a;
    if (a->kind != ATOM_EXPR || indirect(a, NULL))
        return NULL;
    if (!pl_branch(syntax_opcode(p, a)))
        return a;
    /* Freeze only goal positions at entry. Substituting inside a
     * template would introduce a new prefix before a back edge. */
    Atom *left = control_spine(p, a->expr.elems[1], remaining, resolve);
    Atom *right = left ? control_spine(p, a->expr.elems[2], remaining, resolve) : NULL;
    if (!right)
        return NULL;
    if (left == a->expr.elems[1] && right == a->expr.elems[2])
        return a;
    Atom *pair = atom_expr3(&p->run.scan->terms, a->expr.elems[0], left, right);
    if (!pair)
        pl_exhausted();
    return pair;
}
static Atom *control_tree(Pl *p, Atom *a, bool resolve) {
    unsigned remaining = 1024;
    return control_spine(p, a, &remaining, resolve);
}
Goal *pl_syntax_goal(Pl *p, Atom *value, Goal *rest, size_t cut) {
    Op op = syntax_opcode(p, value);
    if (op == CALL || op == META || op == NEGATE)
        op = ENTER_ATOMS;
    Goal *g = pl_goal(p, op, NULL, rest, p->run.step_handler, cut);
    g->compiled.code = NULL;
    g->compiled.syntax = value;
    g->compiled.imported = NULL;
    return g;
}
/* Both readers choose a predicate, a structural primitive or an
 * open control spine before any execution or change of authority. */
static bool direct_term(Pl *p, Name name, unsigned arity, Op op) {
    if (pl_swi(p)) {
        if (arity == 1 && (!strcmp(name, "cyclic_term") || !strcmp(name, "string")))
            return true;
        if (arity == 2 &&
            (!strcmp(name, "=@=") || !strcmp(name, "\\=@=") || !strcmp(name, "variant_hash") ||
             !strcmp(name, "msort")))
            return true;
    }
    return pl_term_operation(name, arity, op);
}
static bool admit(Pl *p, Name name, unsigned arity, Pred **pred, Op *op) {
    /* A user definition answers a call of its name, but never replaces a
     * construct that is compiled to its own instruction. */
    *pred = pl_name_opcode(p, name, arity) == CALL ? pl_pred(p, name, arity, false) : NULL;
    if (*pred && (*pred)->defined) {
        *op = CALL;
        return true;
    }
    *pred = NULL;
    if (open_control(p, name, arity)) {
        *op = ENTER_ATOMS;
        return true;
    }
    *op = arity == 2 ? pl_binary_opcode(name) : CALL;
    return direct_term(p, name, arity, *op);
}
static Scan *begin_activation(Pl *p, Pred *pred, Op op) {
    Scan *s = new_scan();
    if (!s)
        pl_exhausted();
#ifdef CETTA_PROLOG_OBSERVE
    s->owner = p;
#endif
    p->run.scan = s;
    s->constructors = p->lists;
    s->equal = pl_swi(p) ? exact_leaf : same_leaf;
    s->pred = pred;
    s->primitive = op;
    return s;
}
bool pl_open_scan(Pl *p, const Atom *goal, const Atom *projection) {
    PL_OBSERVE(p, PL_SEEN_ATTEMPT);
    if (p->symbols != g_symbols || !goal ||
        (goal->kind != ATOM_EXPR && goal->kind != ATOM_SYMBOL) || indirect(goal, NULL)) {
        PL_OBSERVE_DECLINE(p, PL_DECLINE_DOMAIN, NULL);
        return false;
    }
    bool atom = goal->kind == ATOM_SYMBOL;
    SymbolId id = atom ? atom_symbol_current_id(goal) : atom_symbol_current_id(goal->expr.elems[0]);
    unsigned arity = atom ? 0 : goal->expr.len - 1;
    Name name = symbol_bytes(p->symbols, id);
    Pred *pred;
    Op op;
    if (strlen(name) != symbol_len(p->symbols, id) || !admit(p, name, arity, &pred, &op)) {
        PL_OBSERVE_DECLINE(p, PL_DECLINE_UNKNOWN, NULL);
        return false;
    }
    if (op == ENTER_ATOMS && !control_tree(p, (Atom *)goal, false)) {
        PL_OBSERVE_DECLINE(p, PL_DECLINE_CONTROL, NULL);
        return false;
    }
    if (!ordinary(p, goal) || !ordinary(p, projection)) {
        PL_OBSERVE_DECLINE(p, PL_DECLINE_REPRESENTATION, NULL);
        return false;
    }
    if (pl_swi(p)) {
        /* The same decision as for a parsed goal, made on a temporary
         * image of the call with fresh variables. */
        Mark before = mark(p);
        Term *image = pl_observe_term(p, NULL, (Atom *)goal);
        bool mutable = pl_mutable_query(p, image);
        PL_OBSERVE_MUTABLE(p, image, mutable);
        pl_reset(p, before);
        if (mutable) {
            PL_OBSERVE_DECLINE(p, PL_DECLINE_MUTABLE, NULL);
            return false;
        }
    }
    Scan *s = begin_activation(p, pred, op);
    Atom *roots[] = {(Atom *)goal, (Atom *)projection};
    if (!cetta_instantiate_frame_terms(&s->terms, roots, 2))
        pl_exhausted();
    s->goal = roots[0];
    if (pred && pred->arity)
        s->inputs = s->goal->expr.elems + 1;
    s->projection = roots[1];
    s->base = search_context_save(&s->search);
    pl_prepare(p);
    PL_OBSERVE(p, PL_SEEN_ADMITTED);
    return true;
}

static void destroy_index(HeadIndex *index) {
    if (!index)
        return;
    cetta_match_decision_free(index->decision);
    arena_free(&index->views);
    space_free(&index->rows);
    free(index);
}
void pl_free_index(Pl *p) {
    destroy_index(p->heads);
    p->heads = NULL;
}

/* An integral float may alias an integer in the caller's index, and
 * the caller may distinguish the signs of zero. Both would make this
 * literal an unsafe rejection key. The matcher decides these positions.
 * All other structural coordinates remain available for discrimination. */
static CettaMatchDecisionPatternClass classify(void *ctx, uint32_t ref, const CettaExprIndex *path,
                                               uint32_t depth, Atom *term) {
    (void)ctx;
    (void)ref;
    (void)path;
    (void)depth;
    if (term->kind == ATOM_VAR)
        return CETTA_MATCH_DECISION_PATTERN_OPAQUE;
    if (term->kind == ATOM_GROUNDED && term->ground.gkind == GV_FLOAT &&
        trunc(term->ground.fval) == term->ground.fval)
        return CETTA_MATCH_DECISION_PATTERN_OPAQUE;
    return CETTA_MATCH_DECISION_PATTERN_STRUCTURAL;
}

static uint64_t presentation(void) {
    /* Keys use atom_lane_hash. A different host may hash the same
     * integer differently even though Prolog equality stays fixed. */
    return eval_current_language_id ? 1u + (uint64_t)eval_current_language_id() : 0u;
}

static HeadIndex *compile(Pl *p, Pred *pred) {
    if (pred->all.count > (SIZE_MAX - sizeof(HeadIndex)) / sizeof(Atom *))
        return NULL;
    HeadIndex *index = calloc(1, sizeof(*index) + pred->all.count * sizeof(Atom *));
    if (!index ||
        !space_try_init_with_universe(&index->rows, cetta_term_domain_universe(p->domain))) {
        free(index);
        return NULL;
    }
    if (!arena_try_init_detached(&index->views)) {
        space_free(&index->rows);
        free(index);
        return NULL;
    }
    if (!pl_fact_rows(p, pred, &index->rows))
        goto fail;
    index->pred = pred;
    index->revision = pred->revision;
    size_t count = space_length64(&index->rows);
    if (!count)
        return index;
    index->meaning = (CettaMatchDecisionSemanticIdentity){
        .language_id = CETTA_LANGUAGE_PROLOG,
        .profile_id = p->profile,
        .presentation_identity = presentation(),
        .compiler_identity = cetta_match_decision_compiler_identity(),
    };
    CettaMatchDecisionEquation *eq = calloc(count, sizeof(*eq));
    if (!eq)
        goto fail;
    for (size_t i = 0; i < count; ++i) {
        Atom *head = space_view_at64(&index->rows, i, &index->views);
        if (!head) {
            free(eq);
            goto fail;
        }
        index->heads[i] = head;
        eq[i] = (CettaMatchDecisionEquation){head, (uint32_t)i};
    }
    index->decision = cetta_match_decision_compile(
        space_read_token(&index->rows), index->meaning, eq, count, CETTA_MATCH_DECISION_DEEP, 0,
        (CettaMatchDecisionRealization){0}, classify, NULL);
    free(eq);
    if (index->decision)
        return index;
fail:
    destroy_index(index);
    return NULL;
}

/* The index selects the narrowest posting. Check other rigid arguments
 * before scheduling a retry. The budget limits work on a shared DAG.
 * Unseen coordinates and repeated variables go to the matcher. */
static bool compatible(Scan *scan, Atom *stored, Atom *query, unsigned *remaining) {
    if (stored->kind == ATOM_VAR || query->kind == ATOM_VAR || stored == query)
        return true;
    if (query->kind != ATOM_EXPR)
        return scan->equal(stored, query);
    if (stored->kind != ATOM_EXPR || stored->expr.len != query->expr.len)
        return false;
    for (CettaExprIndex i = 0; i < query->expr.len && *remaining; i++) {
        --*remaining;
        if (!compatible(scan, stored->expr.elems[i], query->expr.elems[i], remaining))
            return false;
    }
    return true;
}
static bool possible(void *ctx, uint32_t ref, Atom *head, Atom *query) {
    (void)ref;
    unsigned remaining = 32;
    return compatible(ctx, head, query, &remaining);
}

static Goal *call_goal(Pl *p, Invocation *call, Goal *rest, size_t cut) {
    Goal *g = pl_goal(p, MATCH_ATOMS, NULL, rest, p->run.step_handler, cut);
    g->invocation = call;
    return g;
}

static Goal *selected_inputs(Pl *p, Atom *const *inputs, Cursor cursor, Goal *rest) {
    Invocation *call = pl_raw(p->heap, sizeof(*call));
    *call = (Invocation){inputs, cursor};
    return call_goal(p, call, rest, p->run.depth);
}
/* Only an immutable input can eliminate a clause before it is tried.
 * The selected guard still executes. A second possible proof requires
 * the ordinary cursor, even when both bodies would yield the same value. */
static Goal *integer_call(Pl *p, Pred *pred, Atom *const *args, Goal *rest,
                          uint32_t delivery) {
    if (pred->all.count > PL_INPUT_LIMIT || pred->dynamic || pred->module || pred->tabled ||
        pred->meta_arguments || !p->exclusive_writer || p->run.cleanup || p->run.finishing ||
        p->run.delays.service)
        return NULL;
    uint32_t n = pred->arity;
    assert(n >= 2 && n <= PL_INPUT_LIMIT);
    Atom *inputs[PL_INPUT_LIMIT];
    for (uint32_t j = 0; j + 1 < n; ++j) {
        Atom *v = args[j];
        if (v->kind == ATOM_VAR)
            v = (Atom *)pl_scan_resolve(p, v);
        if (v->kind != ATOM_GROUNDED || v->ground.gkind != GV_INT)
            return NULL;
        inputs[j] = v;
    }
    inputs[n - 1] = args[n - 1];
    Clause *chosen = NULL;
    for (Link *link = pred->all.first; link; link = link->next) {
        Clause *c = link->clause;
        if (!c->integer_rule || c->died != UINT64_MAX || c->context)
            return NULL;
        if (pl_integer_guard(c->code->left->term, inputs)) {
            if (chosen)
                return NULL;
            chosen = c;
        }
    }
    if (!chosen)
        return NULL;
    PL_OBSERVE(p, PL_SEEN_SHARED_CLAUSE);
    p->context = pred->name;
    p->context_arity = n;
    Scan *s = p->run.scan;
    PlFrame *f = pl_alloc(&s->terms, sizeof(*f) + chosen->slots * sizeof(Atom *));
    *f = (PlFrame){.parent = s->frames, .count = chosen->slots, .inherited = n,
                   .delivery = delivery};
    memcpy(f->slots, inputs, n * sizeof(*inputs));
    s->frames = f;
    Goal *body = pl_shared_code(p, chosen->code, f, rest, p->run.depth);
    return pl_goal(p, SUCCEED, NULL, body, p->run.step_handler, p->run.depth);
}

static Goal *invoke_inputs(Pl *p, Pred *pred, Atom *const *inputs, Goal *rest) {
    if (pred->all.first && pred->all.first->clause->integer_rule) {
        Goal *selected = integer_call(p, pred, inputs, rest, 1);
        if (selected)
            return selected;
    }
    Cursor cursor;
    pl_atom_inputs(p, pred, inputs, &cursor);
    return selected_inputs(p, inputs, cursor, rest);
}
Goal *pl_invoke_clauses(Pl *p, Pred *pred, Atom *value, Goal *rest) {
    return invoke_inputs(p, pred, pred->arity ? value->expr.elems + 1 : NULL, rest);
}

/* A positional matcher or decision tree needs the entire expression.
 * Ordinary indexed calls use just the argument vector, with no second
 * lookup of the predicate symbol. Build any expression before saving
 * the cursor base so retry retains the same syntax. */
static void require_goal(Pl *p, Scan *s) {
    if (s->goal)
        return;
    size_t n = s->pred->arity;
    Atom *goal = atom_expr_builder_begin(&s->terms, n + 1);
    if (!goal)
        pl_exhausted();
    goal->expr.elems[0] =
        atom_symbol_id(&s->terms, pl_name_symbol(p, s->pred->name));
    memcpy(goal->expr.elems + 1, s->inputs, n * sizeof(Atom *));
    s->goal = atom_expr_builder_finish(&s->terms, goal);
    if (!s->goal)
        pl_exhausted();
    s->base = search_context_save(&s->search);
}

/* Capture the visible generation at CALL, after any zero-fuel pauses.
 * A rule added between opening and entry can change the instruction
 * required. Beyond entry the same selection serves every retry. */
bool pl_scan_enter(Pl *p) {
    Scan *s = p->run.scan;
    Pred *pred = s->pred;
    if ((!pred && s->primitive == ENTER_ATOMS) || (pred && (pred->tabled || pred->meta_arguments))) {
        require_goal(p, s);
        p->run.projection = variable(p);
        p->run.todo = pl_syntax_goal(p, s->goal, NULL, 0);
        PL_OBSERVE(p, PL_SEEN_ENTERED);
        return true;
    }
    if (!pred) {
        p->run.todo = call_goal(p, NULL, NULL, 0);
        PL_OBSERVE(p, PL_SEEN_ENTERED);
        return true;
    }
    if (!pred->defined) {
        /* The predicate was removed between opening and the first advance. */
        PL_OBSERVE_DECLINE(p, PL_DECLINE_UNKNOWN, NULL);
        require_goal(p, s);
        bool ok = pl_import_goal(p, s->goal, s->projection, p->run.first);
        pl_close_scan(p);
        return ok;
    }
    if (pred->rules) {
        p->run.projection = variable(p);
        p->run.todo = invoke_inputs(p, pred, s->inputs, NULL);
        PL_OBSERVE(p, PL_SEEN_ENTERED);
        return true;
    }
    /* A flat call made entirely of holes has no discrimination key.
     * Its arguments entered together in one fresh frame. The positional
     * matcher checks linearity and the ground subject before binding. */
    s->positional = true;
    bool compound = false;
    for (unsigned i = 0; i < pred->arity; i++) {
        if (s->inputs[i]->kind != ATOM_VAR)
            s->positional = false;
        if (s->inputs[i]->kind == ATOM_EXPR)
            compound = true;
        if (compound)
            break;
    }
    if (s->positional || compound)
        require_goal(p, s);
    if (pl_atom_inputs(p, pred, s->inputs, &s->cursor) || s->positional || pred->all.count <= 1 ||
        atom_structural_has_rational(s->goal)) {
        s->indexed = true;
        p->run.todo = call_goal(p, NULL, NULL, 0);
        PL_OBSERVE(p, PL_SEEN_ENTERED);
        return true;
    }
    require_goal(p, s);
    HeadIndex *index = p->heads;
    if (!index || index->pred != pred || index->revision != pred->revision ||
        (index->decision && index->meaning.presentation_identity != presentation())) {
        pl_free_index(p);
        p->heads = index = compile(p, pred);
        if (!index)
            return false;
    }
    if (index->decision &&
        cetta_match_decision_select(index->decision, &index->rows, index->meaning, s->goal,
                                    UINT64_MAX, possible, s, &s->positions,
                                    &s->count) != CETTA_MATCH_DECISION_SELECT_READY)
        return false;
    p->run.todo = call_goal(p, NULL, NULL, 0);
    PL_OBSERVE(p, PL_SEEN_ENTERED);
    return true;
}

/* Only variables on the probed path need resolving. Do not copy
 * an already bound list to index its outermost constructor. */
static inline const Atom *resolve_in(Bindings *b, const Atom *term) {
    BindingValue image;
    if (term->kind != ATOM_VAR)
        return term;
    image = bindings_lookup_value_id(b, term->var_id);
    if (!image.skeleton)
        return term;
    if (binding_value_is_contextual(image))
        return NULL;
    if (image.skeleton->kind != ATOM_VAR)
        return image.skeleton;
    term = image.skeleton;
    if (!bindings_resolve_value_preview(b, binding_value_from_atom((Atom *)term), &image) ||
        binding_value_is_contextual(image) || !image.skeleton)
        return NULL;
    return image.skeleton;
}
const Atom *pl_scan_resolve(Pl *p, const Atom *term) {
    const Atom *a = resolve_in(&p->run.scan->search.bindings.current, term);
    if (!a)
        pl_exhausted();
    return a;
}
Atom *pl_scan_image(Pl *p, VarId id) {
    Scan *s = p->run.scan;
    Atom *value;
    if (!cetta_unify_edge(&s->search.bindings.current, s->equations, id, &value))
        pl_exhausted();
    return value;
}
/* An alternative belongs to the existing choice stack. Its saved view
 * holds no resources of its own. A cut can discard it by dropping the
 * stack entry, while retry restores values and frame identities together. */
Goal *pl_scan_save(Pl *p, Goal *resume) {
    Scan *s = p->run.scan;
    if (pl_tag(deref(p->run.projection)) != VARIABLE)
        return resume;
    ChoicePoint saved = search_context_save(&s->search);
    Saved *a = pl_raw(&s->terms, sizeof(*a));
    a->restore = (Goal){.op = RESTORE_ATOMS, .next = resume};
    if (s->order) {
        a->restore.ages = pl_raw(&s->terms, sizeof(AgePoint));
        *a->restore.ages = s->order->current;
    }
    a->point = saved;
    a->writes = bindings_builder_write_mark(search_context_builder(&s->search));
    a->frames = s->frames;
    a->equations = s->equations;
    a->retained = s->retained;
    a->issued = s->issued;
    return &a->restore;
}
Goal *pl_scan_restore(Pl *p, Goal *resume) {
    PL_OBSERVE(p, PL_SEEN_SHARED_ROLLBACK);
    Saved *a = (Saved *)resume;
    Scan *s = p->run.scan;
    Goal *next = resume->next;
    if (s->order)
        restore_order(s, resume->ages);
    s->frames = a->frames;
    s->equations = a->equations;
    s->retained = a->retained;
    /* A failed guard that issued no new slots leaves the active
     * namespace intact. A discarded slot must never be reused. */
    if (s->issued != a->issued)
        close_locals(s);
    search_context_rollback(&s->search, a->point);
    s->paused_epoch = 0;
    return next;
}
Goal *pl_shared_code(Pl *p, Code *code, PlFrame *frame, Goal *rest, size_t cut) {
    Op op = code->op;
    if (op == SUCCEED)
        return rest;
    if (!pl_branch(op) && op != CUT && op != FAIL && op != ARITHMETIC)
        op = ENTER_ATOMS;
    Goal *g = pl_goal(p, op, NULL, rest, p->run.step_handler, cut);
    g->compiled.code = code;
    g->compiled.frame = frame;
    return g;
}

/* The variable surviving a chain of aliases has the age of its oldest
 * member. Retain the live representatives in first-occurrence order for
 * subsequent term comparisons, including after several evacuations. */
typedef struct {
    Bindings *bindings;
    CettaVarMap live, ordered;
    uint64_t *labels, label;
} Survivors;
static bool remember_age(const Atom *a, void *ctx) {
    if (!a || a->kind != ATOM_VAR)
        return false;
    Survivors *vars = ctx;
    const Atom *value = resolve_in(vars->bindings, a);
    if (!value)
        return true;
    if (value->kind != ATOM_VAR)
        return false;
    VarId id = value->var_id;
    Atom *live = cetta_var_map_lookup(&vars->live, id);
    if (!live)
        return false;
    if (!cetta_var_map_add(&vars->ordered, id, live))
        return true;
    if (vars->labels && vars->label) {
        CettaVarMap *v = &vars->ordered;
        size_t pos = cetta_var_map_position(v, id);
        if (pos == SIZE_MAX)
            return true;
        if (!vars->labels[pos])
            vars->labels[pos] = vars->label;
    }
    return false;
}
static bool visit_variables(Atom *a, AtomTreePredicate visit, void *vars) {
    bool complete = false;
    return !atom_has_vars(a) ||
           (!atom_graph_any_checked(a, visit, NULL, vars, SIZE_MAX, &complete) && complete);
}
static bool ordered_variables(Scan *old, PlFrame **frames, size_t depth, Survivors *vars) {
    bool ok = true;
    if (old->goal)
        ok = visit_variables(old->goal, remember_age, vars) &&
             visit_variables(old->projection, remember_age, vars);
    for (size_t i = 0; ok && i < depth; i++) {
        PlFrame *f = frames[i];
        if (vars->ordered.len == vars->live.len) {
            if (!vars->labels)
                break;
            if (!f->label_base && f != old->roots)
                continue;
        }
        for (uint32_t j = f->inherited; j < f->count && ok; j++) {
            if (vars->labels)
                vars->label = pl_slot_label(old, f, j);
            ok = !remember_age(f->slots[j], vars);
        }
    }
    return ok;
}
static void save_parent(void *context, uint32_t slot, uint32_t parent) {
    VariableOrder *o = context;
    AgeChange *c = pl_raw(o->arena, sizeof(*c));
    *c = (AgeChange){o->current.last, slot, parent};
    o->current.last = c;
}
static CettaOrderedPartition age_classes(VariableOrder *o) {
    return (CettaOrderedPartition){o->slots, sizeof(Age), offsetof(Age, parent), save_parent, o};
}
static size_t order_position(const VariableOrder *o, VarId id) {
    return cetta_var_index_find_records(&o->index, o->slots, sizeof(Age), o->current.count, id);
}
static bool note_age(const Atom *a, void *ctx) {
    VariableOrder *o = ctx;
    if (!a || a->kind != ATOM_VAR || order_position(o, a->var_id) != SIZE_MAX)
        return false;
    if (o->current.count == o->capacity) {
        size_t n = o->capacity ? o->capacity * 2 : 16;
        Age *grown = n <= UINT32_MAX && n <= SIZE_MAX / sizeof(Age)
                         ? realloc(o->slots, n * sizeof(Age)) : NULL;
        if (!grown)
            return true;
        o->capacity = n;
        o->slots = grown;
    }
    size_t at = o->current.count++;
    o->slots[at] = (Age){a->var_id, (uint32_t)at};
    return !cetta_var_index_note_records(&o->index, o->slots, sizeof(Age), o->current.count);
}
static bool note_alias(void *ctx, VarId id) {
    Scan *s = ctx;
    BindingValue v = bindings_lookup_value_id(&s->search.bindings.current, id);
    if (!v.skeleton || v.skeleton->kind != ATOM_VAR)
        return true;
    if (binding_value_is_contextual(v))
        return false;
    VariableOrder *o = s->order;
    size_t a = order_position(o, id), b = order_position(o, v.skeleton->var_id);
    if (a != SIZE_MAX && b != SIZE_MAX)
        cetta_classes_join(age_classes(o), (uint32_t)a, (uint32_t)b);
    return true;
}
uint32_t pl_variable_age(VariableOrder *o, VarId id) {
    size_t i = order_position(o, id);
    if (i == SIZE_MAX)
        pl_exhausted();
    return cetta_class_first(age_classes(o), (uint32_t)i);
}
/* Every new slot extends the order. Every variable-to-variable write
 * joins two classes. Consuming these edges once avoids following the
 * entire alias chain from every slot at every comparison. */
VariableOrder *pl_variable_order(Pl *p) {
    Scan *s = p->run.scan;
    VariableOrder *o = s->order;
    if (!o) {
        s->order = o = calloc(1, sizeof(*o));
        if (!o || (s->goal && (!visit_variables(s->goal, note_age, o) ||
                               !visit_variables(s->projection, note_age, o))))
            pl_exhausted();
        o->arena = &s->terms;
        /* Marks predating a tail trim can outlive the old inventory. */
        o->current.origin = pl_raw(o->arena, 1);
    }
    if (s->frames != o->current.through) {
        size_t n = 0;
        for (PlFrame *f = s->frames; f != o->current.through; f = f->parent) {
            if (!f)
                pl_exhausted();
            ++n;
        }
        ArenaMark before = arena_mark(&p->scratch);
        PlFrame *local[16];
        PlFrame **frames = n <= 16 ? local : pl_raw(&p->scratch, n * sizeof(*frames));
        size_t pos = n;
        for (PlFrame *f = s->frames; f != o->current.through; f = f->parent)
            frames[--pos] = f;
        for (size_t i = 0; i < n; ++i)
            for (uint32_t j = frames[i]->inherited; j < frames[i]->count; ++j)
                if (note_age(frames[i]->slots[j], o))
                    pl_exhausted();
        arena_reset(&p->scratch, before);
        o->current.through = s->frames;
    }
    BindingsBuilder *bb = search_context_builder(&s->search);
    if (!bindings_builder_visit_bound_since(bb, o->current.writes, note_alias, s))
        pl_exhausted();
    o->current.writes = bindings_builder_write_mark(bb);
    return o;
}

static bool keep_ages(Scan *old, Scan *fresh, Atom *call, PlFrame **frames, size_t depth) {
    Survivors vars = {.bindings = &old->search.bindings.current};
    Atom *roots[] = {call, fresh->projection};
    bool ok = cetta_unify_support(&vars.live, NULL, NULL, roots, 2);
    if (!ok || !vars.live.len)
        goto done;
    if (old->crossed) {
        size_t bytes = (size_t)vars.live.len * sizeof(uint64_t);
        if (!arena_try_reserve(&fresh->terms, bytes)) {
            ok = false;
            goto done;
        }
        fresh->root_labels = vars.labels = memset(arena_alloc(&fresh->terms, bytes), 0, bytes);
    }
    if (vars.live.len == 1 && !vars.labels) {
        CettaVarMapEntry v = vars.live.items[0];
        ok = cetta_var_map_add(&vars.ordered, v.source_id, v.mapped_var);
    } else
        ok = ordered_variables(old, frames, depth, &vars);
    if (ok && vars.live.len != vars.ordered.len)
        PL_OBSERVE_DECLINE(old->owner, PL_DECLINE_AGE, NULL);
    size_t bytes = sizeof(PlFrame) + (size_t)vars.ordered.len * sizeof(Atom *);
    ok = ok && vars.live.len == vars.ordered.len && arena_try_reserve(&fresh->terms, bytes);
    if (ok) {
        PlFrame *base = arena_alloc(&fresh->terms, bytes);
        *base = (PlFrame){.count = vars.ordered.len};
        for (uint32_t i = 0; i < base->count; i++)
            base->slots[i] = vars.ordered.items[i].mapped_var;
        fresh->frames = base;
    }
done:
    cetta_var_map_free(&vars.live);
    cetta_var_map_free(&vars.ordered);
    return ok;
}

static Saved *alternative(Pl *p, size_t i) {
    return (Saved *)p->run.choices[i].resume;
}
/* A tail call may since have trimmed a live alternative's chain from the
 * current one. Each chain extends a prefix of the one saved before it, and
 * its own frames predate every frame pushed after its mark: the oldest chain
 * comes first in age order, then the frames each later one adds. */
static PlFrame **frame_order(Pl *p, size_t live, PlFrame *current, size_t *depth) {
    if (!live)
        return pl_frame_order(p, current, depth);
    PlMap seen = {0};
    size_t *added = pl_raw(&p->scratch, (live + 1) * sizeof(*added));
    *depth = 0;
    for (size_t i = 0; i <= live; i++) {
        added[i] = 0;
        for (PlFrame *f = i < live ? alternative(p, i)->frames : current;
             f && !pl_lookup(&seen, f); f = f->parent, added[i]++)
            pl_remember(p, &seen, f, f);
        *depth += added[i];
    }
    PlFrame **all = pl_raw(&p->scratch, *depth * sizeof(*all));
    for (size_t i = 0, end = 0; i <= live; i++) {
        PlFrame *f = i < live ? alternative(p, i)->frames : current;
        end += added[i];
        for (size_t j = end; j > end - added[i]; f = f->parent)
            all[--j] = f;
    }
    return all;
}

/* Copy the call and its answer template in one relocation session.
 * A pending compiled instruction can still borrow its clause code. */
static Atom *evacuate(Pl *p, Atom *call, uint64_t epoch, size_t live) {
    double started = pl_thread_cputime();
    Scan *old = p->run.scan;
    Bindings *b = &old->search.bindings.current;
    Atom *goal, *answer;
    if (old->equations) {
        /* Seal the two roots together before the variables that identified
         * their shared constructors disappear. Applying a substitution
         * separately can add a finite prefix to a cycle carried by CALL. */
        Atom *pair = atom_expr3(&old->terms, atom_symbol_id(&old->terms, old->constructors.cell),
                                call, old->projection);
        Atom *graph = cetta_unify_graph(&old->search, pair, old->equations, old->constructors);
        Atom *roots = term_graph_open_compound(&old->terms, graph, old->constructors);
        if (!roots || roots->kind != ATOM_EXPR || roots->expr.len != 3)
            pl_exhausted();
        goal = term_graph_open_compound(&old->terms, roots->expr.elems[1], old->constructors);
        answer = roots->expr.elems[2];
    } else {
        goal = bindings_apply_graph(b, &old->terms, call);
        answer = bindings_apply_graph(b, &old->terms, old->projection);
    }
    if (!goal || !answer)
        pl_exhausted();
    size_t depth;
    ArenaMark mark = arena_mark(&p->scratch);
    PlFrame **frames = frame_order(p, live, old->frames, &depth);
    Scan *fresh = new_scan();
    if (!fresh)
        pl_exhausted();
#ifdef CETTA_PROLOG_OBSERVE
    fresh->owner = p;
#endif
    /* The substitution has already been applied. No survivor has an
     * edge into the new nursery and a closed survivor need not move.
     * Pending instructions and bindings stay in the rewindable arena. */
    Arena *destination = old->survivor;
    bool minor = destination && cetta_gc_keep_survivors(destination->live_bytes, old->last_full);
    if (!minor) {
        destination = calloc(1, sizeof(*destination));
        if (!destination || !arena_try_init_detached(destination)) {
            free(destination);
            free_scan(fresh);
            pl_exhausted();
        }
        arena_set_runtime_kind(destination, CETTA_ARENA_RUNTIME_KIND_SURVIVOR);
        fresh->survivor = destination;
    }
    ArenaMark before = arena_mark(destination);
    AtomDeepCopySession *copy = atom_deep_copy_session_new(destination);
    Atom *next = copy ? atom_deep_copy_session_copy(copy, goal) : NULL;
    fresh->projection = next ? atom_deep_copy_session_copy(copy, answer) : NULL;
    atom_deep_copy_session_free(copy);
    /* The old scan is intact until here, so a copy that fails declines. */
    if (!fresh->projection || !keep_ages(old, fresh, next, frames, depth)) {
        if (minor)
            arena_reset(destination, before);
        free_scan(fresh);
        arena_reset(&p->scratch, mark);
        return NULL;
    }
    arena_reset(&p->scratch, mark);
    if (minor) {
        fresh->survivor = destination;
        old->survivor = NULL;
    }
    fresh->retained = destination->live_bytes;
    fresh->last_full = minor ? old->last_full : fresh->retained;
    arena_set_older_generation(&fresh->terms, destination);
    fresh->roots = fresh->frames;
    fresh->crossed = old->crossed;
    fresh->printed = old->printed;
    fresh->constructors = old->constructors;
    fresh->equal = old->equal;
    fresh->primitive = old->primitive;
    p->run.scan = fresh;
    free_scan(old);
    p->run.todo = NULL;
    Mark base = p->load_mark;
    base.epoch = epoch;
    /* A storage move preserves both the current assignment history and
     * the position in that history visible from each earlier choice. */
    if (p->globals)
        base.assignments = p->globals->assignments;
    pl_reset(p, base);
    p->run.projection = variable(p);
    for (size_t i = 0; i < p->run.vars.len; i++)
        p->run.vars.items[i].var = variable(p);
    p->statistics.collecting += pl_thread_cputime() - started;
    if (pl_reclaim_due(p))
        pl_collect_clauses(p, epoch);
    size_t held = cetta_gc_budget_add(fresh->terms.live_bytes, fresh->retained);
    p->collect_after = cetta_gc_budget_add(cetta_gc_budget_product(held, 2), 1u << 20);
    return next;
}

/* Collect each waiting activation once, for the oldest alternative that
 * waits on it, else for the continuation, including slots shared by several
 * instructions. A goal list continuing in an older one's goals moves only
 * its own. A closed syntax goal can move as a root. Substitution in an open
 * control spine could turn an implicit call into a transparent cut. */
typedef struct WaitingFrame {
    struct WaitingFrame *next;
    PlFrame *source, *moved;
    size_t index;
    uint32_t count;
} WaitingFrame;
typedef struct WaitingGoal {
    struct WaitingGoal *previous;
    WaitingFrame *frame;
    Op op;
    bool conditional;
    Code *code;
    size_t cut;
    Atom *syntax;
    size_t index;
    Invocation call;
    unsigned arity;
    Goal *moved;
} WaitingGoal;
/* A goal list: its own goals, last first, their frames, and where it joins. */
typedef struct {
    WaitingGoal *goals, *join;
    WaitingFrame *frames;
} Waiting;

static unsigned inputs_len(const Goal *goal) {
    if (goal->op == INSPECT_ATOMS)
        return 1;
    const Invocation *call = goal->invocation;
    const Link *next = call->cursor.exact ? call->cursor.exact : call->cursor.wild;
    return next ? next->clause->owner->arity : 0;
}
static bool wait_goals(Pl *p, PlMap *table, PlMap *seen, Goal *g, bool saved, Waiting *w,
                       size_t *n) {
    for (; g; g = g->next) {
        if ((w->join = pl_lookup(seen, g)))
            return true;
        if (g->handler || g->term)
            return false;
        WaitingFrame *f = NULL;
        Code *code = NULL;
        Atom *syntax = NULL;
        if (saved && (g->op == MATCH_ATOMS || g->op == INSPECT_ATOMS) && g->invocation) {
            /* A clause alternative keeps its cursor. Its inputs move. */
            unsigned arity = inputs_len(g);
            if (arity > UINT32_MAX - *n)
                return false;
            WaitingGoal *entry = pl_raw(&p->scratch, sizeof(*entry));
            *entry = (WaitingGoal){w->goals, NULL, g->op, g->conditional, NULL, g->cut, NULL, *n,
                                   *g->invocation, arity, NULL};
            pl_remember(p, seen, g, w->goals = entry);
            *n += arity;
            continue;
        }
        if (g->op == ENTER_ATOMS || g->op == ARITHMETIC || pl_branch(g->op)) {
            code = g->compiled.code;
            if (!code) {
                syntax = g->compiled.syntax;
                if (!syntax || atom_has_vars(syntax) || *n == UINT32_MAX)
                    return false;
            } else {
                PlFrame *source = g->compiled.frame;
                f = pl_lookup(table, source);
                if (!f) {
                    if (source->pending || source->count > UINT32_MAX - *n)
                        return false;
                    for (uint32_t i = 0; i < source->count; i++)
                        if (!source->slots[i])
                            return false;
                    f = pl_raw(&p->scratch, sizeof(*f));
                    *f = (WaitingFrame){w->frames, source, NULL, *n, source->count};
                    pl_remember(p, table, source, f);
                    w->frames = f;
                    *n += source->count;
                }
            }
        } else if (g->op != CUT && g->op != FAIL && g->op != SUCCEED && g->op != COMMIT &&
                   g->op != PRUNE_ELSE && g->op != REJECT)
            return false;
        WaitingGoal *entry = pl_raw(&p->scratch, sizeof(*entry));
        *entry = (WaitingGoal){w->goals, f, g->op, g->conditional, code, g->cut, syntax,
                               syntax ? (*n)++ : 0};
        pl_remember(p, seen, g, w->goals = entry);
    }
    return true;
}
static Goal *move_goals(Pl *p, Waiting *w, Atom *roots) {
    Scan *s = p->run.scan;
    for (WaitingFrame *f = w->frames; f; f = f->next) {
        size_t bytes = f->count * sizeof(Atom *);
        f->moved = pl_raw(&s->terms, sizeof(PlFrame) + bytes);
        *f->moved = (PlFrame){.parent = s->frames, .count = f->count};
        memcpy(f->moved->slots, roots->expr.elems + f->index, bytes);
        s->frames = f->moved;
    }
    Goal *rest = w->join ? w->join->moved : NULL;
    for (WaitingGoal *g = w->goals; g; g = g->previous) {
        rest = g->moved = pl_goal(p, g->op, NULL, rest, NULL, g->cut);
        rest->conditional = g->conditional;
        if (g->frame) {
            rest->compiled.code = g->code;
            rest->compiled.frame = g->frame->moved;
        } else if (g->op == MATCH_ATOMS || g->op == INSPECT_ATOMS) {
            rest->invocation = pl_raw(p->heap, sizeof(Invocation));
            *rest->invocation = (Invocation){roots->expr.elems + g->index, g->call.cursor};
        } else if (g->index) {
            rest->compiled.code = NULL;
            rest->compiled.syntax = roots->expr.elems[g->index];
            rest->compiled.imported = NULL;
        }
    }
    return rest;
}

/* A retry reaches its variables from its saved roots through the bindings
 * at its mark and reads each back as it was then (Necessity). It reaches
 * one bound since its mark exactly when following the current bindings
 * does: on any path the first such variable is reached either way
 * (retry_reaches_logged_iff). Reached oldest first, each variable counts
 * for the oldest alternative that reaches it, and a record made between
 * two marks is read back by every retry saved before it. */
typedef struct {
    CettaVarMap reached;
    size_t prefix;
} RetrySupport;

static bool unread(void *ctx, VarId id) {
    RetrySupport *r = ctx;
    return cetta_var_map_position(&r->reached, id) >= r->prefix;
}
/* A clause tried again reads the outputs its call was given, which an earlier
 * clause has often bound. Under several alternatives that often decides at
 * the newest one, before any walk of the stack. */
static bool clause_reads_since(Scan *s, const Saved *a) {
    const Goal *g = a->restore.next;
    if (!g || (g->op != MATCH_ATOMS && g->op != INSPECT_ATOMS) || !g->invocation)
        return false;
    BindingsBuilder *bb = search_context_builder(&s->search);
    RetrySupport r = {.prefix = SIZE_MAX};
    bool ok = cetta_unify_support(&r.reached, &bb->current, NULL, g->invocation->inputs,
                                  inputs_len(g)) &&
              bindings_builder_visit_bound_since(bb, a->writes, unread, &r);
    cetta_var_map_free(&r.reached);
    return !ok;
}
static bool retry_reads_since(Pl *p, Scan *s, Waiting *w, size_t live) {
    BindingsBuilder *bb = search_context_builder(&s->search);
    BindingsBuilderWriteMark now = bindings_builder_write_mark(bb), next = now;
    while (live && alternative(p, live - 1)->writes.entries == now.entries &&
           alternative(p, live - 1)->writes.frame_writes == now.frame_writes)
        live--;
    if (!live)
        return false;
    RetrySupport r = {0};
    size_t *prefix = pl_raw(&p->scratch, live * sizeof(*prefix));
    Atom *roots[] = {s->projection, s->goal};
    bool ok = cetta_unify_support(&r.reached, &bb->current, NULL, roots, 2);
    for (size_t i = 0; ok && i < live; i++) {
        for (WaitingFrame *f = w[i].frames; ok && f; f = f->next)
            ok = cetta_unify_support(&r.reached, &bb->current, NULL, f->source->slots, f->count);
        for (WaitingGoal *g = w[i].goals; ok && g; g = g->previous)
            ok = cetta_unify_support(&r.reached, &bb->current, NULL, g->call.inputs, g->arity);
        prefix[i] = r.reached.len;
    }
    while (ok && live) {
        BindingsBuilderWriteMark mark = alternative(p, --live)->writes;
        r.prefix = prefix[live];
        ok = bindings_builder_visit_bound_between(bb, mark, next, unread, &r);
        next = mark;
    }
    cetta_var_map_free(&r.reached);
    return !ok;
}

/* Under live alternatives, all saved by this search, the goals and frames
 * of each are roots beside the continuation's (Retention). No retry reaches
 * a variable bound since its own mark, or the collection declines, so on
 * everything each retry reads the current bindings equal those at its mark:
 * substituting them into every root and dropping every record keeps every
 * view (copy_keeps_views; Necessity, rollback_unchanged_iff). A retry resets
 * the heap and this search's terms to its marks. The alternatives move
 * oldest first, each saved again after what it reaches, so each new mark
 * lies above what its retry reaches and below everything allocated after
 * it, and the marks keep their order: retries in sequence keep their views
 * (run_keeps_views, Stacked), and a later collection saves the whole stack
 * again. The continuation's own frames move last, above every mark, until
 * the next collection; what it allocates afterwards, a retry releases
 * (Bounded retention). The copy keeps each clause store any side borrows;
 * each mark keeps its epoch, so a retry frees only newer stores. */
static bool reclaim(Pl *p, Atom **call, Goal **rest) {
    Scan *s = p->run.scan;
    size_t live = p->run.depth, n = 2;
    ArenaMark mark = arena_mark(&p->scratch);
    PlMap table = {0}, seen = {0};
    Waiting *w = pl_alloc(&p->scratch, (live + 1) * sizeof(*w));
    uint64_t epoch = p->borrowed_epoch;
    if (s->equations || (live > 1 && clause_reads_since(s, alternative(p, live - 1))))
        goto defer;
    for (size_t i = 0; i <= live; i++)
        if ((i < live && alternative(p, i)->equations) ||
            !wait_goals(p, &table, &seen, i < live ? alternative(p, i)->restore.next : *rest,
                        i < live, &w[i], &n))
            goto defer;
    if (retry_reads_since(p, s, w, live))
        goto defer;
    Atom *roots = atom_expr_builder_begin(&s->terms, n);
    if (!roots)
        pl_exhausted();
    roots->expr.elems[0] = atom_symbol_id(&s->terms, s->constructors.cell);
    roots->expr.elems[1] = *call ? *call : roots->expr.elems[0];
    for (size_t i = 0; i <= live; i++) {
        for (WaitingGoal *g = w[i].goals; g; g = g->previous)
            if (g->syntax)
                roots->expr.elems[g->index] = g->syntax;
            else if (g->arity)
                memcpy(roots->expr.elems + g->index, g->call.inputs, g->arity * sizeof(Atom *));
        for (WaitingFrame *f = w[i].frames; f; f = f->next)
            memcpy(roots->expr.elems + f->index, f->source->slots, f->count * sizeof(Atom *));
    }
    if (!roots->expr.elems[0] || !(roots = atom_expr_builder_finish(&s->terms, roots)))
        pl_exhausted();
    /* A cursor raises the borrowed epoch and a retry restores its mark's, so
     * no live mark has a later one. */
    assert(!live || p->run.choices[live - 1].mark.epoch <= epoch);
    if (!(roots = evacuate(p, roots, epoch, live)))
        goto defer;
    p->run.depth = 0;
    for (size_t i = 0; i < live; i++) {
        Goal *resume = move_goals(p, &w[i], roots);
        p->borrowed_epoch = p->run.choices[i].mark.epoch;
        size_t assignments = p->run.choices[i].mark.assignments;
        pl_choice(p, resume);
        p->run.choices[i].mark.assignments = assignments;
    }
    p->borrowed_epoch = epoch;
    *rest = move_goals(p, &w[live], roots);
    *call = roots->expr.elems[1];
    arena_reset(&p->scratch, mark);
    p->collect_after = cetta_gc_budget_add(
        p->collect_after, cetta_gc_budget_add(p->heap->live_bytes,
            cetta_gc_budget_add(p->run.scan->terms.live_bytes, p->run.scan->retained)));
    return true;
defer:
    arena_reset(&p->scratch, mark);
    return false;
}
static Goal *reclaim_call(Pl *p, Pred *pred, Atom *call, Goal *rest) {
    if (!rest && !p->run.depth) {
        call = evacuate(p, call, 0, 0);
        return call ? pl_invoke_clauses(p, pred, call, NULL) : NULL;
    }
    return reclaim(p, &call, &rest) ? pl_invoke_clauses(p, pred, call, rest) : NULL;
}
/* Every live choice was saved by this search, and no handler, collection,
 * snapshot, cleanup or delay is active that a collection would have to move. */
static bool alternatives(Pl *p) {
    if (p->run.collecting || p->run.snapshot || p->run.cleanup || p->run.finishing ||
        p->run.delays.service)
        return false;
    for (size_t i = 0; i < p->run.depth; i++)
        if (!p->run.choices[i].resume || p->run.choices[i].resume->op != RESTORE_ATOMS)
            return false;
    return true;
}

static bool named_pair(Atom *a, Name name) {
    return a->kind == ATOM_EXPR && a->expr.len == 3 && atom_is_symbol(a->expr.elems[0], name);
}
/* Validate all qualifier positions, keeping the innermost context.
 * The application and its operands still belong to the caller's frame. */
static Atom *plain_call(Pl *p, Atom *value, Atom **module) {
    for (unsigned i = 0; named_pair(value, ":"); ++i) {
        Atom *m = (Atom *)pl_scan_resolve(p, value->expr.elems[1]);
        if (m->kind != ATOM_SYMBOL || i == 1024)
            return NULL;
        *module = m;
        value = (Atom *)pl_scan_resolve(p, value->expr.elems[2]);
    }
    return value;
}
static Atom *control_atom(Pl *p, const char *name, Atom *first, Atom *second);
/* Prepare the target once, in the binding state at call entry.
 * Its predicate cursor opens on the following transition. */
static Atom *callable(Pl *p, Atom *value, Atom *const *extra, unsigned n) {
    Scan *s = p->run.scan;
    if (value->kind == ATOM_VAR)
        value = (Atom *)pl_scan_resolve(p, value);
    Atom *module = NULL;
    if (n && pl_swi(p) && !(value = plain_call(p, value, &module)))
        return NULL;
    if (value->kind != ATOM_SYMBOL && (value->kind != ATOM_EXPR || indirect(value, NULL)))
        return NULL;
    if (n) {
        bool symbol = value->kind == ATOM_SYMBOL;
        size_t used = symbol ? 1 : value->expr.len;
        if (used + n > PL_MAX_ARITY + 1)
            return NULL;
        Atom *call = atom_expr_builder_begin(&s->terms, used + n);
        if (!call)
            pl_exhausted();
        if (symbol)
            call->expr.elems[0] = value;
        else
            memcpy(call->expr.elems, value->expr.elems, used * sizeof(Atom *));
        memcpy(call->expr.elems + used, extra, n * sizeof(Atom *));
        value = atom_expr_builder_finish(&s->terms, call);
        if (!value)
            pl_exhausted();
        if (pl_swi(p) && named_pair(value, ":"))
            return NULL;
        if (module)
            return control_atom(p, ":", module, value);
    }
    return pl_branch(syntax_opcode(p, value)) ? control_tree(p, value, true) : value;
}
static Goal *meta_target(Pl *p, Op op, Atom *value, Atom *const *extra, unsigned n, Goal *rest,
                         size_t cut) {
    value = callable(p, value, extra, n);
    if (!value)
        return NULL;
    Goal *ready = pl_goal(p, op, NULL, rest, p->run.step_handler, cut);
    ready->target = pl_syntax_goal(p, value, NULL, 0);
    return ready;
}
static Atom *control_atom(Pl *p, const char *name, Atom *first, Atom *second) {
    Arena *pool = &p->run.scan->terms;
    SymbolId id = symbol_try_intern_cstr(p->symbols, name);
    Atom *head = id ? atom_symbol_canonical(id) : NULL;
    Atom *value = !head || !first ? head
                  : second        ? atom_expr3(pool, head, first, second)
                                  : atom_expr2(pool, head, first);
    if (!value)
        pl_exhausted();
    return value;
}
/* A named nonterminal is a closure with two extra arguments. Check
 * the list boundaries, leaving an open tail unexamined. Other grammar
 * bodies still require the DCG expander. */
static Goal *grammar_target(Pl *p, Goal *g, unsigned arity, Atom *const *args) {
    Atom *module = NULL;
    Atom *rule = plain_call(p, (Atom *)pl_scan_resolve(p, args[0]), &module);
    if (!rule || (rule->kind != ATOM_SYMBOL && (rule->kind != ATOM_EXPR || indirect(rule, NULL))))
        return NULL;
    bool atom = rule->kind == ATOM_SYMBOL;
    SymbolId id = atom_head_symbol_id(rule);
    if (id == SYMBOL_ID_NONE)
        return NULL;
    if (!pl_nonterminal(p, pl_symbol_spelling(p, id), atom ? 0 : rule->expr.len - 1))
        return NULL;
    Atom *bounds[] = {args[1], arity == 3 ? args[2] : cetta_term_nil(&p->run.scan->terms, p->lists)};
    if (!bounds[1])
        pl_exhausted();
    for (unsigned i = 0; i < 2; ++i) {
        const Atom *a = pl_scan_resolve(p, bounds[i]);
        if (a->kind != ATOM_VAR && !cetta_term_is_nil(a, p->lists) &&
            !(a->kind == ATOM_EXPR && a->expr.len == 3 && atom_head_symbol_id(a) == p->lists.cell))
            return NULL;
    }
    return meta_target(p, META, args[0], bounds, 2, g->next, g->cut);
}
/* A meta-call fixes its target when it runs. once/1 gives the call its
 * own cut barrier, then commits exactly the alternatives that the call
 * created, keeping older choices. This is the cell implementation's
 * instruction sequence, so cleanups inside the call finish on commit. */
static Goal *control_target(Pl *p, Goal *g, Name name, unsigned arity, Atom *const *args) {
    if (first_success(name, arity)) {
        Goal *commit = pl_goal(p, COMMIT, NULL, g->next, p->run.step_handler, p->run.depth);
        Goal *ready = meta_target(p, META, args[0], NULL, 0, commit, g->cut);
        if (ready)
            PL_OBSERVE(p, PL_SEEN_FIRST_COMMIT);
        return ready;
    }
    if (swi_control(p, name, arity)) {
        if (pl_phrase_call(name, arity))
            return grammar_target(p, g, arity, args);
        if (!strcmp(name, "ignore")) {
            Atom *yes = control_atom(p, "true", NULL, NULL);
            Atom *test = control_atom(p, "->", control_atom(p, "call", args[0], NULL), yes);
            return meta_target(p, META, control_atom(p, ";", test, yes), NULL, 0, g->next,
                               g->cut);
        }
        Atom *goal = args[0];
        if (arity == 2)
            goal = control_atom(p, ",", control_atom(p, "call", args[0], NULL),
                                control_atom(p, "\\+", control_atom(p, "call", args[1], NULL),
                                             NULL));
        return meta_target(p, NEGATE, goal, NULL, 0, g->next, g->cut);
    }
    Op op = pl_control_opcode(p, name, arity) == NEGATE ? NEGATE : META;
    return meta_target(p, op, args[0], args + 1, arity - 1, g->next, g->cut);
}

/* The leftmost call in a straight-line prefix can supply its fresh
 * outputs directly. Until that call no goal or choice can observe
 * the local slots. A later use, repeated output or branch needs the
 * ordinary activation instead. */
static bool starts_locals(Code *code, uint32_t given, uint32_t count) {
    while (code->op == BOTH)
        code = code->left;
    if (code->op != CALL || pl_arity(code->term) > PL_INPUT_LIMIT)
        return false;
    uint32_t next = given;
    for (unsigned i = 0; i < pl_arity(code->term); i++) {
        Term *arg = raw_arg(code->term, i);
        if (pl_tag(arg) != VARIABLE)
            return false;
        uint32_t v = pl_variable_id(arg);
        if (v >= given && v != next++)
            return false;
    }
    return next == count;
}
static void fresh_range(Scan *s, PlFrame *f, uint32_t start, uint32_t end) {
    if (start >= end)
        return;
    s->issued += end - start;
    if (cetta_frame_identity_is_none(s->locals) && !cetta_frame_identity_acquire(&s->locals))
        pl_exhausted();
    for (uint32_t i = start; i < end; ++i) {
        uint32_t slot;
        if (!cetta_frame_identity_new_slot(s->locals, 0, &slot))
            pl_exhausted();
        VarId id = var_epoch_id(var_id_from_base(slot), s->locals);
        f->slots[i] = atom_var_with_literal(&s->terms, "_", id);
        if (!f->slots[i])
            pl_exhausted();
    }
}
void pl_fresh_slots(Scan *s, PlFrame *f, uint32_t start) {
    fresh_range(s, f, start, f->count);
}
/* The reader numbers its slots from one in a fresh frame. Present the
 * complete schema before saving the first choice, so a retry restores
 * values within the same frame and never rebuilds its presentation. */
static void register_slots(Pl *p, Scan *s, PlFrame *f) {
    if (bindings_frame_schema_len(p->reader_schema) != f->count) {
        ArenaMark mark = arena_mark(&p->scratch);
        VarId *ids = pl_raw(&p->scratch, (size_t)f->count * sizeof(*ids));
        for (uint32_t i = 0; i < f->count; i++)
            ids[i] = var_id_from_base((uint64_t)i + 1);
        BindingsFrameSchema *next = bindings_frame_schema_new_presented(ids, f->slots, f->count);
        arena_reset(&p->scratch, mark);
        if (!next)
            pl_exhausted();
        bindings_frame_schema_release(p->reader_schema);
        p->reader_schema = next;
    }
    if (!bindings_builder_register_complete_frame_schema(search_context_builder(&s->search),
                                                         p->reader_schema,
                                                         var_epoch_suffix(f->slots[0]->var_id)))
        pl_exhausted();
}
/* A goal without reader names, such as a directive or a copied
 * initializer, numbers its variables in first-occurrence order, the
 * order in which a reader lists them, under hidden names. The graph
 * walk keeps repeated, anonymous and aliased variables and cycles. */
static void hidden_inventory(Pl *p, Term *goal) {
    size_t n;
    Term **vars = pl_vars(p, goal, NULL, &n);
    Vars inventory = {0};
    for (size_t i = 0; i < n; i++)
        PUSH_TEMP(inventory.items, inventory.len, inventory.cap, ((Variable){"_", vars[i], 1}));
    pl_drop(vars);
    pl_keep(inventory.items);
    pl_drop(p->run.vars.items);
    p->run.vars = inventory;
}
/* The reader has already inventoried its variables in lexical order,
 * unless hidden asks for an inventory of the goal itself. Give them one
 * activation and build the call directly in its arena. A structured
 * client supplies its projection in the same variable context. With
 * first set, the machine commits when the goal first succeeds. */
bool pl_open_parsed(Pl *p, Term *query, Term *projection, bool first, bool hidden) {
    PL_OBSERVE(p, PL_SEEN_ATTEMPT);
    if (g_symbols != p->symbols || pl_tag(query) != FUNCTOR) {
        PL_OBSERVE_DECLINE(p, PL_DECLINE_DOMAIN, query);
        return false;
    }
    Pred *pred;
    Op op;
    if (!admit(p, pl_name(query), pl_arity(query), &pred, &op)) {
        PL_OBSERVE_DECLINE(p, PL_DECLINE_UNKNOWN, query);
        return false;
    }
    if (op == ENTER_ATOMS && pl_branch(pl_control_opcode(p, pl_name(query), pl_arity(query)))) {
        /* Validate the unchosen arms too. Keep exceptions pending for
         * next() on the same boundary as any other query. */
        query = pl_goal_term(p, query);
        if (!query) {
            PL_OBSERVE_DECLINE(p, PL_DECLINE_CONTROL, NULL);
            Term *error = p->error;
            pl_prepare(p);
            p->error = error;
            return true;
        }
    }
    if (pl_swi(p)) {
        bool mutable = pl_mutable_query(p, query);
        PL_OBSERVE_MUTABLE(p, query, mutable);
        if (mutable) {
            PL_OBSERVE_DECLINE(p, PL_DECLINE_MUTABLE, query);
            return false;
        }
    }
    if (hidden)
        hidden_inventory(p, projection ? projection : query);
    Scan *s = begin_activation(p, pred, op);
    size_t n = p->run.vars.len;
    if (n > UINT32_MAX || n > (SIZE_MAX - sizeof(PlFrame)) / sizeof(Atom *))
        pl_exhausted();
    PlFrame *frame = pl_raw(&s->terms, sizeof(*frame) + n * sizeof(Atom *));
    *frame = (PlFrame){.count = n};
    if (n) {
        pl_fresh_slots(s, frame, 0);
        close_locals(s);
    }
    bool direct = !projection && n == 1 && pred && !pred->rules;
    if (pred && pred->arity) {
        s->roots = s->frames = frame;
        s->inputs = pl_raw(&s->terms, (size_t)pred->arity * sizeof(*s->inputs));
        for (unsigned i = 0; i < pred->arity; i++) {
            s->inputs[i] = pl_reader_atom(p, &s->terms, raw_arg(query, i), frame);
            if (s->inputs[i]->kind == ATOM_EXPR)
                direct = false;
        }
    } else
        s->goal = pl_reader_atom(p, &s->terms, query, frame);
    /* A flat fact can return its only slot without a write. If a
     * later edit introduces a rule, the builder admits the frame on
     * demand as for any other fresh activation. */
    if (n && !direct)
        register_slots(p, s, frame);
    if (projection) {
        s->projection = pl_reader_atom(p, &s->terms, projection, frame);
        p->run.vars.len = 0;
    } else if (n == 1)
        s->projection = frame->slots[0];
    else {
        s->projection = cetta_term_nil(&s->terms, s->constructors);
        Atom *dot = n ? atom_symbol_id(&s->terms, s->constructors.cell) : NULL;
        while (n)
            s->projection = atom_expr3(&s->terms, dot, frame->slots[--n], s->projection);
    }
    if (!s->projection || (!s->goal && !s->inputs))
        pl_exhausted();
    s->base = search_context_save(&s->search);
    pl_prepare(p);
    p->run.first = first;
    p->run.named = !hidden;
    PL_OBSERVE(p, PL_SEEN_ADMITTED);
    return true;
}

/* Only this first call can fill the fresh slots. All earlier choices
 * predate the frame, and retry undoes all uses of its outputs. Keep the
 * cursor at its original generation and the known inputs unchanged.
 * A MATCH_ATOMS goal carrying a template in term points to the
 * invocation at the start of this record. */
typedef struct {
    Invocation invocation;
    PlFrame *frame;
    uint32_t given;
    Atom *args[];
} FirstCall;

static bool supply_locals(Pl *p, Clause *c, Term *call, PlFrame *f, Atom *const *args) {
    Atom *head = pl_clause_head(p, c, &p->run.scan->terms);
    if (!head)
        pl_exhausted();
    for (unsigned i = 0; i < pl_arity(call); i++) {
        Atom *image = head->expr.elems[i + 1];
        if (!args[i])
            f->slots[pl_variable_id(raw_arg(call, i))] = image;
        else if (!p->run.scan->equal(args[i], image))
            return false;
    }
    return true;
}
static int first_inputs(Pl *p, Pred *pred, Goal *g, PlFrame *f, uint32_t given) {
    Term *call = g->compiled.code->term;
    Atom *args[PL_INPUT_LIMIT];
    for (uint32_t i = 0; i < pred->arity; i++) {
        uint32_t v = pl_variable_id(raw_arg(call, i));
        Atom *a = v < given ? f->slots[v] : NULL;
        if (a && a->kind == ATOM_VAR)
            a = (Atom *)pl_scan_resolve(p, a);
        if (a && a->kind != ATOM_SYMBOL &&
            (a->kind != ATOM_GROUNDED ||
             (a->ground.gkind != GV_INT && a->ground.gkind != GV_FLOAT)))
            return -1;
        args[i] = a;
    }
    Cursor cur;
    pl_atom_inputs(p, pred, args, &cur);
    Clause *c = pl_take(&cur);
    if (!c)
        return 0;
    if (c->slots || c->code != &p->fact)
        return -1;
    PL_OBSERVE(p, PL_SEEN_SHARED_CLAUSE);
    if (cur.exact || cur.wild) {
        size_t bytes = pred->arity * sizeof(Atom *);
        FirstCall *r = pl_raw(p->heap, sizeof(*r) + bytes);
        r->invocation = (Invocation){r->args, cur};
        r->frame = f;
        r->given = given;
        memcpy(r->args, args, bytes);
        Goal *retry = call_goal(p, &r->invocation, g->next, p->run.depth);
        retry->term = call;
        pl_choice(p, retry);
    }
    return supply_locals(p, c, call, f, args);
}

static void body_slots(Scan *s, Clause *c, PlFrame *frame) {
    frame->count = c->slots;
    size_t given = c->head_slots, n = c->slots;
    if (n > given) {
        if (c->computed_from < n) {
            fresh_range(s, frame, given, c->computed_from);
            memset(frame->slots + c->computed_from, 0,
                   (c->computed_to - c->computed_from) * sizeof(*frame->slots));
            if (c->computed_to < n)
                pl_fresh_slots(s, frame, c->computed_to);
            if (c->after_command)
                frame->pending = n - given;
        } else if (starts_locals(c->code, given, n))
            frame->pending = n - given;
        else
            pl_fresh_slots(s, frame, given);
    }
}
static Goal *open_body(Pl *p, Scan *s, Clause *c, Atom *const *inputs, Goal *rest, size_t cut) {
    if (c->code == &p->fact)
        return rest;
    size_t n = c->slots;
    PlFrame *frame = pl_raw(&s->terms, sizeof(*frame) + n * sizeof(Atom *));
    *frame = (PlFrame){.parent = s->frames, .inherited = c->head_slots};
    s->frames = frame;
    if (c->head_slots)
        memcpy(frame->slots, inputs, c->head_slots * sizeof(Atom *));
    body_slots(s, c, frame);
    return pl_shared_code(p, c->code, frame, rest, cut);
}
static bool enter_rule(Pl *, Scan *, Goal *, Clause *, Atom *const *);
/* Crossing into a cell primitive after every return must not copy
 * the entire history of a loop. A tail call with closed inputs and
 * only the unbound projection in common has no other live variables.
 * Older choices keep their own chains and restore them on retry. */
static void trim_history(Pl *p, Scan *s, Atom **args, unsigned count) {
    Atom *out = s->projection;
    if (s->equations ||
        (atom_has_vars(out) && (out->kind != ATOM_VAR || pl_scan_resolve(p, out) != out)))
        return;
    for (unsigned i = 0; i < count; i++) {
        Atom *a = args[i];
        if (a == out || !atom_has_vars(a))
            continue;
        if (a->kind != ATOM_VAR)
            return;
        Atom *v = (Atom *)pl_scan_resolve(p, a);
        if (atom_has_vars(v))
            return;
        args[i] = v;
    }
    forget_order(s);
    s->frames = s->roots;
}

/* A caller waits at most once on the current result. The first
 * unfinished register in each frame starts the ordinary fresh suffix.
 * Reconnect the child's result to its caller before a choice or a move. */
static void expose_locals(Pl *p, Goal *g) {
    Scan *s = p->run.scan;
    Atom **waiting = NULL;
    uint32_t needed = 0;
    for (;;) {
        PlFrame *f = g->compiled.frame;
        assert(f->delivery);
        uint32_t i = f->inherited;
        while (i < f->count && f->slots[i])
            ++i;
        pl_fresh_slots(s, f, i);
        if (waiting) {
            assert(i == needed && needed < f->count);
            *waiting = f->slots[needed];
        }
        uint32_t link = f->delivery;
        f->delivery = 0;
        if (link == 1)
            break;
        needed = link - 2;
        waiting = &f->slots[f->inherited - 1];
        g = g->next;
        /* A non-tail call still has a suffix in the same frame. */
        if (g->compiled.frame == f)
            g = g->next;
    }
}

/* A finished instruction has no retry of its own. Its status lives
 * through this step only. Its continuation can still be shared. */
static Goal *completed(Goal *outcome, Goal *g, bool ok) {
    *outcome = (Goal){.op = ok ? SUCCEED : FAIL, .next = g->next, .handler = g->handler};
    return outcome;
}

/* An invocation borrows its inputs only while trying a unique row.
 * A retry keeps its argument vector under the cursor's checkpoint. */
static void frame_inputs(Pl *p, PlFrame *frame, Term *term, Atom **args) {
    for (unsigned i = 0; i < pl_arity(term); i++) {
        Term *a = raw_arg(term, i);
        args[i] = pl_tag(a) == VARIABLE ? frame->slots[pl_variable_id(a)]
                                        : pl_frame_atom(p, &p->run.scan->terms, a, frame);
    }
}
static Goal *frame_call(Pl *p, Pred *pred, Goal *g, Term *term, Goal *outcome) {
    Scan *s = p->run.scan;
    uint32_t n = pred->arity;
    Atom *local[PL_INPUT_LIMIT];
    Atom **args = n <= PL_INPUT_LIMIT ? local : pl_raw(&s->terms, (size_t)n * sizeof(*args));
    frame_inputs(p, g->compiled.frame, term, args);
    if (pred->all.first && pred->all.first->clause->integer_rule) {
        PlFrame *f = g->compiled.frame;
        uint32_t link = 1;
        if (f->delivery) {
            uint32_t dest = pl_variable_id(raw_arg(term, n - 1));
            link = dest == n - 1 ? f->delivery : dest + 2;
        }
        Goal *selected = integer_call(p, pred, args, g->next, link);
        if (selected)
            return selected;
        if (f->delivery) {
            expose_locals(p, g);
            args[n - 1] = f->slots[pl_variable_id(raw_arg(term, n - 1))];
        }
    }
    if (s->crossed && !g->next && !g->handler)
        trim_history(p, s, args, n);
    Cursor cur;
    pl_atom_inputs(p, pred, args, &cur);
    Link *one = cur.exact ? cur.exact : cur.wild;
    if (!one)
        return completed(outcome, g, false);
    /* A sole posting cannot yield a retry. A projected ground row
     * can retain the argument vector until capture, even on its last
     * answer. Keep that vector in the arena. */
    if (!one->next && !(cur.exact && cur.wild) && !one->clause->child &&
        !one->clause->tested_argument && (one->clause->slots || !g->next)) {
        Clause *c = pl_take(&cur);
        if (!c)
            return completed(outcome, g, false);
        /* Only the callee's continuation can escape. An earlier
         * alternative may still own the suspended caller g. */
        PL_OBSERVE(p, PL_SEEN_SHARED_CLAUSE);
        *outcome = (Goal){.next = g->next, .cut = p->run.depth, .handler = g->handler};
        p->run.todo = g->next;
        outcome->op = enter_rule(p, s, outcome, c, args) ? SUCCEED : FAIL;
        outcome->next = p->run.todo;
        return outcome;
    }
    if (args == local) {
        args = n ? pl_raw(&s->terms, (size_t)n * sizeof(*args)) : NULL;
        if (n)
            memcpy(args, local, (size_t)n * sizeof(*args));
    }
    return selected_inputs(p, args, cur, g->next);
}

static Goal *transfer(Pl *p, Goal *g) {
    Scan *s = p->run.scan;
    s->crossed = true;
    s->paused_epoch = p->borrowed_epoch;
    pl_import_frames(p, s->goal, s->projection, s->frames);
    Goal *next = pl_cell_goals(p, g);
    /* Both an older alternative and an active handler can return
     * to the shared frame. Keep the scan until both are out of scope. */
    if (!p->run.depth && !g->handler) {
        p->run.projection = p->run.vars.len ? NULL : arg(deref(p->run.projection), 0);
        pl_close_scan(p);
    }
    return next;
}
static Goal *materialize_goals(Pl *p, Goal *g, PlTransfer why) {
    PL_OBSERVE_TRANSFER(p, why, g);
    return transfer(p, g);
}

/* Only leading existential qualifiers belong to the collector.
 * Resolve the control spine at entry, leaving data in its original
 * frame. An invalid goal still goes through the normal error path. */
static Goal *collection_goal(Pl *p, Goal *g, Name name, Atom *const *args) {
    Atom *hidden = NULL, *value = args[1];
    if (strcmp(name, "findall")) {
        hidden = args[0];
        Atom *dot = NULL;
        for (;;) {
            if (value->kind == ATOM_VAR)
                value = (Atom *)pl_scan_resolve(p, value);
            if (value->kind != ATOM_EXPR || value->expr.len != 3 ||
                !atom_is_symbol(value->expr.elems[0], "^"))
                break;
            if (!dot)
                dot = atom_symbol_id(&p->run.scan->terms, p->lists.cell);
            if (!dot ||
                !(hidden = atom_expr3(&p->run.scan->terms, dot, value->expr.elems[1], hidden)))
                pl_exhausted();
            value = value->expr.elems[2];
        }
    }
    Atom *generator = callable(p, value, NULL, 0);
    if (!generator)
        return NULL;
    return pl_collect_shared(p, g, name, args[0], generator, args[2], hidden);
}

/* For a conjunction with a known cell primitive, transfer its producer
 * and suffix together before opening the producer. This preserves the
 * collection checkpoint and avoids importing a frame for every proof. */
static bool cell_suffix(Pl *p, Goal *next) {
    if (!next || next->op != ENTER_ATOMS || next->compiled.code)
        return false;
    Atom *goal = next->compiled.syntax;
    if (goal->kind != ATOM_EXPR)
        return false;
    SymbolId id = atom_symbol_current_id(goal->expr.elems[0]);
    Name name = symbol_bytes(p->symbols, id);
    if (strlen(name) != symbol_len(p->symbols, id))
        return false;
    unsigned arity = goal->expr.len - 1;
    Pred *pred;
    Op op;
    return !admit(p, name, arity, &pred, &op) && pl_known(name, arity);
}

static Goal *exception_goal(Pl *p, Goal *g, Op op) {
    Goal *ready = pl_goal(p, op, NULL, g->next, g->handler, g->cut);
    ready->compiled = g->compiled;
    return ready;
}

/* A result cursor keeps its inputs for the lifetime of the choice.
 * The variables it supplies belong to the caller. */
static Goal *inspect_goal(Pl *p, Goal *g, PlEnvironmentQuery what, Atom *call) {
    Mark before = mark(p);
    Term *t = pl_observe_term(p, NULL, pl_ordered_image(p, call));
    p->context = pl_name(t);
    p->context_arity = pl_arity(t);
    if (what == PL_INSPECT_NONE) {
        assert(text_slices(p, pl_name(t), pl_arity(t)));
        return pl_slice_goal(p, g, t, call->expr.elems + 1, has(t, "sub_string", 5));
    }
    Term *query = t;
    Rows rows = {0};
    bool ok = pl_environment_rows(p, what, &query, &rows);
    if (ok && rows.first) {
        Goal *ready = pl_goal(p, NEXT_ROW, NULL, g->next, g->handler, g->cut);
        ready->row = rows.first;
        ready->row_inputs = call->expr.elems + 1;
        /* current_predicate(M:Indicator) supplies the indicator alone.
         * Mirror exactly the qualifications consumed by the reader. */
        if (query != t) {
            Term *indicator = arg(query, 0);
            for (Term *x = arg(t, 0); x != indicator; x = arg(x, 1)) {
                Atom *q = (Atom *)pl_scan_resolve(p, ready->row_inputs[0]);
                q = term_graph_open_compound(&p->run.scan->terms, q, p->lists);
                if (!q)
                    pl_exhausted();
                assert(named_pair(q, ":"));
                ready->row_inputs = q->expr.elems + 2;
            }
        }
        return ready;
    }
    if (!p->error)
        pl_reset(p, before);
    return pl_goal(p, ok ? SUCCEED : FAIL, NULL, g->next, g->handler, g->cut);
}

/* A command consumes only its argument graph. Its optional output is
 * closed, so no reference to the temporary observation escapes. */
static Goal *command_goal(Pl *p, Goal *g, Atom *call, unsigned outputs) {
    Mark before = mark(p);
    /* A closed compiled command has no bindings to project and can
     * read its immutable operands in place. */
    Term *t = call ? NULL : g->compiled.code->term;
    if (t && pl_template_use(t) == PL_TEMPLATE_GROUND)
        outputs = 0;
    else {
        if (!call)
            call = pl_frame_atom(p, &p->run.scan->terms, t, g->compiled.frame);
        t = pl_observe_term(p, NULL, pl_ordered_image(p, call));
    }
    bool named = pl_swi(p) && pl_global_name(pl_name(t), pl_arity(t));
    if (named && !pl_global_by_value(p, t)) {
        pl_reset(p, before);
        return materialize_goals(p, g, PL_TRANSFER_MUTABLE);
    }
    Goal item = {.op = CALL, .term = t};
    bool found = true, ok;
    if (named && p->extension == pl_swi_builtin) {
        p->context = pl_name(t);
        p->context_arity = pl_arity(t);
        ok = pl_global_builtin(p, t, &item);
    } else
        ok = pl_builtin_call(p, &item, &found);
    assert(found || p->error);
    for (unsigned i = 0; ok && outputs; ++i, outputs >>= 1) {
        if (!(outputs & 1))
            continue;
        Atom *dest = call->expr.elems[i + 1];
        if (atom_has_vars(dest))
            ok = pl_match_closed(p, dest, arg(t, i));
    }
    if (p->globals)
        before.assignments = p->globals->assignments;
    if (!p->error)
        pl_reset(p, before);
    return pl_goal(p, ok ? SUCCEED : FAIL, NULL, g->next, g->handler, g->cut);
}

/* Head and body are two projections of one occurrence. Freshen them
 * together, including variables occurring only in the body. */
static bool read_occurrence(Pl *p, Clause *c, Atom *head, Atom *body, bool qualify) {
    Scan *s = p->run.scan;
    PlFrame *f = NULL;
    if (c->slots) {
        f = pl_raw(&s->terms, sizeof(*f) + (size_t)c->slots * sizeof(*f->slots));
        *f = (PlFrame){.parent = s->frames, .count = c->slots};
        pl_fresh_slots(s, f, 0);
        s->frames = f;
    }
    Atom *value = f ? pl_frame_atom(p, &s->terms, c->head, f) : pl_clause_head(p, c, &s->terms);
    if (!value)
        pl_exhausted();
    if (qualify) {
        Name module = c->owner->module;
        Atom *m = module ? atom_symbol_id(&s->terms, pl_name_symbol(p, module))
                         : atom_symbol(&s->terms, "user");
        value = atom_expr3(&s->terms, atom_symbol(&s->terms, ":"), m, value);
    }
    return meet(s, head, value, CETTA_CYCLE_CLOSE) &&
           (!body || meet(s, body, pl_frame_atom(p, &s->terms, c->body, f),
                          CETTA_CYCLE_CLOSE));
}

bool pl_inspect_step(Pl *p, Goal *g) {
    Invocation *read = g->invocation;
    Clause *c = pl_take(&read->cursor);
    if (!c)
        return false;
    if (read->cursor.exact || read->cursor.wild)
        pl_choice(p, g);
    Atom *pattern = read->inputs[0];
    Atom **v = pattern->expr.elems;
    if (!read_occurrence(p, c, v[1], v[2], false))
        return false;
    if (pattern->expr.len == 4)
        return meet(p->run.scan, v[3], pl_reference_atom(p, &p->run.scan->terms, c),
                    CETTA_CYCLE_CLOSE);
    if (atom_is_symbol(v[0], "retract") && c->died == UINT64_MAX) {
        /* A collection can relocate the live row while this retry
         * still reads the old arena. Only the original birth may go. */
        c = pl_live(p, c->born);
        if (c && c->died == UINT64_MAX)
            pl_retire(p, c, ++p->generation);
    }
    return true;
}

static bool retract_matches(Pl *p, Cursor cursor, Atom *head) {
    Scan *s = p->run.scan;
    PlFrame *parent = s->frames;
    CettaCycleEquation *cycles = s->equations;
    ChoicePoint saved = search_context_save(&s->search);
    Clause *c;
    while ((c = pl_take(&cursor))) {
        if (read_occurrence(p, c, head, NULL, false))
            pl_retire(p, c, ++p->generation);
        s->frames = parent;
        s->equations = cycles;
        search_context_rollback(&s->search, saved);
    }
    return true;
}

/* Fix the visible row sequence once, at entry. Retries reuse precisely
 * the same selection and rollback marks as ordinary predicate calls. */
static Goal *database_goal(Pl *p, Goal *g, Atom *call, Name name, unsigned arity) {
    if (*name == 'a' || *name == 'e')
        return command_goal(p, g, call, arity == 2 ? 2 : 0);
    Scan *s = p->run.scan;
    p->context = name;
    p->context_arity = arity;
    Goal *ready = pl_goal(p, FAIL, NULL, g->next, g->handler, g->cut);
    Atom **args = call->expr.elems + 1;
    Atom *head = (Atom *)pl_scan_resolve(p, args[0]);
    Atom *body = arity >= 2 ? args[1] : NULL;
    bool retract = !strcmp(name, "retract");
    if (arity == 3) {
        Atom *ref = (Atom *)pl_scan_resolve(p, args[2]);
        if (ref->kind != ATOM_VAR) {
            Clause *c = pl_dereference(p, pl_observe_term(p, NULL, pl_ordered_image(p, ref)));
            bool qualify = named_pair(head, ":") ||
                           (c && c->owner->module && head->kind == ATOM_VAR);
            if (c && read_occurrence(p, c, head, body, qualify))
                ready->op = SUCCEED;
            return ready;
        }
    }
    Name module = NULL;
    for (unsigned i = 0;; ++i) {
        if (retract && !body && named_pair(head, ":-")) {
            body = head->expr.elems[2];
            head = (Atom *)pl_scan_resolve(p, head->expr.elems[1]);
            continue;
        }
        if (!pl_swi(p) || !named_pair(head, ":"))
            break;
        if (i == 1024) {
            pl_error(p, "resource_error", "goal_depth", NULL);
            return ready;
        }
        const Atom *m = pl_scan_resolve(p, head->expr.elems[1]);
        if (m->kind != ATOM_SYMBOL)
            return materialize_goals(p, g, PL_TRANSFER_UNRESOLVED);
        module = pl_symbol_spelling(p, atom_symbol_current_id(m));
        if (!strcmp(module, "user"))
            module = NULL;
        head = (Atom *)pl_scan_resolve(p, head->expr.elems[2]);
    }
    if (retract && !body)
        body = atom_symbol(&s->terms, "true");
    const Atom *b = body ? pl_scan_resolve(p, body) : NULL;
    if ((head->kind != ATOM_SYMBOL && head->kind != ATOM_EXPR) ||
        (s->constructors.nil_is_term && cetta_term_is_nil(head, s->constructors)) ||
        (!retract && b && (b->kind == ATOM_GROUNDED ||
          (s->constructors.nil_is_term && cetta_term_is_nil(b, s->constructors)))))
        return materialize_goals(p, g, PL_TRANSFER_UNRESOLVED);
    unsigned n = head->kind == ATOM_SYMBOL ? 0 : head->expr.len - 1;
    Atom *symbol = head->kind == ATOM_SYMBOL ? head : head->expr.elems[0];
    Name relation = pl_symbol_spelling(p, atom_symbol_current_id(symbol));
    Pred *pred = body ? pl_clause_access(p, module, relation, n, retract)
                      : pl_writable_predicate(p, module, relation, n);
    if (!pred || (retract && !n && head != symbol))
        return ready;
    if (!n)
        head = symbol;
    if (!body) {
        pred->defined = true;
        pl_dynamic(p, pred);
    }
    Cursor cursor;
    pl_atom_inputs(p, pred, n ? head->expr.elems + 1 : NULL, &cursor);
    if (!body) {
        if (retract_matches(p, cursor, head))
            ready->op = SUCCEED;
        return ready;
    }
    Atom **request = pl_raw(&s->terms, sizeof(*request));
    Atom *parts[] = {call->expr.elems[0], head, body, arity == 3 ? args[2] : NULL};
    *request = atom_expr(&s->terms, parts, arity == 3 ? 4 : 3);
    if (!*request)
        pl_exhausted();
    ready->op = INSPECT_ATOMS;
    ready->invocation = pl_raw(p->heap, sizeof(*ready->invocation));
    *ready->invocation = (Invocation){request, cursor};
    return ready;
}

/* When the posting already decides there is at most one candidate,
 * the ordinary clause matcher can consume the input vector immediately.
 * No continuation needs to own an inspection pattern in that case. */
static Goal *frame_database(Pl *p, Goal *g, Term *t, PlFrame *f) {
    Term *row = raw_arg(t, 0);
    if (pl_arity(t) == 1 && pl_tag(row) == FUNCTOR &&
        !has(row, ":-", 2) && !has(row, ":", 2)) {
        p->context = pl_name(t);
        p->context_arity = 1;
        if (pl_assertion(p, pl_name(t), 1)) {
            Mark before = mark(p);
            Term *value = pl_observe_tuple(p, row, f);
            bool ok = value && pl_add(p, value, has(t, "asserta", 1), PL_ASSERT);
            if (!p->error)
                pl_reset(p, before);
            if (value)
                return pl_goal(p, ok ? SUCCEED : FAIL, NULL, g->next, g->handler, g->cut);
        } else if (has(t, "retract", 1) && pl_arity(row) <= PL_INPUT_LIMIT) {
            Pred *pred = pl_clause_access(p, NULL, pl_name(row), pl_arity(row), true);
            if (!pred)
                return pl_goal(p, FAIL, NULL, g->next, g->handler, g->cut);
            Atom *args[PL_INPUT_LIMIT];
            frame_inputs(p, f, row, args);
            Cursor cursor;
            pl_atom_inputs(p, pred, args, &cursor);
            Clause *c = pl_take(&cursor);
            if (!c)
                return pl_goal(p, FAIL, NULL, g->next, g->handler, g->cut);
            if (!cursor.exact && !cursor.wild) {
                bool ok = c->code == &p->fact && enter_rule(p, p->run.scan, g, c, args);
                if (ok)
                    pl_retire(p, c, ++p->generation);
                return pl_goal(p, ok ? SUCCEED : FAIL, NULL, g->next, g->handler, g->cut);
            }
        }
    }
    return database_goal(p, g, pl_frame_atom(p, &p->run.scan->terms, t, f), pl_name(t), pl_arity(t));
}

/* The writer consumes a temporary observation, never the live cells
 * of its caller. Roll back only that observation. The stream retains
 * exactly the bytes already written. Errors keep their culprit alive. */
static Goal *output_goal(Pl *p, Goal *g, Name name, unsigned arity) {
    Scan *s = p->run.scan;
    Code *code = g->compiled.code;
    Goal *ready = pl_goal(p, FAIL, NULL, g->next, g->handler, g->cut);
    Mark before = mark(p);
    ArenaMark saved = arena_mark(&s->terms);
    Term *t;
    if (code && pl_template_use(code->term) == PL_TEMPLATE_GROUND)
        t = code->term;
    else {
        Atom *call =
            code ? pl_frame_atom(p, &s->terms, code->term, g->compiled.frame) : g->compiled.syntax;
        if (atom_has_vars(call)) {
            s->crossed = s->printed = true;
            t = pl_output_term(p, s->projection, call, s->frames);
        } else
            t = pl_observe_term(p, NULL, call);
    }
    p->context = name;
    p->context_arity = arity;
    Goal temporary = {.op = CALL, .term = t};
    bool found = false;
    bool ok = pl_io(p, &temporary, &found);
    assert(found || p->error);
    arena_reset(&s->terms, saved);
    if (!p->error)
        pl_reset(p, before);
    if (ok)
        ready->op = SUCCEED;
    return ready;
}
/* A load reads another unit while this goal runs. The unit's directives
 * and initializers then run on this activation's continuation as
 * first-answer calls, as at top level, ahead of REST. The load reads a
 * temporary image of the goal, which is then rolled back. In the SWI
 * profile a loaded goal that admission would decline moves the rest of
 * the computation to cells, where the loaded goals run as once/1 calls. */
static Goal *loaded_on_cells(Pl *p, Goal *g, Term **goals, size_t n, Goal *rest) {
    PL_OBSERVE_TRANSFER(p, PL_TRANSFER_MUTABLE, g);
    rest = transfer(p, pl_goal(p, SUCCEED, NULL, rest, g->handler, g->cut));
    while (n--) {
        PL_OBSERVE(p, PL_SEEN_NESTED_CELL);
        rest = pl_goal(p, CALL, unary(p, "once", pl_copy(p, p->heap, goals[n], false)), rest,
                       g->handler, g->cut);
    }
    return rest;
}
static Goal *loaded_on_shared(Pl *p, Goal *g, Term **goals, size_t n, Goal *rest) {
    Arena *pool = &p->run.scan->terms;
    while (n--) {
        PL_OBSERVE(p, PL_SEEN_NESTED_SHARED);
        Atom *goal = pl_capture_term(p, goals[n], pool);
        if (!goal)
            pl_exhausted();
        rest = pl_syntax_goal(p, control_atom(p, "once", goal, NULL), rest, g->cut);
    }
    return rest;
}
static Goal *load_goal(Pl *p, Goal *g) {
    Scan *s = p->run.scan;
    Code *code = g->compiled.code;
    Mark before = mark(p);
    ArenaMark saved = arena_mark(&s->terms);
    Atom *call =
        code ? pl_frame_atom(p, &s->terms, code->term, g->compiled.frame) : g->compiled.syntax;
    Term *t;
    if (atom_has_vars(call)) {
        s->crossed = s->printed = true;
        t = pl_output_term(p, s->projection, call, s->frames);
    } else
        t = pl_observe_term(p, NULL, call);
    Term **goals;
    size_t n;
    ArenaMark loaded;
    bool ok = pl_begin_load(p, t, &goals, &n, &loaded);
    arena_reset(&s->terms, saved);
    bool cells = false;
    for (size_t i = 0; ok && pl_swi(p) && i < n && !cells; i++)
        cells = pl_mutable_query(p, goals[i]);
    /* Only the unit's clauses, in the database, and its goals, in the
     * saved arena, outlive the load. Nothing refers to the image of the
     * goal, so releasing it now changes no answer or effect. It only
     * returns its storage before the next rollback would. */
    if (!p->error)
        pl_reset(p, before);
    Goal *next = !ok    ? NULL
                 : cells ? loaded_on_cells(p, g, goals, n, g->next)
                         : loaded_on_shared(p, g, goals, n, g->next);
    pl_end_load(p, loaded);
    return pl_goal(p, ok ? SUCCEED : FAIL, NULL, ok ? next : g->next, p->run.step_handler, g->cut);
}
/* An unqualified call to a predicate that an autoload declaration
 * provides loads it in this activation, as in the cell machine: names of
 * builtins are never loaded. The loaded unit's goals run first, then the
 * call is tried again. */
static bool lazy(Pl *p, Name name, unsigned arity) {
    return p->autoload && !pl_reserved(p, name, arity) &&
           (!p->extension || p->extension == pl_swi_builtin);
}
static Goal *autoload_goal(Pl *p, Goal *g, Name name, unsigned arity) {
    Mark before = mark(p);
    Term **goals;
    size_t n;
    ArenaMark loaded;
    int status = pl_begin_autoload(p, name, arity, &goals, &n, &loaded);
    /* Without a declaration, or after a load that failed without an
     * error, the call reaches the unknown-procedure policy on cells. */
    if (!status || (status < 0 && !p->error)) {
        pl_end_load(p, loaded);
        return NULL;
    }
    bool cells = false;
    for (size_t i = 0; status > 0 && pl_swi(p) && i < n && !cells; i++)
        cells = pl_mutable_query(p, goals[i]);
    if (!p->error)
        pl_reset(p, before);
    Goal *next = status < 0 ? NULL
                 : cells    ? loaded_on_cells(p, g, goals, n, g)
                            : loaded_on_shared(p, g, goals, n, g);
    pl_end_load(p, loaded);
    return pl_goal(p, next ? SUCCEED : FAIL, NULL, next ? next : g->next, p->run.step_handler,
                   g->cut);
}
static Goal *table_goal(Pl *p, Pred *pred, Goal *g, Atom *call) {
    Goal *ready = pl_goal(p, TABLE_ENTER, NULL, g->next, g->handler, g->cut);
    ready->table.predicate = pred;
    ready->table.call = call;
    return ready;
}
/* A declaration selects closure arguments. The ordinary data arguments
 * retain their aliases and an explicitly qualified closure keeps its
 * own context, even when it came through a variable. */
static Atom *meta_head(Pl *p, Atom *goal, uint64_t mask, Atom *module) {
    Atom *head = NULL;
    for (unsigned i = 1; mask; ++i, mask >>= 1) {
        Atom *x = goal->expr.elems[i];
        if (!(mask & 1) || named_pair((Atom *)pl_scan_resolve(p, x), ":"))
            continue;
        if (!head) {
            head = atom_expr_builder_begin(&p->run.scan->terms, goal->expr.len);
            if (!head)
                pl_exhausted();
            memcpy(head->expr.elems, goal->expr.elems, goal->expr.len * sizeof(Atom *));
        }
        if (!module)
            module = control_atom(p, "user", NULL, NULL);
        head->expr.elems[i] = control_atom(p, ":", module, x);
    }
    if (!head)
        return goal;
    if (!(head = atom_expr_builder_finish(&p->run.scan->terms, head)))
        pl_exhausted();
    return head;
}
static Goal *enter_syntax(Pl *p, Goal *g, Atom *goal, bool pressure) {
    if (goal->kind == ATOM_VAR) {
        Goal *target = pressure ? NULL : meta_target(p, META, goal, NULL, 0, g->next, g->cut);
        return target ? target
                      : materialize_goals(p, g,
                                          pressure ? PL_TRANSFER_PRESSURE : PL_TRANSFER_UNRESOLVED);
    }
    Atom *context = NULL;
    if (pl_swi(p) && named_pair(goal, ":")) {
        goal = plain_call(p, goal, &context);
        if (!goal || (goal->kind != ATOM_SYMBOL &&
                     (goal->kind != ATOM_EXPR || indirect(goal, NULL))))
            return materialize_goals(p, g, PL_TRANSFER_UNRESOLVED);
    }
    bool symbol = goal->kind == ATOM_SYMBOL;
    SymbolId id = symbol ? atom_symbol_current_id(goal) : atom_symbol_current_id(goal->expr.elems[0]);
    unsigned arity = symbol ? 0 : goal->expr.len - 1;
    Atom **args = symbol ? NULL : goal->expr.elems + 1;
    Name name = symbol_bytes(p->symbols, id);
    if (strlen(name) != symbol_len(p->symbols, id))
        return materialize_goals(p, g, PL_TRANSFER_SPELLING);
    Name module = context && !atom_is_symbol(context, "user")
                    ? pl_symbol_spelling(p, atom_symbol_current_id(context)) : NULL;
    Pred *pred = pl_lookup_procedure(p, module, name, arity);
    PlTransfer why = PL_TRANSFER_UNSUPPORTED;
    if (pred && pred->defined) {
        if (pred->meta_arguments)
            goal = meta_head(p, goal, pred->meta_arguments, context);
        if (pred->tabled)
            return table_goal(p, pred, g, goal);
        if (p->run.collecting && cell_suffix(p, g->next))
            return materialize_goals(p, g, PL_TRANSFER_SUFFIX);
        if (!pressure)
            return pl_invoke_clauses(p, pred, goal, g->next);
        why = PL_TRANSFER_PRESSURE;
        if ((!p->run.depth || alternatives(p)) && !g->handler) {
            Goal *next = reclaim_call(p, pred, goal, g->next);
            if (next)
                return next;
        }
    } else {
        Op op = arity == 2 ? pl_binary_opcode(name) : CALL;
        /* Module-sensitive built-ins and autoloading must keep the
         * original qualified call until they have resolved the target. */
        if (context && pl_phrase_call(name, arity)) {
            goal = meta_head(p, goal, 1, context);
            args = goal->expr.elems + 1;
            context = NULL;
        }
        if (context && !direct_term(p, name, arity, op) && !pl_concatenates(name, arity))
            return materialize_goals(p, g, why);
        if (pl_concatenates(name, arity))
            return pl_concat_goal(p, g, args);
        if (direct_term(p, name, arity, op)) {
            bool ok = pl_apply_term(p, name, arity, op, args);
            /* A closed, pure test immediately before capture is the same
             * on every retry of the producer. Remember success only after
             * running it. The instruction still costs its own step. */
            if (ok && g->next && g->next->op == SAVE_SOLUTION && !atom_has_vars(goal) &&
                pl_known(name, arity)) {
                g->op = SUCCEED;
                return g;
            }
            return pl_goal(p, ok ? SUCCEED : FAIL, NULL, g->next, p->run.step_handler, g->cut);
        }
        if (database_operation(p, name, arity))
            return database_goal(p, g, goal, name, arity);
        PlEnvironmentQuery what = pl_environment_query(name, arity);
        if (what != PL_INSPECT_NONE || text_slices(p, name, arity))
            return inspect_goal(p, g, what, goal);
        int outputs = pl_command_outputs(p, name, arity);
        if (outputs >= 0)
            return command_goal(p, g, goal, (unsigned)outputs);
        if (output_operation(p, name, arity))
            return output_goal(p, g, name, arity);
        Op exception = pl_exception_op(name, arity);
        if (exception != CALL)
            return exception_goal(p, g, exception);
        if (pl_collects(name, arity)) {
            Goal *start = collection_goal(p, g, name, args);
            if (start)
                return start;
            why = PL_TRANSFER_UNRESOLVED;
        } else if (open_control(p, name, arity)) {
            why = pressure ? PL_TRANSFER_PRESSURE : PL_TRANSFER_UNRESOLVED;
            Goal *target = pressure ? NULL : control_target(p, g, name, arity, args);
            if (target)
                return target;
        } else if (pl_swi(p) && pl_load_operation(name, arity))
            return load_goal(p, g);
        else if (lazy(p, name, arity)) {
            Goal *next = autoload_goal(p, g, name, arity);
            if (next)
                return next;
        }
    }
    return materialize_goals(p, g, why);
}

/* A generator can release only storage younger than its choice.
 * Count retained answer arenas, but do not transfer a fresh generator
 * just because its caller is close to a tail collection. */
static inline bool scan_pressure(Pl *p, Scan *s, Goal *rest) {
    if (pl_reclaim_due(p))
        return true;
    size_t live = p->heap->live_bytes + s->terms.live_bytes + s->retained;
    if (live <= p->collect_after)
        return false;
    /* Prefer a tail boundary. A short wait can eliminate all caller
     * roots. A long-lived continuation cannot defer collection forever. */
    if (rest && !p->run.depth && live - p->collect_after < (1u << 18))
        return false;
    if (p->run.collecting && p->run.depth) {
        Choice *c = &p->run.choices[p->run.depth - 1];
        if (c->resume && c->resume->op == RESTORE_ATOMS) {
            Saved *saved = (Saved *)c->resume;
            size_t base =
                c->mark.heap.live_bytes + saved->point.scratch_mark.live_bytes + saved->retained;
            if (live >= base && live - base < (1u << 19))
                return false;
        }
    }
    return true;
}

/* Resolve a call on entry, never when preparing its left neighbour.
 * A cell primitive consumes the remaining goals once. An earlier choice
 * still owns its unmodified goals and saved binding checkpoint. */
Goal *pl_scan_prepare(Pl *p, Goal *g, Goal *outcome) {
    Scan *s = p->run.scan;
    Code *code = g->compiled.code;
    if (!code)
        return enter_syntax(p, g, g->compiled.syntax, scan_pressure(p, s, g->next));
    Term *t = code->term;
    PlFrame *f = g->compiled.frame;
    /* A certified final equation supplies an unobserved result.
     * The outermost result still unifies with the caller's argument. */
    if (f->delivery > 1 && code->op == UNIFY) {
        Term *lhs = raw_arg(t, 0);
        bool output = pl_tag(lhs) == VARIABLE && pl_variable_id(lhs) == f->inherited - 1;
        *pl_result_slot(f, g->next) = pl_frame_atom(p, &s->terms, raw_arg(t, output), f);
        return completed(outcome, g, true);
    }
    if (!f->pending && pl_static_term(code)) {
        bool ok = pl_run_primitive(p, code, f);
        return completed(outcome, g, ok);
    }
    Pred *pred = NULL;
    if (code->op == CALL) {
        pred = code->supply.kind == PL_SUPPLY_PROCEDURE
                   ? pl_effective_pred(code->declaration)
                   : pl_pred(p, pl_name(t), pl_arity(t), false);
    }
    if (f->pending) {
        uint32_t given = f->count - f->pending;
        f->pending = 0;
        bool closed = pl_template_use(t) == PL_TEMPLATE_GROUND;
        if (!closed && pred && pred->defined && !pred->meta_arguments && !pred->tabled) {
            int result = first_inputs(p, pred, g, f, given);
            if (result >= 0)
                return completed(outcome, g, result != 0);
        }
        if (!closed || (pred && pred->defined))
            pl_fresh_slots(s, f, given);
    }
    bool pressure = scan_pressure(p, s, g->next);
    if (f->delivery && pressure)
        expose_locals(p, g);
    Goal *rest = g->next;
    PlTransfer why = PL_TRANSFER_UNSUPPORTED;
    if (pl_swi(p) && code->op == CALL &&
        (has(t, ":", 2) || (pred && pred->defined && pred->meta_arguments)))
        return enter_syntax(p, g, pl_frame_atom(p, &s->terms, t, f), pressure);
    if (pred && pred->defined) {
        if (pred->tabled)
            return table_goal(p, pred, g, pl_frame_atom(p, &s->terms, t, f));
        if (!pressure)
            return frame_call(p, pred, g, t, outcome);
        why = PL_TRANSFER_PRESSURE;
        if ((!p->run.depth || alternatives(p)) && !g->handler) {
            Atom *goal = pl_frame_atom(p, &s->terms, t, f);
            Goal *next = reclaim_call(p, pred, goal, rest);
            if (next)
                return next;
        }
    } else if (code->op == CALL || pl_binary_term_op(code->op)) {
        if (code->op == CALL && code->supply.kind == PL_SUPPLY_COMMAND)
            return command_goal(p, g, NULL, code->supply.outputs);
        bool concat = pl_concatenates(pl_name(t), pl_arity(t));
        if (concat || direct_term(p, pl_name(t), pl_arity(t), code->op)) {
            Atom *args[3];
            for (unsigned i = 0; i < pl_arity(t); i++)
                args[i] = pl_input(p, code, f, i);
            if (concat)
                return pl_concat_goal(p, g, args);
            bool ok = pl_apply_term(p, pl_name(t), pl_arity(t), code->op, args);
            return completed(outcome, g, ok);
        }
        if (code->op == CALL && database_operation(p, pl_name(t), pl_arity(t)))
            return frame_database(p, g, t, f);
        PlEnvironmentQuery what = code->op == CALL ? pl_environment_query(pl_name(t), pl_arity(t))
                                             : PL_INSPECT_NONE;
        if (what != PL_INSPECT_NONE ||
            (code->op == CALL && text_slices(p, pl_name(t), pl_arity(t))))
            return inspect_goal(p, g, what, pl_frame_atom(p, &s->terms, t, f));
        if (code->op == CALL && output_operation(p, pl_name(t), pl_arity(t)))
            return output_goal(p, g, pl_name(t), pl_arity(t));
        if (code->op == CALL && pl_swi(p) && pl_load_operation(pl_name(t), pl_arity(t)))
            return load_goal(p, g);
        if (code->op == CALL && lazy(p, pl_name(t), pl_arity(t))) {
            Goal *next = autoload_goal(p, g, pl_name(t), pl_arity(t));
            if (next)
                return next;
        }
    }
    if (code->op == CATCH_GOAL || code->op == THROW_GOAL)
        return exception_goal(p, g, code->op);
    if ((code->op == NEGATE || code->op == META) && code->left) {
        /* A closed control spine can still contain open data. Keep
         * its frame and install the meta-call's own cut boundary. */
        Goal *ready = pl_goal(p, code->op, NULL, rest, g->handler, g->cut);
        ready->target = pl_shared_code(p, code->left, f, NULL, 0);
        if (!ready->target)
            ready->target = pl_goal(p, SUCCEED, NULL, NULL, g->handler, 0);
        return ready;
    }
    if (code->op == COLLECT) {
        Atom *args[3];
        for (unsigned i = 0; i < 3; i++)
            args[i] = pl_frame_atom(p, &s->terms, raw_arg(t, i), f);
        Goal *start = collection_goal(p, g, pl_name(t), args);
        if (start)
            return start;
        why = PL_TRANSFER_UNRESOLVED;
    }
    if (code->op == META || code->op == NEGATE ||
        (code->op == CALL &&
         ((pl_arity(t) >= 2 && pl_arity(t) <= 8 && !strcmp(pl_name(t), "call")) ||
          first_success(pl_name(t), pl_arity(t)) || swi_control(p, pl_name(t), pl_arity(t))))) {
        /* The goal moves with its continuation, then resolves its target. */
        Atom *none = NULL;
        if (pressure && (!p->run.depth || alternatives(p)) && !g->handler &&
            reclaim(p, &none, &g))
            s = p->run.scan, pressure = false;
        why = pressure ? PL_TRANSFER_PRESSURE : PL_TRANSFER_UNRESOLVED;
        if (!pressure) {
            Atom *args[8];
            for (unsigned i = 0; i < pl_arity(t); i++)
                args[i] = pl_frame_atom(p, &s->terms, raw_arg(t, i), g->compiled.frame);
            Goal *target = control_target(p, g, pl_name(t), pl_arity(t), args);
            if (target)
                return target;
        }
    }
    return materialize_goals(p, g, why);
}

/* The predicate and arity have already been selected. The argument
 * vector belongs to this invocation's choice and can be reused on retry.
 * Any failed prefix is undone by the invocation's search checkpoint. */
static bool meet_head(Scan *s, Atom *const *args, Atom *head, Atom *output) {
    /* Only the flat call of a closed fact can supply OUTPUT. No
     * other input contains it. A repeated occurrence must still
     * unify with the value supplied by the first. */
    Atom *answer = NULL;
    for (CettaExprIndex i = 1; i < head->expr.len; i++) {
        Atom *arg = args[i - 1], *value = head->expr.elems[i];
        if (output && arg == output) {
            if (!answer) {
                answer = value;
                continue;
            }
            arg = answer;
        }
        if (!meet(s, arg, value, CETTA_CYCLE_CLOSE))
            return false;
    }
    if (answer)
        s->answer = answer;
    return true;
}

/* A caller supplies the first occurrence of each template variable.
 * Only constructing a missing subterm exposes fresh slots. All repeated
 * occurrences and cyclic arguments use the ordinary graph unifier.
 * Bound direct descent, then construct the remaining pattern once.
 * Neither a list spine nor a shared template needs unbounded recursion. */
typedef struct {
    Pl *p;
    Scan *scan;
    PlFrame *frame;
    uint32_t filled, remaining;
} HeadMatch;
/* Building an output such as f(A) in p(f(A),B,C) must allocate A.
 * The caller can still supply B and C directly at their first use. */
static void head_slots(HeadMatch *m, uint32_t end) {
    if (m->filled >= end)
        return;
    assert(end <= m->frame->count);
    if (m->frame->inherited > m->filled)
        m->frame->inherited = m->filled;
    fresh_range(m->scan, m->frame, m->filled, end);
    m->filled = end;
}
static inline int scalar_head(Pl *p, Term *field, const Atom *a) {
    if (a->kind == ATOM_VAR || atom_is_rational_value(a))
        return -1;
    if (pl_tag(field) == INTEGER)
        return a->kind == ATOM_GROUNDED && a->ground.gkind == GV_INT &&
               a->ground.ival == pl_i64(field);
    if (is_atom(field)) {
        if (a->kind != ATOM_SYMBOL)
            return false;
        SymbolId id = pl_name_symbol(p, pl_name(field));
        return atom_symbol_current_id(a) == id;
    }
    return -1;
}
static bool head_argument(HeadMatch *m, Term *pattern, Atom *arg) {
    if (pl_tag(pattern) == VARIABLE) {
        uint32_t slot = pl_variable_id(pattern);
        if (slot == m->filled) {
            m->frame->slots[m->filled++] = arg;
            return true;
        }
        if (slot > m->filled)
            pl_exhausted();
        return meet(m->scan, arg, m->frame->slots[slot], CETTA_CYCLE_CLOSE);
    }
    Pl *p = m->p;
    unsigned arity = pl_arity(pattern);
    Atom *value = arg->kind == ATOM_VAR ? (Atom *)pl_scan_resolve(p, arg) : arg;
    if (!arity) {
        int direct = scalar_head(p, pattern, value);
        if (direct >= 0)
            return direct;
    } else {
        if (m->remaining && value->kind != ATOM_VAR && !atom_is_rational_value(value)) {
            if (value->kind != ATOM_EXPR || value->expr.len != arity + 1u)
                return false;
            SymbolId name = atom_symbol_current_id(value->expr.elems[0]);
            if (name == p->lists.cell ? pl_name(pattern) != p->list_cons
                                      : name != pl_name_symbol(p, pl_name(pattern)))
                return false;
            --m->remaining;
            for (unsigned i = 0; i < arity; ++i)
                if (!head_argument(m, raw_arg(pattern, i), value->expr.elems[i + 1]))
                    return false;
            return true;
        }
        head_slots(m, pl_template_slot_limit(pattern, m->frame->count));
    }
    Atom *term = pl_frame_atom(p, &m->scan->terms, pattern, m->frame);
    return meet(m->scan, arg, term, CETTA_CYCLE_CLOSE);
}

/* As at a clause head, only the first occurrence of a new variable
 * receives the caller's value. A non-ground or deep ball can require
 * building a missing pattern with its existing variable identities. */
bool pl_match_catcher(Pl *p, Goal *scope, Atom *ball) {
    Scan *s = p->run.scan;
    Code *code = scope->compiled.code;
    if (!code)
        return meet(s, scope->compiled.syntax->expr.elems[2], ball, CETTA_CYCLE_CLOSE);
    Term *pattern = raw_arg(code->term, 1);
    PlFrame *f = scope->compiled.frame;
    if (code->pattern && !atom_has_vars(ball) && !atom_structural_has_rational(ball)) {
        HeadMatch m = {p, s, f, code->pattern - 1, 32};
        for (unsigned i = 0; i < pl_arity(pattern); ++i)
            if (pl_arity(raw_arg(pattern, i)))
                goto full;
        return head_argument(&m, pattern, ball);
    }
full:
    return meet(s, pl_frame_atom(p, &s->terms, pattern, f), ball, CETTA_CYCLE_CLOSE);
}

/* One caller slot per distinct variable needs no equality test.
 * Only the additional body variables then require a fresh frame.
 * Other heads supply the body slots as the matcher visits each input. */
static bool enter_rule(Pl *p, Scan *s, Goal *g, Clause *c, Atom *const *args) {
    size_t n = c->slots;
    bool fact = c->code == &p->fact;
    if (c->distinct_variables) {
        p->run.todo = open_body(p, s, c, args, g->next, g->cut);
        return true;
    }
    if (fact && !n) {
        /* Consuming equal scalar fields never needs a constructor or
         * a binding. Only materialize the unexamined suffix. */
        unsigned i = 0;
        if (!c->syntax) {
            for (; i < c->owner->arity; ++i) {
                Atom *a = args[i];
                Term *field = raw_arg(c->head, i);
                int direct = scalar_head(p, field, a);
                if (direct < 0)
                    break;
                if (!direct)
                    return false;
            }
            if (i == c->owner->arity)
                return true;
        }
        Atom *head = pl_clause_head(p, c, &s->terms);
        if (!head)
            pl_exhausted();
        for (; i < c->owner->arity; ++i)
            if (!meet(s, args[i], head->expr.elems[i + 1], CETTA_CYCLE_CLOSE))
                return false;
        return true;
    }
    PlFrame *frame = pl_raw(&s->terms, sizeof(*frame) + n * sizeof(Atom *));
    *frame = (PlFrame){.count = c->head_slots, .inherited = c->head_slots, .parent = s->frames};
    HeadMatch m = {p, s, frame, 0, 32};
    for (unsigned i = 0; i < pl_arity(c->head); ++i)
        if (!head_argument(&m, raw_arg(c->head, i), args[i]))
            return false;
    head_slots(&m, frame->count);
    body_slots(s, c, frame);
    s->frames = frame;
    p->run.todo = pl_shared_code(p, c->code, frame, g->next, g->cut);
    return true;
}

/* An unobserved, unbound output below a linear constructor needs no
 * intermediate binding. Keep the matched operands until the recursive
 * value is available, then build ordinary CeTTa terms inside out.
 * Each recursive call still consumes one transition. A unique static
 * posting proves that equal constructors select the same clause. */
typedef struct Output {
    struct Output *parent;
    Atom *source;
} Output;
typedef struct PlBuild {
    Clause *rule;
    Output *pending;
    Atom *destination;
    Atom *args[];
} Build;

static Atom *fill_output(Pl *p, Build *b, Atom *tail) {
    Arena *pool = &p->run.scan->terms;
    Atom *node = b->pending->source;
    unsigned field = b->rule->child;
    Atom *head = node->expr.elems[0];
    AtomExprHead layout;
    atom_expr_head_init(&layout, head);
    for (Output *out = b->pending; out; out = out->parent) {
        Atom *src = out->source;
        if (src->expr.len == 3) {
            Atom **v = src->expr.elems;
            tail = atom_expr_headed3(pool, &layout, head, field == 1 ? tail : v[1],
                                     field == 2 ? tail : v[2]);
        } else {
            Atom *result = atom_expr_builder_begin(pool, src->expr.len);
            if (!result)
                pl_exhausted();
            memcpy(result->expr.elems, src->expr.elems, src->expr.len * sizeof(Atom *));
            result->expr.elems[field] = tail;
            tail = atom_expr_builder_finish(pool, result);
        }
        if (!tail)
            pl_exhausted();
    }
    return tail;
}

static void descend(Pl *p, Goal *g, Build *b, Atom *source) {
    Output *out = pl_raw(&p->run.scan->terms, sizeof(*out));
    *out = (Output){b->pending, source};
    b->pending = out;
    b->args[b->rule->input] = source->expr.elems[b->rule->child];
    p->run.todo = g;
}

static bool known_output(Clause *c, unsigned last) {
    if (!c->slots)
        return true;
    Term *result = raw_arg(c->head, last);
    if (pl_tag(result) == VARIABLE)
        for (unsigned i = 0; i < last; ++i)
            if (raw_arg(c->head, i) == result)
                return true;
    return false;
}

bool pl_build_step(Pl *p, Goal *g, int64_t *budget) {
    Scan *s = p->run.scan;
    Build *b = g->build;
    Atom *source = b->args[b->rule->input];
    Atom *parent = b->pending->source;
    while (source->kind == ATOM_EXPR && source->expr.len == parent->expr.len &&
           atom_symbol_current_id(source->expr.elems[0]) == atom_symbol_current_id(parent->expr.elems[0])) {
        /* The same rule applies again. A descent has no effects or
         * choices. Keep one continuation for the whole run, charging
         * the next reduction only when it can start. */
        PL_OBSERVE(p, PL_SEEN_SHARED_CLAUSE);
        descend(p, g, b, source);
        if (!*budget || p->run.delays.service)
            return true;
        pl_charge_step(p, budget);
        p->run.todo = g->next;
        source = b->args[b->rule->input];
    }
    Pred *pred = b->rule->owner;
    unsigned last = pred->arity - 1;
    Cursor cursor;
    pl_atom_inputs(p, pred, b->args, &cursor);
    Cursor probe = cursor;
    Clause *c = pl_take(&probe);
    if (!c)
        return false;
    PL_OBSERVE(p, PL_SEEN_SHARED_CLAUSE);
    /* A sole fact supplying a known input closes the output directly.
     * General clauses get a fresh variable at the remaining hole. */
    if (!probe.exact && !probe.wild && c->code == &p->fact && known_output(c, last)) {
        PlFrame *f = pl_raw(&s->terms, sizeof(*f) + (size_t)c->slots * sizeof(Atom *));
        *f = (PlFrame){.count = c->slots};
        HeadMatch m = {p, s, f, 0, 32};
        for (unsigned i = 0; i < last; ++i)
            if (!head_argument(&m, raw_arg(c->head, i), b->args[i]))
                return false;
        Atom *tail = pl_frame_atom(p, &s->terms, raw_arg(c->head, last), f);
        return meet(s, b->destination, fill_output(p, b, tail), CETTA_CYCLE_CLOSE);
    }
    PlFrame *f = pl_raw(&s->terms, sizeof(*f) + sizeof(Atom *));
    *f = (PlFrame){.parent = s->frames, .count = 1};
    pl_fresh_slots(s, f, 0);
    s->frames = f;
    b->args[last] = f->slots[0];
    if (!meet(s, b->destination, fill_output(p, b, f->slots[0]), CETTA_CYCLE_CLOSE))
        return false;
    return pl_scan_step(p, selected_inputs(p, b->args, cursor, g->next));
}

static bool start_output(Pl *p, Goal *g, Clause *c, Atom *const *args) {
    unsigned n = c->owner->arity;
    Atom *inputs[PL_INPUT_LIMIT];
    if (n > PL_INPUT_LIMIT || !pl_unique_constructor(c))
        return false;
    Atom *output = args[n - 1];
    if (output->kind != ATOM_VAR || pl_scan_resolve(p, output)->kind != ATOM_VAR)
        return false;
    for (unsigned i = 0; i + 1 < n; i++) {
        Atom *a = args[i];
        if (a->kind == ATOM_VAR)
            a = (Atom *)pl_scan_resolve(p, a);
        if (atom_has_vars(a) || atom_structural_has_rational(a))
            return false;
        inputs[i] = a;
    }
    Atom *source = inputs[c->input];
    Term *pattern = raw_arg(c->head, c->input);
    if (source->kind != ATOM_EXPR || source->expr.len != pl_arity(pattern) + 1 ||
        pl_symbol_spelling(p, atom_symbol_current_id(source->expr.elems[0])) != pl_name(pattern))
        return false;
    Build *b = pl_raw(&p->run.scan->terms, sizeof(*b) + n * sizeof(Atom *));
    b->rule = c;
    b->pending = NULL;
    b->destination = output;
    memcpy(b->args, inputs, (n - 1) * sizeof(Atom *));
    b->args[n - 1] = NULL;
    Goal *next = pl_goal(p, BUILD_OUTPUT, NULL, g->next, p->run.step_handler, g->cut);
    next->build = b;
    descend(p, next, b, source);
    return true;
}

bool pl_scan_step(Pl *p, Goal *g) {
    Scan *s = p->run.scan;
    Invocation *call = g->invocation;
    if (call) {
        Clause *c = pl_take(&call->cursor);
        while (c && c->tested_argument && !p->run.delays.service) {
            Atom *input = call->inputs[c->tested_argument - 1];
            const Atom *v = input ? pl_scan_resolve(p, input) : NULL;
            if (!v || v->kind == ATOM_VAR || atom_is_rational_value(v) ||
                (c->accepted & (1u << pl_constructor_category(s, v))))
                break;
            c = pl_take(&call->cursor);
        }
        if (!c)
            return false;
        PL_OBSERVE(p, PL_SEEN_SHARED_CLAUSE);
        bool more = call->cursor.exact || call->cursor.wild;
        if (g->term) {
            FirstCall *r = (FirstCall *)call;
            if (!c->slots && c->code == &p->fact) {
                if (more)
                    pl_choice(p, g);
                return supply_locals(p, c, g->term, r->frame, r->args);
            }
            /* A later clause may be open or have a body. Give its
             * outputs real identities before the next checkpoint. */
            pl_fresh_slots(s, r->frame, r->given);
            for (unsigned i = 0; i < pl_arity(g->term); ++i)
                if (!r->args[i])
                    r->args[i] = r->frame->slots[pl_variable_id(raw_arg(g->term, i))];
            g->term = NULL;
        }
        if (g->next && !c->slots && c->code == &p->fact &&
            pl_project_fact(p, g, call->inputs, c, more))
            return true;
        if (more)
            pl_choice(p, g);
        else if (c->child && start_output(p, g, c, call->inputs))
            return true;
        return enter_rule(p, s, g, c, call->inputs);
    }
    if (!s->pred) {
        Atom *goal = s->goal;
        return pl_apply_term(p, symbol_bytes(p->symbols, atom_symbol_current_id(goal->expr.elems[0])),
                             goal->expr.len - 1, s->primitive, goal->expr.elems + 1);
    }
    if (s->index) {
        close_locals(s);
        s->answer = NULL;
        s->equations = NULL;
        search_context_rollback(&s->search, s->base);
    }
    Atom *head;
    if (s->indexed) {
        Clause *clause = pl_take(&s->cursor);
        if (!clause)
            return false;
        PL_OBSERVE(p, PL_SEEN_SHARED_CLAUSE);
        ++s->index;
        if (s->cursor.exact || s->cursor.wild)
            pl_choice(p, g);
        if (clause->slots) {
            /* There is no following goal in a top-level fact scan.
             * Its fresh values remain in the answer until retry. */
            PlFrame *caller = s->frames;
            bool ok = enter_rule(p, s, g, clause, s->inputs);
            s->frames = caller;
            return ok;
        }
        head = pl_clause_head(p, clause, &s->terms);
        if (!head)
            pl_exhausted();
    } else {
        if (s->index >= s->count)
            return false;
        size_t at = s->index++;
        PL_OBSERVE(p, PL_SEEN_SHARED_CLAUSE);
        head = p->heads->heads[s->positions[at]];
        if (s->index < s->count)
            pl_choice(p, g);
    }
    if (atom_has_vars(head)) {
        Atom *instance = cetta_instantiate_frame_syntax(&s->terms, head);
        if (!instance)
            pl_exhausted();
        return meet_head(s, s->inputs, instance, NULL);
    }
    BindingsBuilder *bb = search_context_builder(&s->search);
    if (!s->goal)
        return meet_head(s, s->inputs, head,
                         s->projection->kind == ATOM_VAR ? s->projection : NULL);
    if (s->positional && s->pred->arity) {
        CettaFrameIdentity frame = var_epoch_suffix(s->goal->expr.elems[1]->var_id);
        if (match_atoms_epoch_positional_linear_builder(head, s->goal, bb, &s->terms, frame))
            return true;
        search_context_rollback(&s->search, s->base);
    }
    /* A flat predicate call can add its bindings directly. A compound
     * pattern still uses directional graph matching against the fact. */
    bool flat = true;
    for (unsigned i = 1; i <= s->pred->arity && flat; i++)
        flat = s->goal->expr.elems[i]->kind != ATOM_EXPR;
    if (flat)
        return meet(s, s->goal, head, CETTA_CYCLE_CLOSE);
    CettaTermMatch images;
    CettaTermMatchPair pair = {s->goal, head};
    CettaTermMatchStatus status = term_graph_match_compounds(
        &s->terms, &pair, 1, CETTA_TERM_MATCH_FORWARD, s->constructors, s->equal, &images);
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return false;
    if (status != CETTA_TERM_MATCH_OK)
        pl_exhausted();
    /* This top-level fact has no body or caller continuation. A
     * variable projection can take its image straight from the
     * matcher until retry releases the current answer. */
    if (s->projection->kind == ATOM_VAR) {
        for (uint32_t i = 0; i < images.count; i++)
            if (var_id_eq(s->projection->var_id, images.variables[i]->var_id)) {
                s->answer = images.values[i];
                break;
            }
        return true;
    }
    for (uint32_t i = 0; i < images.count; i++)
        if (!bindings_builder_add_var_fresh(bb, images.variables[i], images.values[i]))
            pl_exhausted();
    return true;
}

typedef struct {
    SymbolTable *source;
    CettaVarMap fresh;
} Publication;
static Atom *fresh(Arena *pool, Atom *var, uint32_t ordinal, void *ctx) {
    (void)var;
    (void)ordinal;
    (void)ctx;
    return atom_var_with_id(pool, "_", fresh_var_id());
}
static Atom *publish_leaf(Arena *pool, Atom *value, void *ctx) {
    Publication *out = ctx;
    if (value->kind == ATOM_VAR)
        return cetta_var_map_get_or_add(&out->fresh, pool, value, fresh, NULL);
    if (value->kind == ATOM_SYMBOL) {
        SymbolId id = symbol_try_intern_bytes(
            g_symbols, (const uint8_t *)symbol_bytes(out->source, atom_symbol_current_id(value)),
            symbol_len(out->source, atom_symbol_current_id(value)));
        return id ? atom_symbol_id(pool, id) : NULL;
    }
    return atom_deep_copy(pool, value);
}
void pl_scan_readout(Pl *p) {
    PL_OBSERVE(p, PL_SEEN_READOUT);
    if (p->run.projection && pl_tag(deref(p->run.projection)) != VARIABLE)
        return;
    Scan *s = p->run.scan;
    if (s->printed) {
        /* The final answer shares its variable names with earlier
         * writes of this proof, even after moving a live activation. */
        pl_output_term(p, s->projection, s->projection, s->frames);
        return;
    }
    if (s->equations) {
        pl_observe_term(p, s->projection, s->projection);
        return;
    }
    Atom *value = s->answer ? s->answer : s->projection;
    if (value->kind == ATOM_VAR)
        value = (Atom *)pl_scan_resolve(p, value);
    if (value->kind == ATOM_VAR)
        return;
    if (!atom_has_vars(value)) {
        pl_publish_variables(p, value);
        return;
    }
    ArenaMark mark = arena_mark(&s->terms);
    value = bindings_apply_graph(&s->search.bindings.current, &s->terms, value);
    if (!value)
        pl_exhausted();
    pl_publish_variables(p, value);
    arena_reset(&s->terms, mark);
}
static Atom *publish(Pl *p, Atom *value, Arena *dst) {
    Atom *answer = NULL;
    const CettaTermGraphRef *ref = NULL;
    Atom *const *params;
    uint32_t count;
    if (value && atom_structural_has_rational(value) &&
        (p->symbols != g_symbols || !term_graph_value_node(value, &ref, &params, &count) ||
         !term_graph_infinite(ref->graph, ref->node))) {
        answer = pl_transport_graph(p, value, dst);
    } else if (value && p->symbols == g_symbols && !atom_has_vars(value)) {
        answer = atom_deep_copy(dst, value);
    } else if (value) {
        Publication out = {.source = p->symbols};
        answer = atom_deep_copy_mapped(dst, value, publish_leaf, &out);
        cetta_var_map_free(&out.fresh);
    }
    return answer;
}
Atom *pl_scan_answer(Pl *p, Arena *dst) {
    Scan *s = p->run.scan;
    if (s->answer)
        return publish(p, s->answer, dst);
    ArenaMark mark = arena_mark(&s->terms);
    CettaTermDomainScope scope = {0};
    if (p->symbols != g_symbols && !cetta_term_domain_enter(p->domain, &scope))
        return NULL;
    Atom *value = bindings_apply_graph(&s->search.bindings.current, &s->terms, s->projection);
    if (s->equations && atom_structural_has_rational(value))
        value = cetta_unify_graph(&s->search, s->projection, s->equations, s->constructors);
    cetta_term_domain_leave(&scope);
    Atom *answer = publish(p, value, dst);
    arena_reset(&s->terms, mark);
    return answer;
}
