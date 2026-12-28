#include "tmetta_internal.h"
#include "petta_semantics.h"
#include <stdlib.h>

static void answers_free(void *pointer) {
    TmAnswers *answers = pointer;
    if (answers->backing) {
        answers_free(answers->backing);
    } else {
        if (atomic_fetch_sub_explicit(&answers->references, 1u, memory_order_acq_rel) != 1u)
            return;
        answer_bank_free(&answers->bank);
        cetta_answer_storage_release(answers->storage);
        cetta_answer_storage_account_release(answers->account);
    }
    free(answers);
}

static Atom *publish_answers(CettaLibraryContext *context, Arena *output, TmAnswers *answers) {
    uint64_t id;
    const char *kind = answers->ordered ? "tmetta-sequence" : "tmetta-answers";
    if (!cetta_native_handle_alloc(context, kind, answers, answers_free, &id)) {
        answers_free(answers);
        return NULL;
    }
    Atom *handle = cetta_native_handle_owned_atom(context, output, kind, id);
    if (!handle) cetta_native_handle_close(context, kind, id);
    return handle;
}

/* A quoted lookalike is ordinary data. A real owned handle is opaque,
 * even if its owner has since closed the resource. */
bool tm_handle_value(const Atom *value) {
    return value && value->kind == ATOM_EXPR && value->expr.len == 3 &&
        atom_is_symbol_id(value->expr.elems[0], g_builtin_syms.native_handle) &&
        value->expr.elems[2]->kind == ATOM_GROUNDED &&
        (value->expr.elems[2]->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID);
}

TmAnswers *tm_answers_get(CettaLibraryContext *context, Atom *value) {
    TmAnswers *answers = cetta_native_handle_get_owned(context, "tmetta-answers", value);
    return answers ? answers : cetta_native_handle_get_owned(context, "tmetta-sequence", value);
}

Atom *tm_answers_publish(CettaLibraryContext *context, Arena *output,
    const AnswerBank *bank, const CettaIndex *order, bool ordered,
    const CettaFrameIdentity *local_frames, size_t local_frame_count) {
    TmAnswers *answers = calloc(1, sizeof *answers);
    if (!answers) return NULL;
    atomic_init(&answers->references, 1u);
    answers->storage = cetta_answer_storage_new(&answers->account);
    answers->ordered = ordered;
    if (!answers->storage) { cetta_answer_storage_account_release(answers->account); free(answers); return NULL; }
    Arena *arena = &answers->storage->arena;
    answer_bank_init_in(&answers->bank, arena);
    if (local_frame_count) {
        answers->local_frames = arena_alloc(arena, local_frame_count * sizeof *local_frames);
        if (!answers->local_frames) { answers_free(answers); return NULL; }
        memcpy(answers->local_frames, local_frames, local_frame_count * sizeof *local_frames);
        answers->local_frame_count = local_frame_count;
    }
    if (!answer_bank_append_order(&answers->bank, bank, order)) {
        answers_free(answers);
        return NULL;
    }
    return publish_answers(context, output, answers);
}

int tm_answer_open(Arena *arena, const AnswerRecord *record, Bindings *caller,
    Atom **value) {
    Atom *term = variant_instance_present(&record->variant) ?
        variant_instance_materialize(arena, record->result, &record->variant) : record->result;
    if (!term) return -1;
    if (!bindings_try_merge_live(caller, &record->bindings))
        return tm_capacity_failed() ? -1 : 0;
    *value = term;
    return 1;
}

static Atom *answer_tail(CettaLibraryContext *context, Arena *arena, TmAnswers *source) {
    TmAnswers *tail = calloc(1, sizeof *tail);
    if (!tail) return NULL;
    TmAnswers *backing = source->backing ? source->backing : source;
    atomic_fetch_add_explicit(&backing->references, 1u, memory_order_relaxed);
    tail->backing = backing;
    tail->storage = backing->storage;
    tail->local_frames = backing->local_frames;
    tail->local_frame_count = backing->local_frame_count;
    tail->ordered = true;
    /* This bank header is a read-only slice. The backing owner frees the records. */
    tail->bank.items = source->bank.items + 1;
    tail->bank.len = source->bank.len - 1;
    return publish_answers(context, arena, tail);
}

bool tm_is_sequence_operation(SymbolId head, uint32_t arity) {
    if (arity == 2u) return head == g_builtin_syms.index_atom;
    return arity == 1u && (head == g_builtin_syms.size_atom ||
        head == g_builtin_syms.car_atom || head == g_builtin_syms.cdr_atom ||
        head == g_builtin_syms.lib_list_from_expression ||
        head == g_builtin_syms.lib_list_to_expression);
}

static size_t private_frame(const TmAnswers *answers, VarId id) {
    for (size_t i = 0; i < answers->local_frame_count; ++i)
        if (cetta_frame_identity_eq(answers->local_frames[i], id.epoch)) return i;
    return SIZE_MAX;
}

static bool private_variable(const TmAnswers *answers, VarId id) {
    return private_frame(answers, id) != SIZE_MAX;
}

/* A collector starts with the caller's Need heap. A closed value may
 * forget that prefix: rejoining it cannot change the caller. A force or
 * allocation in the collected branch, even one returning a constant,
 * can extend or fork the heap. It still needs a binding-aware reader. */
static bool inherited_need_only(const Bindings *saved, const Bindings *caller) {
    if (bindings_occurrence_token(saved) ||
        prime_need_branch_state_present(bindings_branch_state_view(saved)))
        return false;
#if CETTA_BUILD_WITH_PRIME_CAUSAL_RECEIPTS
    if (prime_need_receipt_present(bindings_receipt_view(saved))) return false;
#endif
    return prime_need_snapshot_is_ancestor(bindings_need_view(saved),
                                            bindings_need_view(caller));
}

/* Projection may forget private solutions and closed equations that
 * are already true in the caller. A new constraint on a shared name
 * must remain in the answer and is rejoined by reflect. */
static int plain_record(Arena *arena, const TmAnswers *answers, const AnswerRecord *record,
                        Bindings *caller, bool closed_observer) {
    if (atom_has_vars(record->result) || record->bindings.eq_len ||
        variant_instance_present(&record->variant))
        return 0;
    if (bindings_prime_present(&record->bindings) &&
        (!closed_observer || !inherited_need_only(&record->bindings, caller)))
        return 0;
    BindingsIterator iterator = {.bindings = &record->bindings};
    Binding binding;
    while (bindings_iterator_next(&iterator, &binding)) {
        /* Once the returned value is closed a private assignment has no
         * remaining observer. It need not close all its local aliases.
         * Check every shared assignment against the actual caller, even
         * if a different local assignment points to it. */
        bool local = private_variable(answers, binding.var_id);
        if (closed_observer && local) continue;
        Atom *image = bindings_apply_value(&record->bindings, arena, binding.value);
        if (!image) return -1;
        if (!closed_observer && atom_has_vars(image)) return 0;
        if (!local) {
            BindingValue prior = bindings_lookup_value_id(caller, binding.var_id);
            if (!prior.skeleton || binding_value_is_contextual(prior) ||
                binding_value_is_contextual(binding.value)) return 0;
            Atom *known = bindings_apply_value(caller, arena, prior);
            if (!known) return -1;
            if ((!closed_observer && atom_has_vars(known)) || !atom_eq(known, image)) return 0;
        }
    }
    return 1;
}

static bool need_reference(const Atom *atom, void *unused) {
    (void)unused;
    return atom_prime_need_capability_value(atom) != NULL;
}

/* An observer of plain values need not (and generally cannot) order all
 * the caller's private resources. Forget assignments only through the
 * same projection test as the ordered, knowledge-preserving observer. */
int tm_answers_closed_values(Arena *arena, const TmAnswers *answers, Bindings *caller,
                            Atom **values) {
    CettaCount count = answers->bank.len;
    if (count > SIZE_MAX / sizeof(Atom *)) return -1;
    Atom **items = count ? arena_alloc(arena, count * sizeof *items) : NULL;
    if (count && !items) return -1;
    for (CettaIndex i = 0; i < count; ++i) {
        const AnswerRecord *entry = answer_bank_get(&answers->bank, i);
        int plain = plain_record(arena, answers, entry, caller, true);
        if (plain < 1) return plain;
        if (atom_has_thread_local_resource(entry->result) ||
            (entry->result->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID)) return 0;
        /* A Need capability carries the registry flag, not the thread-local
         * flag. An inert name can have that flag too, so inspect the value. */
        if (atom_has_registry_refs(entry->result)) {
            bool complete = false;
            if (atom_graph_any_checked(entry->result, need_reference, NULL, NULL,
                                       SIZE_MAX, &complete)) return 0;
            if (!complete) return -1;
        }
        items[i] = entry->result;
    }
    Atom *sequence = atom_expr(arena, items, count);
    if (!sequence) return -1;
    *values = count > 1 ? cetta_term_msort_structural(arena, sequence) : sequence;
    return *values ? 1 : tm_capacity_failed() ? -1 : 0;
}

bool tm_answers_project(CettaLibraryContext *context, Arena *arena, SymbolId head,
    Atom *const *arguments, uint32_t arity, Atom *source, Bindings *caller,
    CettaCallOutcome *outcome) {
    bool list = head == g_builtin_syms.lib_list_from_expression;
    bool tuple = head == g_builtin_syms.lib_list_to_expression;
    bool index = head == g_builtin_syms.index_atom;
    bool size = head == g_builtin_syms.size_atom;
    bool cdr = head == g_builtin_syms.cdr_atom;
    if (!tm_is_sequence_operation(head, arity)) return false;
    TmAnswers *answers = tm_answers_get(context, arguments[0]);
    if (!answers) {
        if (!tm_handle_value(arguments[0])) return false;
        Atom *reason = atom_symbol(arena, "ExpectedSequence");
        Atom *error = reason ? atom_error(arena, source, reason) : NULL;
        *outcome = error ? cetta_call_raised(error) : cetta_call_interrupted();
        return true;
    }

    *outcome = cetta_call_interrupted();
    const char *reason = NULL;
    Atom *value = NULL;
    CettaCount count = answers->bank.len;
    if (size) {
        if (count <= INT64_MAX) value = atom_int(arena, (int64_t)count);
    } else if (!answers->ordered) {
        reason = "ExpectedAnswerSequence";
    } else if (list || tuple) {
        for (CettaIndex i = 0; i < count; ++i) {
            const AnswerRecord *record = answer_bank_get(&answers->bank, i);
            int plain = plain_record(arena, answers, record, caller, false);
            if (plain < 0) return true;
            if (!plain) {
                reason = "ConstrainedAnswerProjection";
                break;
            }
        }
        if (!reason && count <= SIZE_MAX / sizeof(Atom *)) {
            Atom **atoms = count ? arena_alloc(arena, (size_t)count * sizeof *atoms) : NULL;
            if (count && !atoms) return true;
            for (CettaIndex i = 0; i < count; ++i)
                atoms[i] = answer_bank_get(&answers->bank, i)->result;
            value = list ? atom_list(arena, atoms, count) : atom_expr(arena, atoms, count);
        }
    } else {
        int64_t position = 0;
        if (index) {
            Atom *offset = arguments[1];
            if (offset->kind != ATOM_GROUNDED || offset->ground.gkind != GV_INT)
                reason = "ExpectedIntegerIndex";
            else position = offset->ground.ival;
        }
        if (!reason && (position < 0 || (uint64_t)position >= count))
            reason = "AnswerIndexOutOfBounds";
        if (!reason && cdr) value = answer_tail(context, arena, answers);
        if (!reason && !cdr) {
            int opened = tm_answer_open(arena, answer_bank_get(&answers->bank,
                (CettaIndex)position), caller, &value);
            if (opened == 0) *outcome = cetta_call_failure();
        }
    }
    if (reason) {
        Atom *symbol = atom_symbol(arena, reason);
        Atom *error = symbol ? atom_error(arena, source, symbol) : NULL;
        if (error) *outcome = cetta_call_raised(error);
    } else if (value) *outcome = cetta_call_completed_value(value);
    return true;
}

typedef struct TmOrderKey {
    CettaLibraryContext *context;
    const TmAnswers *answers;
    const struct TmOrderKey *outer;
    CettaVarMap slots;
    bool *unorderable;
    uint32_t depth;
} TmOrderKey;

static Atom *order_record_key(Arena *arena, TmOrderKey *key, const AnswerRecord *record);

static Atom *order_nested_key(Arena *arena, TmOrderKey *outer, const TmAnswers *answers) {
    CettaCount count = answers->bank.len;
    if (count > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **atoms = count ? arena_alloc(arena, count * sizeof *atoms) : NULL;
    if (count && !atoms) return NULL;
    for (CettaIndex i = 0; i < count; ++i) {
        TmOrderKey key = {.context = outer->context, .answers = answers,
            .outer = outer->answers ? outer : NULL, .unorderable = outer->unorderable,
            .depth = outer->depth + 1};
        atoms[i] = order_record_key(arena, &key, answer_bank_get(&answers->bank, i));
        if (!atoms[i]) return NULL;
    }
    Atom *contents = atom_expr(arena, atoms, count);
    if (contents && !answers->ordered)
        contents = cetta_term_msort_structural(arena, contents);
    if (!contents) return NULL;
    /* Native-handle syntax is reserved in keys. An actual handle is read
     * here by its contents and never compared by its allocation identity. */
    return atom_expr3(arena, atom_symbol_id(arena, g_builtin_syms.native_handle),
        atom_symbol(arena, answers->ordered ? "tmetta-sequence" : "tmetta-answers"), contents);
}

static Atom *private_slot(Arena *arena, Atom *source, uint32_t ordinal, void *context) {
    (void)source;
    const TmOrderKey *key = context;
    VarId name = variant_shape_slot_id(ordinal);
    name.base |= (uint64_t)key->depth << 32;
    return atom_var_with_literal(arena, "private", name);
}

static Atom *inventory_order_slot(Arena *arena, Atom *variable, void *context) {
    TmOrderKey *key = context;
    if (private_variable(key->answers, variable->var_id) &&
        !cetta_var_map_get_or_add(&key->slots, arena, variable, private_slot, key))
        return NULL;
    return variable;
}

typedef struct {
    const TmOrderKey *key;
    CettaVarMap names;
} TmUnplacedNames;

static Atom *collect_unplaced_name(Arena *arena, Atom *variable, void *context) {
    (void)arena;
    TmUnplacedNames *unplaced = context;
    VarId id = variable->var_id;
    if (private_variable(unplaced->key->answers, id) &&
        !cetta_var_map_lookup(&unplaced->key->slots, id) &&
        !cetta_var_map_lookup(&unplaced->names, id) &&
        !cetta_var_map_add(&unplaced->names, id, variable))
        return NULL;
    return variable;
}

typedef struct {
    size_t frame;
    Atom *variable;
} TmOrderSlot;

static int compare_order_slots(const void *first, const void *second) {
    const TmOrderSlot *left = first, *right = second;
    if (left->frame != right->frame) return left->frame < right->frame ? -1 : 1;
    return var_id_cmp(left->variable->var_id, right->variable->var_id);
}

/* Give names in the value their structural coordinates first. Names
 * mentioned only in knowledge use the relative order of their declared
 * frames and the slots within each frame. Traversal of the constraint
 * lists cannot assign either kind of coordinate. */
static bool inventory_order_names(Arena *arena, TmOrderKey *key, Atom *value,
                                  Atom *knowledge) {
    if (atom_has_vars(value) &&
        !cetta_atom_rewrite_vars(arena, value, inventory_order_slot, key, true))
        return false;
    if (!atom_has_vars(knowledge)) return true;
    TmUnplacedNames unplaced = {.key = key};
    cetta_var_map_init(&unplaced.names);
    bool ok = cetta_atom_rewrite_vars(arena, knowledge,
        collect_unplaced_name, &unplaced, true) != NULL;
    size_t count = unplaced.names.len;
    if (ok && count) {
        TmOrderSlot *slots = count <= SIZE_MAX / sizeof(*slots) ?
            arena_alloc(arena, count * sizeof(*slots)) : NULL;
        ok = slots != NULL;
        if (ok) {
            for (size_t i = 0; i < count; ++i) {
                CettaVarMapEntry entry = unplaced.names.items[i];
                slots[i] = (TmOrderSlot){
                    private_frame(key->answers, entry.source_id), entry.mapped_var};
            }
            if (count > 1) qsort(slots, count, sizeof(*slots), compare_order_slots);
            for (size_t i = 0; i < count && ok; ++i)
                ok = inventory_order_slot(arena, slots[i].variable, key) != NULL;
        }
    }
    cetta_var_map_free(&unplaced.names);
    return ok;
}

static bool order_key_node(Arena *arena, Atom *source, Atom **view, bool *complete,
    void *context) {
    TmOrderKey *key = context;
    if (source->kind == ATOM_VAR) {
        for (const TmOrderKey *scope = key; scope; scope = scope->outer) {
            if (!private_variable(scope->answers, source->var_id)) continue;
            *view = cetta_var_map_lookup(&scope->slots, source->var_id);
            *complete = true;
            /* A capture with no occurrence in its enclosing record needs a
             * joint scope for canonical ordering of the nested bags. */
            if (!*view) *key->unorderable = true;
            return *view != NULL;
        }
    }
    if (source->kind == ATOM_EXPR && source->expr.len &&
        atom_is_symbol_id(source->expr.elems[0], g_builtin_syms.native_handle)) {
        TmAnswers *nested = tm_answers_get(key->context, source);
        if (!nested) { *key->unorderable = true; return false; }
        *view = order_nested_key(arena, key, nested);
        *complete = true;
        return *view != NULL;
    }
    if (source->kind == ATOM_GROUNDED) {
        switch (source->ground.gkind) {
        case GV_INT: case GV_FLOAT: case GV_BIGINT: case GV_RATIONAL:
        case GV_BOOL: case GV_STRING: case GV_INTERNAL_TAG:
            break;
        default:
            *key->unorderable = true;
            return false;
        }
    }
    return true;
}

/* The binding image presents assignments and residual equalities as lists.
 * In the key they are conjunctions. Orient the symmetric equations, then
 * sort each list. The original record and its binding image remain intact. */
static Atom *order_knowledge_key(Arena *arena, Atom *image) {
    Atom *assignments = image->expr.elems[1];
    Atom *residuals = image->expr.elems[2];
    if (assignments->expr.len > 1)
        assignments = cetta_term_msort_structural(arena, assignments);
    if (!assignments) return NULL;
    if (residuals->expr.len) {
        CettaExprLen count = residuals->expr.len;
        if (count > SIZE_MAX / sizeof(Atom *)) return NULL;
        Atom **oriented = arena_alloc(arena, (size_t)count * sizeof(*oriented));
        if (!oriented) return NULL;
        for (CettaExprIndex i = 0; i < count; ++i) {
            Atom *equation = residuals->expr.elems[i];
            Atom *left = equation->expr.elems[0], *right = equation->expr.elems[1];
            int order;
            if (!cetta_term_compare_structural(left, right, &order)) return NULL;
            oriented[i] = order <= 0 ? equation : atom_expr2(arena, right, left);
            if (!oriented[i]) return NULL;
        }
        residuals = atom_expr(arena, oriented, count);
        if (residuals && count > 1)
            residuals = cetta_term_msort_structural(arena, residuals);
        if (!residuals) return NULL;
    }
    return atom_expr3(arena, image->expr.elems[0], assignments, residuals);
}

static Atom *order_record_key(Arena *arena, TmOrderKey *key, const AnswerRecord *record) {
    if (prime_need_snapshot_present(bindings_need_view(&record->bindings)) ||
        variant_instance_present(&record->variant)) {
        *key->unorderable = true;
        return NULL;
    }
    Atom *observed = bindings_apply_graph((Bindings *)&record->bindings, arena, record->result);
    Atom *equations = bindings_to_atom(arena, &record->bindings);
    Atom *pair = observed && equations ? atom_expr2(arena, observed, equations) : NULL;
    if (!pair) return NULL;
    cetta_var_map_init(&key->slots);
    bool inventoried = inventory_order_names(arena, key, observed, equations);
    Atom *result = inventoried ? atom_deep_copy_observed(arena, pair, order_key_node, key) : NULL;
    cetta_var_map_free(&key->slots);
    if (!result) return NULL;
    Atom *knowledge = order_knowledge_key(arena, result->expr.elems[1]);
    return knowledge ? atom_expr2(arena, result->expr.elems[0], knowledge) : NULL;
}

/* Plain bags are multisets of values. When projection would discard
 * knowledge, compare the scoped records used by canonical serialization.
 * A live resource can leave the question undecided. */
static int answer_sets_equal(CettaLibraryContext *context, Arena *arena, Bindings *caller,
    const TmAnswers *left, const TmAnswers *right, bool *equal) {
    *equal = false;
    if (left->ordered != right->ordered || left->bank.len != right->bank.len) return 1;
    Atom *a = NULL, *b = NULL;
    if (!left->ordered) {
        int plain = tm_answers_closed_values(arena, left, caller, &a);
        if (plain > 0) plain = tm_answers_closed_values(arena, right, caller, &b);
        if (plain < 0) return -1;
        if (plain) {
            *equal = atom_eq(a, b);
            return 1;
        }
    }
    bool unknown = false;
    TmOrderKey root = {.context = context, .unorderable = &unknown};
    a = order_nested_key(arena, &root, left);
    if (!a) return unknown ? 0 : -1;
    b = order_nested_key(arena, &root, right);
    if (!b) return unknown ? 0 : -1;
    *equal = atom_eq(a, b);
    return 1;
}

static bool may_hold_answer(const Atom *x) {
    return x->kind == ATOM_EXPR &&
        (x->structural_facts & (ATOM_STRUCTURAL_FACTS_VALID | ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID))
            != ATOM_STRUCTURAL_FACTS_VALID;
}

/* Equality is congruent through data constructors. Descend only where
 * an answer value can occur. Real handles of other kinds remain opaque,
 * and a mismatch on another field can settle an undecided comparison. */
int tm_answers_equal(CettaLibraryContext *context, Arena *arena, Bindings *caller,
    Atom *left, Atom *right, bool *equal) {
    typedef struct Frame {
        Atom *l, *r;
        CettaExprIndex next;
        uint64_t begun;
        struct Frame *parent;
    } Frame;
    AtomPairMemory memory = {0};
    Frame *stack = NULL;
    int status = 1;
    *equal = false;
    for (;;) {
        if (left == right || left->kind != ATOM_EXPR || right->kind != ATOM_EXPR ||
            (!may_hold_answer(left) && !may_hold_answer(right))) {
            if (!atom_eq(left, right)) goto different;
        } else if (tm_handle_value(left) || tm_handle_value(right)) {
            if (!tm_handle_value(left) || !tm_handle_value(right)) goto different;
            if (!atom_eq(left, right)) {
                TmAnswers *a = tm_answers_get(context, left), *b = tm_answers_get(context, right);
                if (!a || !b) goto different;
                bool same;
                int decided = answer_sets_equal(context, arena, caller, a, b, &same);
                if (decided < 0) { status = -1; break; }
                if (!decided) status = 0;
                else if (!same) goto different;
            }
        } else if (left->expr.len != right->expr.len) {
            goto different;
        } else if (left->expr.len && !atom_pair_memory_knows(&memory, atom_pair(left, right))) {
            Frame *frame = arena_alloc(arena, sizeof *frame);
            if (!frame) { status = -1; break; }
            *frame = (Frame){left, right, 0, atom_pair_memory_begin(&memory, left->expr.len), stack};
            stack = frame;
        }
        while (stack && stack->next == stack->l->expr.len) {
            atom_pair_memory_finish(&memory, atom_pair(stack->l, stack->r), stack->begun);
            stack = stack->parent;
        }
        if (!stack) { *equal = status > 0; break; }
        left = stack->l->expr.elems[stack->next];
        right = stack->r->expr.elems[stack->next++];
    }
    atom_pair_memory_end(&memory);
    return status;
different:
    atom_pair_memory_end(&memory);
    return 1;
}

int tm_answers_canonical_order(CettaLibraryContext *context, Arena *arena,
    const TmAnswers *answers, CettaIndex *order) {
    CettaCount count = answers->bank.len;
    if (!count) return 1;
    if (count > INT64_MAX || count > SIZE_MAX / sizeof(Atom *)) return -1;
    Atom **keys = arena_alloc(arena, count * sizeof *keys);
    if (!keys) return -1;
    for (CettaIndex i = 0; i < count; ++i) {
        bool unorderable = false;
        TmOrderKey policy = {.context = context, .answers = answers, .unorderable = &unorderable};
        Atom *key = order_record_key(arena, &policy, answer_bank_get(&answers->bank, i));
        if (!key) return unorderable ? 0 : -1;
        Atom *ordinal = atom_int(arena, (int64_t)i);
        keys[i] = ordinal ? atom_expr2(arena, key, ordinal) : NULL;
        if (!keys[i]) return -1;
    }
    Atom *list = atom_expr(arena, keys, count);
    Atom *sorted = list ? cetta_term_msort_structural(arena, list) : NULL;
    if (!sorted) return -1;
    for (CettaIndex i = 0; i < count; ++i)
        order[i] = (CettaIndex)sorted->expr.elems[i]->expr.elems[1]->ground.ival;
    return 1;
}
