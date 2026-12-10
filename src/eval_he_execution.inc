/* How collected values flow through bodies (he_raw_flow_walk).  A
 * collection's tuple and the set operations' results are returned as they
 * are, where every other value HE computes is evaluated; HE evaluates such a
 * value again wherever a binder instantiates it into syntax it evaluates. */
typedef struct {
    /* A collected value is read where HE evaluates it again. */
    bool raw_read;
    /* A call's value is read so: collected, if some head answers one. */
    bool call_read;
    /* Some body answers a collected value. */
    bool raw_tail;
    /* A set operation takes a literal HE would evaluate further. */
    bool raw_literal;
} HeRawFlowFlags;

/* Whether a collected value can reach a reader that evaluates it again. */
static bool he_raw_flow_rereads(const HeRawFlowFlags *flow) {
    return flow->raw_read || (flow->raw_tail && flow->call_read);
}

/* The structural eager adapter qualifies source before allocating a search
 * episode. Its equation and return policies are independent of PeTTa's source
 * translation. Admitted effects still execute at their native host owner. */
typedef struct {
    Atom **terms;
    size_t length, capacity;
    /* The expressions already queued: what a term contributes is the same
     * wherever it occurs, so a subterm a value shares is judged once. */
    AtomVisitSet queued;
    bool queued_fault;
    SymbolId *heads;
    size_t head_count, head_capacity;
    Space *space;
    Arena *arena;
    bool open_root;
    /* Streaming: answers may leave before the producer completes, so the
     * closure must produce neither Empty nor an error, which HE's completed
     * frontier would remove beside a success. */
    bool stream;
    /* Whether the closure admitted holds an effect. */
    bool effects;
    bool native_resource_operations;
    unsigned native_contracts;
    /* Whether it queries a space, and whether it unifies a pattern other
     * than a variable with a value that may be open: a stored atom with
     * variables can give a stuck call whose fresh variable such a pattern
     * binds, which HE evaluates again and the machine reads as computed. */
    bool queries;
    bool structured_binder;
    /* Whether some equation body has a variable that neither its head nor a
     * binder within the body binds: a call can answer with it unbound. */
    bool fresh_variables;
    /* Whether some equation body reads, outside a match, a variable that the
     * match's pattern binds (he_match_bindings_escape), and whether a body
     * that introduces a variable also collects alternatives. */
    bool match_bindings_escape;
    bool collected_fresh;
    /* Whether some equation body lacks the shape under which the compiled
     * machine, raising HE's errors, keeps HE's order (he_body_raise_shaped). */
    bool raise_unshaped;
    /* Whether a typed call runs at the host's dispatch boundary
     * (he_dispatch_host_mode). */
    bool typed_dispatch;
    /* How the bodies' collected values flow. */
    HeRawFlowFlags raw_flow;
} HeExecutionAdmission;

/* Program revisions cover Space contents. Library/profile capabilities and
 * symbol-table instances are a separate authority boundary, including for
 * negative decisions. Entries carry a non-reused generation; context switches
 * never free a table that a reentrant caller might still borrow. */
typedef struct {
    const CettaLibraryContext *library;
    const CettaProfile *profile;
    uint64_t features;
    uint64_t symbols;
    bool valid;
} HeExecutionAuthority;

static _Thread_local HeExecutionAuthority g_he_execution_authority;

static _Thread_local uint64_t g_he_execution_authority_epoch;
static _Thread_local bool g_he_execution_authority_exhausted;

static uint64_t he_execution_authority_generation(void) {
    HeExecutionAuthority current = {
        .library = g_library_context,
        .profile = g_library_context ? g_library_context->session.profile : NULL,
        .features = g_library_context ? g_library_context->active_mask : 0u,
        .symbols = g_symbols ? symbol_table_instance_id(g_symbols) : 0u,
        .valid = true,
    };
    const HeExecutionAuthority *previous = &g_he_execution_authority;
    if (previous->valid && previous->library == current.library &&
        previous->profile == current.profile &&
        previous->features == current.features &&
        previous->symbols == current.symbols)
        return g_he_execution_authority_epoch;
    if (!g_he_execution_authority_exhausted) {
        if (g_he_execution_authority_epoch == UINT64_MAX) {
            g_he_execution_authority_exhausted = true;
            g_he_execution_authority_epoch = 0u;
        } else {
            g_he_execution_authority_epoch++;
        }
    }
    g_he_execution_authority = current;
    return g_he_execution_authority_epoch;
}

/* The admission of a head's equation closure, valid while the space's
 * program (its equations and declarations) is unchanged. */
typedef struct {
    SymbolId head;
    bool open_root;
    bool stream;
    bool admitted;
    /* An admitted closure that may hold an effect (the whole walk that
     * admitted it, conservatively). */
    bool effects;
    bool native_resource_operations;
    unsigned native_contracts;
    /* It queries a space, and it unifies a pattern other than a variable
     * with a value that may be open (see he_execution_source_admitted). */
    bool queries;
    bool structured_binder;
    /* Some equation body has a variable no binder binds, and some reads a
     * match pattern's variable outside the match. */
    bool fresh_variables;
    bool match_bindings_escape;
    /* A body introduces a variable and collects alternatives. */
    bool collected_fresh;
    /* Some body lacks the shape he_body_raise_shaped describes. */
    bool raise_unshaped;
    /* A typed call in the closure runs at the dispatch boundary. */
    bool typed_dispatch;
    HeRawFlowFlags raw_flow;
    SpaceTheoryToken token;
    uint64_t authority;
} HeClosureDecision;

#define HE_CLOSURE_DECISIONS 256u

static HeClosureDecision *he_closure_decision_slot(SymbolId head,
    bool open_root, bool stream) {
    HeClosureDecision *decisions = he_admission_cache(
        &g_he_admission_caches.closure_decisions,
        sizeof(HeClosureDecision) * HE_CLOSURE_DECISIONS);
    uint32_t index = (uint32_t)((((uint64_t)head << 2) | (stream << 1) |
        open_root) * 2654435761u) % HE_CLOSURE_DECISIONS;
    return &decisions[index];
}

static const HeClosureDecision *he_closure_decision_find(Space *space,
    SymbolId head, bool open_root, bool stream) {
    uint64_t authority = he_execution_authority_generation();
    HeClosureDecision *slot = he_closure_decision_slot(head, open_root, stream);
    return authority && slot->authority == authority && slot->head == head &&
        slot->open_root == open_root && slot->stream == stream &&
        slot->token.space == space && space_theory_token_is_current(slot->token)
        ? slot : NULL;
}

static void he_closure_decision_record(Space *space, SymbolId head,
    bool open_root, bool stream, bool admitted,
    const HeExecutionAdmission *admission) {
    uint64_t authority = he_execution_authority_generation();
    HeClosureDecision *slot = he_closure_decision_slot(head, open_root, stream);
    *slot = (HeClosureDecision){.head = head, .open_root = open_root,
        .stream = stream, .admitted = admitted,
        .effects = admitted && admission->effects,
        .native_resource_operations = admitted && admission->native_resource_operations,
        .native_contracts = admitted ? admission->native_contracts : 0u,
        .queries = admitted && admission->queries,
        .structured_binder = admitted && admission->structured_binder,
        .fresh_variables = admitted && admission->fresh_variables,
        .match_bindings_escape = admitted && admission->match_bindings_escape,
        .collected_fresh = admitted && admission->collected_fresh,
        .raise_unshaped = admitted && admission->raise_unshaped,
        .typed_dispatch = admitted && admission->typed_dispatch,
        .raw_flow = admitted ? admission->raw_flow : (HeRawFlowFlags){0},
        .token = space_theory_token(space), .authority = authority};
}

static bool he_stream_head_total(Space *space, SymbolId head,
                                 CettaExprLen arity);

static bool he_execution_intrinsic(SymbolId head) {
    return head == g_builtin_syms.let || head == g_builtin_syms.if_text ||
        head == g_builtin_syms.op_plus || head == g_builtin_syms.op_minus ||
        head == g_builtin_syms.op_mul || head == g_builtin_syms.op_div ||
        head == g_builtin_syms.op_mod || head == g_builtin_syms.op_eq ||
        head == g_builtin_syms.op_lt || head == g_builtin_syms.op_gt ||
        head == g_builtin_syms.op_le || head == g_builtin_syms.op_ge ||
        head == g_builtin_syms.empty_form;
}

static bool he_execution_type_name(Atom *type, const char *name) {
    return type && type->kind == ATOM_SYMBOL &&
        strcmp(atom_name_cstr(type), name) == 0;
}

/* A native nullary constructor has its own source contract. Allocation is
 * an effect even when its result is discarded; the shared machine must call
 * the ordinary constructor exactly once and may never retry a pure run. */
typedef struct {
    SpaceTheoryToken token;
    const CettaLibraryContext *library;
    const CettaProfile *profile;
    uint64_t symbols;
    uint64_t features;
    bool kinds;
    bool valid;
    bool admitted;
} HeNewSpaceContract;

static _Thread_local HeNewSpaceContract g_he_new_space_contract;

static bool he_native_new_space_shape(const Atom *source) {
    return source && source->kind == ATOM_EXPR && source->expr.len == 1u &&
        atom_is_symbol_id(source->expr.elems[0], g_builtin_syms.new_space);
}

static bool he_native_new_space_contract_current(Space *space) {
    const HeNewSpaceContract *contract = &g_he_new_space_contract;
    return space && g_library_context && contract->valid &&
        contract->library == g_library_context &&
        contract->profile == g_library_context->session.profile &&
        contract->features == g_library_context->active_mask &&
        contract->symbols == symbol_table_instance_id(g_symbols) &&
        contract->kinds == active_builtin_allowed("new-space-kind") &&
        space_theory_token_matches_live_space(contract->token, space);
}

static bool he_shared_native_new_space_ready(Space *space,
                                             const Atom *source) {
    return he_native_new_space_shape(source) &&
        he_native_new_space_contract_current(space) &&
        g_he_new_space_contract.admitted;
}

static bool he_native_new_space_admitted(Space *space, Arena *arena,
                                          const Atom *source) {
    if (!he_native_new_space_shape(source) || !space || !arena ||
        !g_library_context)
        return false;
    if (he_native_new_space_contract_current(space))
        return g_he_new_space_contract.admitted;
    HeNewSpaceContract contract = {
        .token = space_theory_token(space), .library = g_library_context,
        .profile = g_library_context->session.profile,
        .symbols = symbol_table_instance_id(g_symbols),
        .features = g_library_context->active_mask,
        .kinds = active_builtin_allowed("new-space-kind"), .valid = true,
    };
    bool admitted = active_builtin_allowed("new-space") &&
        !eval_space_has_equations(space, g_builtin_syms.new_space);
    Atom **types = NULL;
    uint32_t count = admitted ? eval_get_atom_types_profiled(space, arena,
        source->expr.elems[0], &types) : 0u;
    unsigned mask = 0u;
    for (uint32_t i = 0u; admitted && i < count; i++) {
        Atom *type = types[i];
        if (!is_function_type(type) || type->expr.len < 2u ||
            type->expr.len > 4u ||
            !he_execution_type_name(type->expr.elems[type->expr.len - 1u],
                                     "SpaceType")) {
            admitted = false;
            break;
        }
        CettaExprLen arity = type->expr.len - 2u;
        unsigned bit = 1u << arity;
        admitted = (mask & bit) == 0u;
        for (CettaExprIndex j = 1u; admitted && j <= arity; j++)
            admitted = he_execution_type_name(type->expr.elems[j], "Atom");
        mask |= bit;
    }
    free(types);
    contract.admitted = admitted && mask == (contract.kinds ? 7u : 1u);
    g_he_new_space_contract = contract;
    return contract.admitted;
}

/* State construction stores its operand as syntax, after the native host's
 * type observation. It must supersede PeTTa's data-wrapper form without
 * evaluating the operand on the machine or making allocation retryable. */
typedef struct {
    SpaceTheoryToken token;
    const CettaLibraryContext *library;
    const CettaProfile *profile;
    uint64_t symbols;
    uint64_t features;
    bool valid;
    bool admitted;
} HeNewStateContract;

static _Thread_local HeNewStateContract g_he_new_state_contract;

static bool he_native_new_state_shape(const Atom *source) {
    return source && source->kind == ATOM_EXPR && source->expr.len == 2u &&
        atom_is_symbol_id(source->expr.elems[0], g_builtin_syms.new_state);
}

static bool he_native_new_state_contract_current(Space *space) {
    const HeNewStateContract *contract = &g_he_new_state_contract;
    return space && g_library_context && contract->valid &&
        contract->library == g_library_context &&
        contract->profile == g_library_context->session.profile &&
        contract->features == g_library_context->active_mask &&
        contract->symbols == symbol_table_instance_id(g_symbols) &&
        space_theory_token_matches_live_space(contract->token, space);
}

static bool he_shared_native_new_state_ready(Space *space,
                                             const Atom *source) {
    return he_native_new_state_shape(source) &&
        he_native_new_state_contract_current(space) &&
        g_he_new_state_contract.admitted;
}

static bool he_native_new_state_admitted(Space *space, Arena *arena,
                                          const Atom *source) {
    if (!he_native_new_state_shape(source) || !space || !arena ||
        !g_library_context)
        return false;
    if (he_native_new_state_contract_current(space))
        return g_he_new_state_contract.admitted;
    HeNewStateContract contract = {
        .token = space_theory_token(space), .library = g_library_context,
        .profile = g_library_context->session.profile,
        .symbols = symbol_table_instance_id(g_symbols),
        .features = g_library_context->active_mask, .valid = true,
    };
    bool admitted = active_builtin_allowed("new-state") &&
        !eval_space_has_equations(space, g_builtin_syms.new_state);
    Atom **types = NULL;
    uint32_t count = admitted ? eval_get_atom_types_profiled(space, arena,
        source->expr.elems[0], &types) : 0u;
    admitted = admitted && count == 1u && is_function_type(types[0]) &&
        types[0]->expr.len == 3u;
    if (admitted) {
        Atom *input = types[0]->expr.elems[1];
        Atom *output = types[0]->expr.elems[2];
        admitted = input->kind == ATOM_VAR && output->kind == ATOM_EXPR &&
            output->expr.len == 2u &&
            he_execution_type_name(output->expr.elems[0], "StateMonad") &&
            output->expr.elems[1]->kind == ATOM_VAR &&
            var_id_eq(input->var_id, output->expr.elems[1]->var_id);
    }
    free(types);
    contract.admitted = admitted;
    g_he_new_state_contract = contract;
    return admitted;
}

/* A ready reference variable names one value at this source boundary. The
 * native host still resolves/checks the reference before demanding the new
 * value; no machine-side argument evaluation or named-state dispatch occurs. */
static _Thread_local HeNewStateContract g_he_state_write_contract;
static bool he_execution_atom_holds_resource(Atom *atom);

static bool he_native_state_write_shape(const Atom *source) {
    return source && source->kind == ATOM_EXPR && source->expr.len == 3u &&
        atom_is_symbol_id(source->expr.elems[0],
                           g_builtin_syms.change_state_bang);
}

static bool he_native_state_write_contract_current(Space *space) {
    const HeNewStateContract *contract = &g_he_state_write_contract;
    return space && g_library_context && contract->valid &&
        contract->library == g_library_context &&
        contract->profile == g_library_context->session.profile &&
        contract->features == g_library_context->active_mask &&
        contract->symbols == symbol_table_instance_id(g_symbols) &&
        space_theory_token_matches_live_space(contract->token, space);
}

static bool he_shared_native_state_write_ready(Space *space,
                                               const Atom *source) {
    /* Admission checks written operand roles. Here the machine has applied
     * its bindings, so the reference may also be an invalid value whose
     * native type error must be preserved by the same host boundary. */
    return he_native_state_write_shape(source) &&
        he_native_state_write_contract_current(space) &&
        g_he_state_write_contract.admitted;
}

static bool he_native_state_write_admitted(Space *space, Arena *arena,
                                            const Atom *source) {
    if (!he_native_state_write_shape(source) || !space || !arena ||
        !g_library_context || source->expr.elems[1]->kind != ATOM_VAR)
        return false;
    Atom *value = source->expr.elems[2];
    /* Computed or structured operands retain the canonical region. A
     * variable is handed to the native evaluator with its actual binding. */
    if (value->kind == ATOM_EXPR || he_execution_atom_holds_resource(value) ||
        (value->kind == ATOM_SYMBOL &&
         (eval_space_has_equations(space, value->sym_id) ||
          is_grounded_op(value->sym_id) ||
          (symbol_id_is_builtin(value->sym_id) &&
           !he_execution_type_name(value, "True") &&
           !he_execution_type_name(value, "False")))))
        return false;
    if (he_native_state_write_contract_current(space))
        return g_he_state_write_contract.admitted;
    HeNewStateContract contract = {
        .token = space_theory_token(space), .library = g_library_context,
        .profile = g_library_context->session.profile,
        .symbols = symbol_table_instance_id(g_symbols),
        .features = g_library_context->active_mask, .valid = true,
    };
    bool admitted = active_builtin_allowed("change-state!") &&
        !eval_space_has_equations(space, g_builtin_syms.change_state_bang);
    Atom **types = NULL;
    uint32_t count = admitted ? eval_get_atom_types_profiled(space, arena,
        source->expr.elems[0], &types) : 0u;
    admitted = admitted && count == 1u && is_function_type(types[0]) &&
        types[0]->expr.len == 4u;
    if (admitted) {
        Atom *input = types[0]->expr.elems[1];
        Atom *value_type = types[0]->expr.elems[2];
        Atom *output = types[0]->expr.elems[3];
        admitted = value_type->kind == ATOM_VAR &&
            input->kind == ATOM_EXPR && input->expr.len == 2u &&
            he_execution_type_name(input->expr.elems[0], "StateMonad") &&
            input->expr.elems[1]->kind == ATOM_VAR &&
            var_id_eq(input->expr.elems[1]->var_id, value_type->var_id) &&
            output->kind == ATOM_EXPR && output->expr.len == 2u &&
            he_execution_type_name(output->expr.elems[0], "StateMonad") &&
            output->expr.elems[1]->kind == ATOM_VAR &&
            var_id_eq(output->expr.elems[1]->var_id, value_type->var_id);
    }
    free(types);
    contract.admitted = admitted;
    g_he_state_write_contract = contract;
    return admitted;
}

/* A suspended work owns its source admission, but not a TLS cache entry.
 * Reestablish only its used native authorities before another step. These
 * are signature inquiries; none of these constructed calls is executed. */
static bool he_native_contracts_rearm(Space *space, Arena *arena,
                                      unsigned contracts) {
    if (contracts & ~7u) return false;
    if ((contracts & 1u) && !he_native_new_space_contract_current(space)) {
        Atom *head = atom_symbol_id(arena, g_builtin_syms.new_space);
        if (!head || !he_native_new_space_admitted(space, arena, atom_expr(arena, &head, 1u)))
            return false;
    }
    if ((contracts & 2u) && !he_native_new_state_contract_current(space)) {
        Atom *source = atom_expr2(arena, atom_symbol_id(arena, g_builtin_syms.new_state),
                                  atom_int(arena, 0));
        if (!source || !he_native_new_state_admitted(space, arena, source)) return false;
    }
    if ((contracts & 4u) && !he_native_state_write_contract_current(space)) {
        Atom *source = atom_expr3(arena,
            atom_symbol_id(arena, g_builtin_syms.change_state_bang),
            atom_var(arena, "__he_native_rearm_reference"), atom_int(arena, 0));
        if (!source || !he_native_state_write_admitted(space, arena, source)) return false;
    }
    return (!(contracts & 1u) || g_he_new_space_contract.admitted) &&
        (!(contracts & 2u) || g_he_new_state_contract.admitted) &&
        (!(contracts & 4u) || g_he_state_write_contract.admitted);
}

static bool he_execution_intrinsic_signatures(HeExecutionAdmission *admission,
                                             SymbolId head) {
    Atom **types = NULL;
    uint32_t count = eval_get_atom_types_profiled(admission->space,
        admission->arena, atom_symbol_id(admission->arena, head), &types);
    unsigned mask = 0u;
    bool admitted = true;
    for (uint32_t index = 0u; admitted && index < count; index++) {
        Atom *type = types[index];
        unsigned bit = 0u;
        if (head == g_builtin_syms.empty_form &&
            atom_is_symbol_id(type, g_builtin_syms.undefined_type)) {
            bit = 1u;
        } else if (!is_function_type(type)) {
            admitted = false;
        } else if (head == g_builtin_syms.empty_form) {
            admitted = type->expr.len == 2u &&
                he_execution_type_name(type->expr.elems[1], "Atom");
            bit = 1u;
        } else {
            admitted = (type->expr.len == 4u || type->expr.len == 5u) &&
                he_execution_type_name(type->expr.elems[1], "Bool") &&
                he_execution_type_name(type->expr.elems[2], "Atom");
            if (admitted && type->expr.len == 4u) {
                admitted = atom_is_symbol_id(type->expr.elems[3],
                    g_builtin_syms.undefined_type);
                bit = 1u;
            } else if (admitted) {
                admitted = he_execution_type_name(type->expr.elems[3], "Atom") &&
                    type->expr.elems[4]->kind == ATOM_VAR;
                bit = 2u;
            }
        }
        admitted = admitted && bit && !(mask & bit);
        mask |= bit;
    }
    free(types);
    return admitted && mask == (head == g_builtin_syms.empty_form ? 1u : 3u);
}

/* A tuple headed by a number, string or truth value meets an equation only
 * through a left side without a head symbol. With none visible it is data,
 * whose elements evaluate as a constructor's do. */
static bool he_execution_scalar_head_inert(Space *space, Atom *term) {
    Atom *head = term->expr.elems[0];
    if (!head || head->kind != ATOM_GROUNDED)
        return false;
    switch (head->ground.gkind) {
    case GV_INT: case GV_FLOAT: case GV_BOOL: case GV_STRING:
    case GV_BIGINT: case GV_RATIONAL:
        return !space_equations_may_match_unnamed_head(space);
    default:
        return false;
    }
}

/* A registry entry or a thread-local resource refuses the closure. The walk
 * visits every element of an expression except its head symbol and a let's
 * pattern, which are judged here; a match over the evaluation space, its
 * space included, was admitted before this test. */
static bool he_execution_atom_holds_resource(Atom *atom) {
    return atom_has_registry_refs(atom) ||
        hyperpose_atom_has_thread_local_resource(atom);
}

static bool he_execution_term_holds_resource(Atom *term) {
    if (term->kind != ATOM_EXPR || !term->expr.len)
        return he_execution_atom_holds_resource(term);
    Atom *head = term->expr.elems[0];
    if (head->kind == ATOM_SYMBOL && he_execution_atom_holds_resource(head))
        return true;
    return atom_head_symbol_id(term) == g_builtin_syms.let &&
        term->expr.len > 1u &&
        he_execution_atom_holds_resource(term->expr.elems[1]);
}

/* Collections of completed values: a collapse's tuple, a superpose's items,
 * and the set operations over tuples. A streamed closure keeps them on the
 * canonical owner, since a superposed error or Empty, or a set operation's
 * argument fault, would reach a consumer before completion removes it. */
static bool he_execution_collection(SymbolId head) {
    return eval_is_reify_head(head) || head == g_builtin_syms.superpose ||
        head == g_builtin_syms.unique_atom || head == g_builtin_syms.union_atom ||
        head == g_builtin_syms.subtraction_atom ||
        head == g_builtin_syms.intersection_atom;
}

/* Conditions whose value is True, False, or the comparison left unreduced
 * (an argument that is not a number), which leaves the `if` call itself. */
static bool he_execution_condition_head(SymbolId head) {
    return head == g_builtin_syms.op_eq || head == g_builtin_syms.op_lt ||
        head == g_builtin_syms.op_gt || head == g_builtin_syms.op_le ||
        head == g_builtin_syms.op_ge;
}

/* Data with a symbol head that is not a rule or declaration form. */
static bool he_execution_effect_atom_plain(Atom *atom) {
    SymbolId head = atom_head_symbol_id(atom);
    return atom && atom->kind == ATOM_EXPR && head != SYMBOL_ID_NONE &&
        !space_theory_is_theory_head(head);
}

static bool he_execution_push(HeExecutionAdmission *admission, Atom *term) {
    if (term && term->kind == ATOM_EXPR && term->expr.len > 1u &&
        !admission->queued_fault &&
        !atom_visit_set_add(&admission->queued, term,
                                 &admission->queued_fault) &&
        !admission->queued_fault)
        return true;
    if (admission->length == admission->capacity) {
        size_t capacity = admission->capacity ? admission->capacity * 2u : 64u;
        if (capacity < admission->capacity || capacity > SIZE_MAX / sizeof(Atom *))
            return false;
        Atom **terms = cetta_realloc(admission->terms, capacity * sizeof(Atom *));
        if (!terms) return false;
        admission->terms = terms;
        admission->capacity = capacity;
    }
    admission->terms[admission->length++] = term;
    return true;
}

static bool he_execution_primitive_signature(HeExecutionAdmission *admission,
                                             SymbolId head) {
    Atom **types = NULL;
    uint32_t count = eval_get_atom_types_profiled(admission->space,
        admission->arena, atom_symbol_id(admission->arena, head), &types);
    bool admitted = count == 1u && is_function_type(types[0]) &&
        types[0]->expr.len == 4u;
    if (admitted) {
        Atom **parts = types[0]->expr.elems;
        if (head == g_builtin_syms.op_eq) {
            admitted = parts[1]->kind == ATOM_VAR &&
                parts[2]->kind == ATOM_VAR &&
                var_id_eq(parts[1]->var_id, parts[2]->var_id) &&
                he_execution_type_name(parts[3], "Bool");
        } else {
            bool arithmetic = head == g_builtin_syms.op_plus ||
                head == g_builtin_syms.op_minus ||
                head == g_builtin_syms.op_mul ||
                head == g_builtin_syms.op_div || head == g_builtin_syms.op_mod;
            admitted = he_execution_type_name(parts[1], "Number") &&
                he_execution_type_name(parts[2], "Number") &&
                he_execution_type_name(parts[3], arithmetic ? "Number" : "Bool");
        }
    }
    free(types);
    return admitted;
}

/* Recognize the structural contracts, including every physical occurrence.
 * An additional, reordered, or altered equation is not silently ignored. */
static bool he_execution_intrinsic_equations(Space *space, SymbolId head) {
    if ((eval_admitted_rule_forms() & CETTA_RULE_SYNTAX_DIRECTIONAL) &&
        space_directional_rules_may_match_known_head(space, head)) return false;
    if (__builtin_expect(space_may_have_equational_aliases(space), 0) &&
        (eval_admitted_rule_forms() & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
        space_alias_head_affected_slow(space, head)) return false;
    SpaceEquationCursor cursor;
    SpaceTheoryView theory = space_theory_view_borrow(space);
    if (!space_theory_view_open_equation_cursor(&theory, head, &cursor))
        return false;
    unsigned mask = 0u;
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            break;
        SpaceEquationOccurrence occurrence;
        if (step != SPACE_EQUATION_CURSOR_ITEM ||
            !space_rule_occurrence_resolve(id, eval_admitted_rule_forms(), &occurrence))
            return false;
        Atom *lhs = occurrence.lhs;
        Atom *rhs = occurrence.rhs;
        if (!lhs || lhs->kind != ATOM_EXPR || !lhs->expr.len ||
            atom_head_symbol_id(lhs) != head)
            return false;
        unsigned bit;
        if (head == g_builtin_syms.empty_form) {
            if (lhs->expr.len != 1u || !atom_is_legacy_empty_sentinel(rhs))
                return false;
            bit = 1u;
        } else {
            bool truth = false;
            if ((lhs->expr.len != 3u && lhs->expr.len != 4u) ||
                !petta_semantics_truth_value(lhs->expr.elems[1], &truth) ||
                lhs->expr.elems[2]->kind != ATOM_VAR ||
                (lhs->expr.len == 4u &&
                 lhs->expr.elems[3]->kind != ATOM_VAR))
                return false;
            bit = lhs->expr.len == 3u ? (truth ? 1u : 2u) : (truth ? 4u : 8u);
            if (lhs->expr.len == 3u && !truth) {
                if (!atom_is_computation_zero_form(rhs))
                    return false;
            } else if (!rhs || rhs->kind != ATOM_VAR ||
                       !var_id_eq(rhs->var_id, lhs->expr.elems[truth ? 2u : 3u]->var_id)) {
                return false;
            }
        }
        if (mask & bit)
            return false;
        mask |= bit;
    }
    return mask == (head == g_builtin_syms.empty_form ? 1u : 15u);
}

static bool he_binding_order_holds(Space *space, const Atom *head,
                                   const Atom *body, bool *structured_out);

static bool he_equation_introduces_variables(const Atom *lhs,
                                             const Atom *rhs);
static bool he_match_bindings_escape(const Atom *lhs, const Atom *rhs);
static bool he_term_collects(const Atom *term, uint32_t depth);
static void he_raw_flow_body(Space *space, const Atom *body, bool tail,
                             HeRawFlowFlags *out);

static void he_raw_flow_merge(HeRawFlowFlags *into,
                              const HeRawFlowFlags *from) {
    into->raw_read |= from->raw_read;
    into->call_read |= from->call_read;
    into->raw_tail |= from->raw_tail;
    into->raw_literal |= from->raw_literal;
}

/* Heads whose single answer is being decided (he_head_single_answer_in). */
typedef struct {
    SymbolId *heads;
    size_t len, cap;
} HeSingleAnswerScope;

static bool he_head_single_answer_in(Space *space, SymbolId head,
                                     HeSingleAnswerScope *scope,
                                     uint32_t depth);

/* Whether evaluating `term` gives at most one answer.  A superpose, a
 * match or a space's atoms may give several; a collection gives one tuple,
 * the atom an add-atom or a remove-atom stores is not evaluated, and a
 * value gives itself.  A binder, a branch and an intrinsic give one answer
 * from single parts, and a call of a head with equations does when the
 * head answers once (he_head_single_answer_in).  Past the depth bound it
 * answers no. */
static bool he_term_single_answer_in(Space *space, const Atom *term,
                                     HeSingleAnswerScope *scope,
                                     uint32_t depth) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u)
        return true;
    if (depth >= 256u)
        return false;
    const Atom *head = term->expr.elems[0];
    CettaExprLen len = term->expr.len;
    SymbolId id = head->kind == ATOM_SYMBOL ? head->sym_id : SYMBOL_ID_NONE;
    if (eval_is_reify_head(id) || id == g_builtin_syms.quote ||
        id == g_builtin_syms.add_atom || id == g_builtin_syms.remove_atom)
        return true;
    if (id == g_builtin_syms.superpose || id == g_builtin_syms.match ||
        id == g_builtin_syms.get_atoms)
        return false;
    if (id == g_builtin_syms.let && len == 4u)
        return he_term_single_answer_in(space, term->expr.elems[2], scope,
                                        depth + 1u) &&
            he_term_single_answer_in(space, term->expr.elems[3], scope,
                                     depth + 1u);
    if (id == g_builtin_syms.let_star && len == 3u) {
        const Atom *bindings = term->expr.elems[1];
        if (bindings->kind != ATOM_EXPR)
            return false;
        for (CettaExprIndex index = 0u; index < bindings->expr.len; index++) {
            const Atom *binding = bindings->expr.elems[index];
            if (binding->kind != ATOM_EXPR || binding->expr.len != 2u ||
                !he_term_single_answer_in(space, binding->expr.elems[1],
                                          scope, depth + 1u))
                return false;
        }
        return he_term_single_answer_in(space, term->expr.elems[2], scope,
                                        depth + 1u);
    }
    if (id == g_builtin_syms.case_text && len == 3u) {
        const Atom *branches = term->expr.elems[2];
        if (branches->kind != ATOM_EXPR ||
            !he_term_single_answer_in(space, term->expr.elems[1], scope,
                                      depth + 1u))
            return false;
        for (CettaExprIndex index = 0u; index < branches->expr.len; index++) {
            const Atom *branch = branches->expr.elems[index];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u ||
                !he_term_single_answer_in(space, branch->expr.elems[1],
                                          scope, depth + 1u))
                return false;
        }
        return true;
    }
    if (id != SYMBOL_ID_NONE && !he_execution_intrinsic(id) &&
        eval_space_has_equations(space, id) &&
        !he_head_single_answer_in(space, id, scope, depth + 1u))
        return false;
    for (CettaExprIndex index = id != SYMBOL_ID_NONE ? 1u : 0u;
         index < len; index++) {
        if (!he_term_single_answer_in(space, term->expr.elems[index], scope,
                                      depth + 1u))
            return false;
    }
    return true;
}

/* Whether every call of `head` gives at most one answer: it has one
 * equation, whose head's arguments are distinct variables, so a call of its
 * arity takes that equation and any other call is its own value, and the
 * equation's body gives at most one answer.  A head whose answer is being
 * decided counts as single where it recurs, which holds by induction on the
 * evaluation; only the outermost decision is kept, once per program
 * revision, since an inner one may rest on an assumption that fails. */
typedef struct {
    SymbolId head;
    bool single;
    SpaceTheoryToken token;
    uint64_t authority;
} HeSingleAnswerDecision;

#define HE_SINGLE_ANSWER_DECISIONS 256u

static bool he_head_single_answer_in(Space *space, SymbolId head,
                                     HeSingleAnswerScope *scope,
                                     uint32_t depth) {
    uint64_t authority = he_execution_authority_generation();
    HeSingleAnswerDecision *decisions = he_admission_cache(
        &g_he_admission_caches.single_answer_decisions,
        sizeof(HeSingleAnswerDecision) * HE_SINGLE_ANSWER_DECISIONS);
    HeSingleAnswerDecision *slot = &decisions[
        (uint32_t)((uint64_t)head * 2654435761u) % HE_SINGLE_ANSWER_DECISIONS];
    if (authority && slot->authority == authority && slot->head == head &&
        slot->token.space == space && space_theory_token_is_current(slot->token))
        return slot->single;
    for (size_t index = 0u; index < scope->len; index++)
        if (scope->heads[index] == head)
            return true;
    if (depth >= 256u)
        return false;
    SpaceEquationCursor cursor;
    SpaceTheoryView theory = space_theory_view_borrow(space);
    if (!space_theory_view_open_rule_cursor(
            &theory, head, eval_admitted_rule_forms(), &cursor))
        return false;
    const Atom *body = NULL;
    bool single = true;
    for (;;) {
        SpaceEquationOccurrence occurrence;
        SpaceEquationCursorStep step = space_rule_cursor_read(&cursor, &occurrence);
        if (step == SPACE_EQUATION_CURSOR_END)
            break;
        if (step != SPACE_EQUATION_CURSOR_ITEM || body ||
            !occurrence.lhs || occurrence.lhs->kind != ATOM_EXPR) {
            single = false;
            break;
        }
        const Atom *lhs = occurrence.lhs;
        for (CettaExprIndex i = 1u; single && i < lhs->expr.len; i++) {
            single = lhs->expr.elems[i]->kind == ATOM_VAR;
            for (CettaExprIndex j = 1u; single && j < i; j++)
                single = !var_id_eq(lhs->expr.elems[j]->var_id, lhs->expr.elems[i]->var_id);
        }
        body = occurrence.rhs;
    }
    if (single && body) {
        if (scope->len == scope->cap) {
            size_t capacity = scope->cap ? scope->cap * 2u : 8u;
            SymbolId *heads = cetta_realloc(scope->heads,
                                            capacity * sizeof(*scope->heads));
            if (!heads) return false;
            scope->heads = heads;
            scope->cap = capacity;
        }
        scope->heads[scope->len++] = head;
        single = he_term_single_answer_in(space, body, scope, depth + 1u);
        scope->len--;
    } else {
        single = false;
    }
    if (scope->len == 0u)
        *slot = (HeSingleAnswerDecision){.head = head, .single = single,
            .token = space_theory_token(space), .authority = authority};
    return single;
}

/* Whether evaluating `term` may give more than one answer
 * (he_term_single_answer_in, from no assumption).  The shared machine's
 * completion reads any call of a head with equations as one that may
 * (petta_machine_he_may_branch), which only completes more. */
static bool he_term_may_branch(Space *space, const Atom *term,
                               uint32_t depth) {
    HeSingleAnswerScope scope = {0};
    bool single = he_term_single_answer_in(space, term, &scope, depth);
    free(scope.heads);
    return !single;
}

/* Whether `term`, read where its value is consumed in place, keeps every
 * evaluation within it that may give more than one answer out of that
 * place: such an evaluation must not be there, and a collection within it
 * must itself be in shape. */
static bool he_answers_leave_in_tail(Space *space, const Atom *term,
                                     bool tail, uint32_t depth);

static bool he_value_in_place(Space *space, const Atom *term,
                              uint32_t depth) {
    return !he_term_may_branch(space, term, depth) &&
        he_answers_leave_in_tail(space, term, false, depth);
}

/* Whether each evaluation within `term` that may give more than one answer
 * runs where its answers leave the equation (`tail`) or where a collection
 * takes them.  HE completes every evaluation before its consumer reads it;
 * the compiled machine runs answers depth first.  The two orders differ
 * only where a consumer inside the equation runs between one producer's
 * answers: a let's value, a condition, a scrutinee, an argument, or a call
 * or a match whose value the body goes on to use.  Past the depth bound it
 * answers no. */
static bool he_answers_leave_in_tail(Space *space, const Atom *term,
                                     bool tail, uint32_t depth) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u)
        return true;
    if (depth >= 256u)
        return false;
    const Atom *head = term->expr.elems[0];
    SymbolId id = head->kind == ATOM_SYMBOL ? head->sym_id : SYMBOL_ID_NONE;
    CettaExprLen len = term->expr.len;
    if (eval_is_reify_head(id) && len == 2u)
        return he_answers_leave_in_tail(space, term->expr.elems[1], true,
                                        depth + 1u);
    if (id == g_builtin_syms.quote || id == g_builtin_syms.add_atom ||
        id == g_builtin_syms.remove_atom)
        return true;
    if (id == g_builtin_syms.let && len == 4u)
        return he_value_in_place(space, term->expr.elems[2], depth + 1u) &&
            he_answers_leave_in_tail(space, term->expr.elems[3], tail,
                                     depth + 1u);
    if (id == g_builtin_syms.let_star && len == 3u) {
        const Atom *bindings = term->expr.elems[1];
        if (bindings->kind != ATOM_EXPR)
            return false;
        for (CettaExprIndex index = 0u; index < bindings->expr.len; index++) {
            const Atom *binding = bindings->expr.elems[index];
            if (binding->kind != ATOM_EXPR || binding->expr.len != 2u ||
                !he_value_in_place(space, binding->expr.elems[1], depth + 1u))
                return false;
        }
        return he_answers_leave_in_tail(space, term->expr.elems[2], tail,
                                        depth + 1u);
    }
    if (id == g_builtin_syms.if_text && (len == 3u || len == 4u))
        return he_value_in_place(space, term->expr.elems[1], depth + 1u) &&
            he_answers_leave_in_tail(space, term->expr.elems[2], tail,
                                     depth + 1u) &&
            (len == 3u ||
             he_answers_leave_in_tail(space, term->expr.elems[3], tail,
                                      depth + 1u));
    if (id == g_builtin_syms.case_text && len == 3u) {
        const Atom *branches = term->expr.elems[2];
        if (!he_value_in_place(space, term->expr.elems[1], depth + 1u) ||
            branches->kind != ATOM_EXPR)
            return false;
        for (CettaExprIndex index = 0u; index < branches->expr.len; index++) {
            const Atom *branch = branches->expr.elems[index];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u ||
                !he_answers_leave_in_tail(space, branch->expr.elems[1], tail,
                                          depth + 1u))
                return false;
        }
        return true;
    }
    /* A match's template instances answer for the match. */
    if (id == g_builtin_syms.match && len == 4u)
        return tail && he_answers_leave_in_tail(space, term->expr.elems[3],
                                                true, depth + 1u);
    if (id == g_builtin_syms.superpose)
        return false;
    if (id != SYMBOL_ID_NONE && !he_execution_intrinsic(id) && !tail &&
        eval_space_has_equations(space, id) &&
        he_term_may_branch(space, term, depth))
        return false;
    for (CettaExprIndex index = id != SYMBOL_ID_NONE ? 1u : 0u;
         index < len; index++) {
        if (!he_value_in_place(space, term->expr.elems[index], depth + 1u))
            return false;
    }
    return true;
}

/* Whether `term` has only forms whose values the compiled machine, raising
 * HE's errors, gives as HE does: no case, which takes an error as a value,
 * and no superpose, whose alternatives HE runs in an order of its own.  A
 * collection's tuple, errors included, is as HE gives it: a run that
 * raises reads no collected value where HE would evaluate it again
 * (he_raw_flow_rereads).  Past the depth bound it answers no. */
static bool he_raise_forms_admitted(const Atom *term, uint32_t depth) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u)
        return true;
    if (depth >= 256u)
        return false;
    SymbolId id = atom_head_symbol_id(term);
    if (id == g_builtin_syms.quote)
        return true;
    if (id == g_builtin_syms.case_text || id == g_builtin_syms.superpose)
        return false;
    for (CettaExprIndex index = 0u; index < term->expr.len; index++)
        if (!he_raise_forms_admitted(term->expr.elems[index], depth + 1u))
            return false;
    return true;
}

/* Whether an equation body keeps HE's order on the compiled machine where
 * errors raise to the innermost collection (raises_he_errors): its answers
 * leave in tail (he_answers_leave_in_tail), and its forms are those
 * he_raise_forms_admitted takes. */
static bool he_body_raise_shaped(Space *space, const Atom *body) {
    return he_answers_leave_in_tail(space, body, true, 0u) &&
        he_raise_forms_admitted(body, 0u);
}

/* HE's library collection functions: `unique` collects its argument and
 * keeps each value's first occurrence, and `union`, `intersection` and
 * `subtraction` collect both arguments and combine them.  Each takes its
 * arguments unevaluated (Atom parameters) and returns the combined values
 * as alternatives.  Where `term` calls one whose only equation in the space
 * is the library's own,
 *   (= (f $a) (let $c (reify $a) (let $u (f-atom $c) (superpose $u))))
 * or its two-argument form, the aggregate is f-atom's head; otherwise none.
 * A program's own definition of the name keeps its meaning. */
static SymbolId he_library_stream_aggregate(Space *space, const Atom *term) {
    if (!space || !term || term->kind != ATOM_EXPR || term->expr.len < 2u ||
        term->expr.elems[0]->kind != ATOM_SYMBOL)
        return SYMBOL_ID_NONE;
    SymbolId head = term->expr.elems[0]->sym_id;
    uint32_t arity = (uint32_t)term->expr.len - 1u;
    SymbolId aggregate = SYMBOL_ID_NONE;
    switch (petta_semantics_form(head)) {
    case PETTA_FORM_STREAM_UNIQUE:
        aggregate = arity == 1u ? g_builtin_syms.unique_atom : SYMBOL_ID_NONE;
        break;
    case PETTA_FORM_STREAM_UNION:
        aggregate = arity == 2u ? g_builtin_syms.union_atom : SYMBOL_ID_NONE;
        break;
    case PETTA_FORM_STREAM_INTERSECTION:
        aggregate = arity == 2u ? g_builtin_syms.intersection_atom
                                : SYMBOL_ID_NONE;
        break;
    case PETTA_FORM_STREAM_SUBTRACTION:
        aggregate = arity == 2u ? g_builtin_syms.subtraction_atom
                                : SYMBOL_ID_NONE;
        break;
    default:
        break;
    }
    if (aggregate == SYMBOL_ID_NONE)
        return SYMBOL_ID_NONE;
    SpaceEquationCursor cursor;
    SpaceTheoryView theory = space_theory_view_borrow(space);
    if (!space_theory_view_open_rule_cursor(
            &theory, head, eval_admitted_rule_forms(), &cursor))
        return SYMBOL_ID_NONE;
    SpaceEquationOccurrence occurrence = {0};
    uint32_t count = 0u;
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            break;
        if (step != SPACE_EQUATION_CURSOR_ITEM || ++count > 1u ||
            !space_rule_occurrence_resolve(id, eval_admitted_rule_forms(),
                                           &occurrence))
            return SYMBOL_ID_NONE;
    }
    const Atom *lhs = occurrence.lhs;
    const Atom *rhs = occurrence.rhs;
    if (count != 1u || !lhs || lhs->kind != ATOM_EXPR ||
        lhs->expr.len != arity + 1u)
        return SYMBOL_ID_NONE;
    const Atom *params[2] = {NULL, NULL};
    for (uint32_t index = 0u; index < arity; index++) {
        params[index] = lhs->expr.elems[index + 1u];
        if (params[index]->kind != ATOM_VAR)
            return SYMBOL_ID_NONE;
    }
    if (arity == 2u && var_id_eq(params[0]->var_id, params[1]->var_id))
        return SYMBOL_ID_NONE;
    /* The collections bind in order, then the aggregate, then the emit. */
    const Atom *collected[2] = {NULL, NULL};
    const Atom *body = rhs;
    for (uint32_t index = 0u; index < arity; index++) {
        if (!body || body->kind != ATOM_EXPR || body->expr.len != 4u ||
            !atom_is_symbol_id(body->expr.elems[0], g_builtin_syms.let) ||
            body->expr.elems[1]->kind != ATOM_VAR)
            return SYMBOL_ID_NONE;
        const Atom *value = body->expr.elems[2];
        if (value->kind != ATOM_EXPR || value->expr.len != 2u ||
            !eval_is_reify_head(atom_head_symbol_id(value)) ||
            value->expr.elems[1]->kind != ATOM_VAR ||
            !var_id_eq(value->expr.elems[1]->var_id, params[index]->var_id))
            return SYMBOL_ID_NONE;
        collected[index] = body->expr.elems[1];
        body = body->expr.elems[3];
    }
    if (!body || body->kind != ATOM_EXPR || body->expr.len != 4u ||
        !atom_is_symbol_id(body->expr.elems[0], g_builtin_syms.let) ||
        body->expr.elems[1]->kind != ATOM_VAR)
        return SYMBOL_ID_NONE;
    const Atom *combined = body->expr.elems[2];
    const Atom *result = body->expr.elems[1];
    const Atom *emit = body->expr.elems[3];
    if (combined->kind != ATOM_EXPR || combined->expr.len != arity + 1u ||
        !atom_is_symbol_id(combined->expr.elems[0], aggregate))
        return SYMBOL_ID_NONE;
    for (uint32_t index = 0u; index < arity; index++)
        if (combined->expr.elems[index + 1u]->kind != ATOM_VAR ||
            !var_id_eq(combined->expr.elems[index + 1u]->var_id, collected[index]->var_id))
            return SYMBOL_ID_NONE;
    if (emit->kind != ATOM_EXPR || emit->expr.len != 2u ||
        !atom_is_symbol_id(emit->expr.elems[0], g_builtin_syms.superpose) ||
        emit->expr.elems[1]->kind != ATOM_VAR ||
        !var_id_eq(emit->expr.elems[1]->var_id, result->var_id))
        return SYMBOL_ID_NONE;
    return aggregate;
}

typedef struct {
    const Space *space;
    SpaceTheoryToken program;
    SymbolId head;
    CettaExprLen arity;
    Atom *signature;
    Arena arena;
    bool arena_ready;
    bool ready;
} HeDispatchMemo;

static _Thread_local HeDispatchMemo g_he_dispatch_memo[8];

/* An HE head whose typed calls the shared machine runs at HE's dispatch
 * boundary: user equations and one declared function type of the call's
 * arity, closed, with no metatype and no function among its formals and
 * range.  Answers that type, kept per program, head and arity; NULL for any
 * other head. */
static Atom *he_dispatch_signature(Space *space, SymbolId head,
                                   CettaExprLen arity) {
    SpaceTheoryView view = space_theory_view_borrow(space);
    if (!space || head == SYMBOL_ID_NONE || is_grounded_op(head) ||
        symbol_id_is_builtin(head) || arity == 0u ||
        !space_theory_view_head_declares_type(&view, head) ||
        !eval_space_has_equations(space, head))
        return NULL;
    size_t slot = ((size_t)head * 31u + arity) & 7u;
    HeDispatchMemo *memo = &g_he_dispatch_memo[slot];
    if (memo->ready && memo->space == space && memo->head == head &&
        memo->arity == arity && space_theory_token_is_current(memo->program))
        return memo->signature;
    /* The head's types are read here and only the closed signature is kept:
     * the fresh variables a polymorphic type is read with stay in this
     * arena, not in the shared table, which keeps what it holds. */
    Arena scratch;
    arena_init_detached(&scratch);
    Atom **types = NULL;
    uint32_t count = eval_get_atom_types_profiled(space, &scratch,
        atom_symbol_id(&scratch, head), &types);
    Atom *type = count == 1u ? types[0] : NULL;
    bool ok = type && type->kind == ATOM_EXPR &&
        type->expr.len == (size_t)arity + 2u && !atom_has_vars(type) &&
        atom_is_symbol_id(type->expr.elems[0], g_builtin_syms.arrow);
    for (CettaExprIndex i = 1u; ok && i < type->expr.len; i++) {
        Atom *part = type->expr.elems[i];
        ok = !atom_is_meta_type(part) && !(part->kind == ATOM_EXPR &&
            part->expr.len && atom_is_symbol_id(part->expr.elems[0],
                                                g_builtin_syms.arrow));
    }
    if (memo->arena_ready)
        arena_free(&memo->arena);
    arena_init(&memo->arena);
    memo->arena_ready = true;
    memo->signature = ok ? atom_deep_copy(&memo->arena, type) : NULL;
    free(types);
    arena_free(&scratch);
    memo->space = space;
    memo->program = space_theory_token(space);
    memo->head = head;
    memo->arity = arity;
    memo->ready = true;
    return memo->signature;
}

/* How the shared machine meets a call of a head with `signature`, as HE's
 * typed call proceeds: the call is checked by its argument expressions'
 * types, then each argument is evaluated at its formal, then the call over
 * those values is dispatched (interpreter.rs interpret_expression,
 * interpret_args, metta_call).  Where every argument is closed, its
 * expression's type fits its formal and its evaluation there is the
 * machine's (no cast), the machine evaluates the arguments and hands the
 * call over values to the host (STRICT_APPLICATION, he_dispatch_apply_ready);
 * otherwise the host evaluates the whole call canonically. */
static PettaMachineHostMode he_dispatch_host_mode(Space *space,
                                                  Atom *expression,
                                                  Atom *signature) {
    if (!expression || expression->kind != ATOM_EXPR || !signature ||
        expression->expr.len + 1u != signature->expr.len)
        return PETTA_MACHINE_HOST_READY_APPLICATION;
    Arena scratch;
    arena_init(&scratch);
    bool strict = true;
    for (CettaExprIndex i = 1u; strict && i < expression->expr.len; i++) {
        Atom *argument = expression->expr.elems[i];
        Atom *formal = signature->expr.elems[i];
        bool undefined = atom_is_symbol_id(formal,
                                           g_builtin_syms.undefined_type);
        /* A symbol argument with equations is a call HE does not make; a
         * literal Empty or error argument HE packs into the call as it is,
         * where the machine would drop it or answer it. */
        if (atom_has_vars(argument) || atom_is_error(argument) ||
            (argument->kind == ATOM_SYMBOL &&
             argument->sym_id == g_builtin_syms.empty) ||
            (argument->kind == ATOM_SYMBOL &&
             eval_space_has_equations(space, argument->sym_id))) {
            strict = false;
            break;
        }
        if (undefined)
            continue;
        Atom **types = NULL;
        uint32_t count = eval_get_atom_types_profiled(space, &scratch,
                                                      argument, &types);
        bool fits = false;
        for (uint32_t t = 0u; !fits && t < count; t++) {
            Bindings bindings;
            bindings_init(&bindings);
            fits = types[t] && match_types(types[t], formal, &bindings,
                                           &scratch);
            bindings_free(&bindings);
        }
        bool exact = count == 1u && types[0] && atom_eq(types[0], formal);
        free(types);
        strict = fits;
        if (!strict || argument->kind != ATOM_EXPR)
            continue;
        SymbolId head = atom_head_symbol_id(argument);
        SpaceTheoryView theory = space_theory_view_borrow(space);
        if (head != SYMBOL_ID_NONE && !is_grounded_op(head) &&
            !symbol_id_is_builtin(head) &&
            space_theory_view_head_call_untyped(
                &theory, head, argument->expr.len - 1u)) {
            HeExpectedCast cast = he_expected_cast(space, argument, formal);
            strict = cast == HE_CAST_NONE || cast == HE_CAST_NEUTRAL;
        } else {
            /* A typed operation's answers meet the formal unchanged where
             * its one type is the formal itself. */
            strict = head != SYMBOL_ID_NONE && exact;
        }
    }
    arena_free(&scratch);
    return strict ? PETTA_MACHINE_HOST_STRICT_APPLICATION
                  : PETTA_MACHINE_HOST_READY_APPLICATION;
}

#define HE_TYPED_REACH_HEADS 256u

typedef struct {
    Space *space;
    SymbolId *heads;
    size_t len;
    bool exhausted;
} HeTypedReach;

static bool he_typed_reach_head(HeTypedReach *reach, SymbolId head,
                                CettaExprLen arity, uint32_t depth);

/* Whether evaluating `term` can reach a typed call with a dispatch
 * signature: one in the term, or in the equations of a head it calls. */
static bool he_typed_reach_term(HeTypedReach *reach, const Atom *term,
                                uint32_t depth) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u)
        return false;
    if (depth > 64u) {
        reach->exhausted = true;
        return true;
    }
    SymbolId head = atom_head_symbol_id(term);
    if (head != SYMBOL_ID_NONE &&
        he_typed_reach_head(reach, head, term->expr.len - 1u, depth + 1u))
        return true;
    for (CettaExprIndex i = 0u; i < term->expr.len; i++)
        if (he_typed_reach_term(reach, term->expr.elems[i], depth + 1u))
            return true;
    return false;
}

static bool he_typed_reach_head(HeTypedReach *reach, SymbolId head,
                                CettaExprLen arity, uint32_t depth) {
    if (he_dispatch_signature(reach->space, head, arity))
        return true;
    if (!eval_space_has_equations(reach->space, head))
        return false;
    for (size_t i = 0u; i < reach->len; i++)
        if (reach->heads[i] == head)
            return false;
    if (reach->len == HE_TYPED_REACH_HEADS) {
        reach->exhausted = true;
        return true;
    }
    reach->heads[reach->len++] = head;
    SpaceEquationCursor cursor;
    SpaceTheoryView theory = space_theory_view_borrow(reach->space);
    if (!space_theory_view_open_rule_cursor(
            &theory, head, eval_admitted_rule_forms(), &cursor)) {
        reach->exhausted = true;
        return true;
    }
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            return false;
        SpaceEquationOccurrence occurrence;
        if (step != SPACE_EQUATION_CURSOR_ITEM ||
            !space_rule_occurrence_resolve(id, eval_admitted_rule_forms(),
                                           &occurrence)) {
            reach->exhausted = true;
            return true;
        }
        if (he_typed_reach_term(reach, occurrence.rhs, depth))
            return true;
    }
}

typedef struct {
    const Space *space;
    SpaceTheoryToken program;
    SymbolId head;
    CettaExprLen arity;
    bool ready;
    bool reaches;
} HeTypedReachMemo;

static _Thread_local HeTypedReachMemo g_he_typed_reach_memo[64];

/* Whether a call of `head` can reach a typed call at the dispatch boundary
 * (he_dispatch_signature), through the equations it and its callees have;
 * kept per program, head and arity.  A realization other than the shared
 * machine's own dispatch (a prepared program, the open tier) declines such a
 * call: its typed checks are not HE's. */
static bool he_head_reaches_typed_dispatch(Space *space, SymbolId head,
                                           CettaExprLen arity) {
    if (!space || head == SYMBOL_ID_NONE)
        return false;
    HeTypedReachMemo *memo =
        &g_he_typed_reach_memo[((size_t)head * 31u + arity) & 63u];
    if (memo->ready && memo->space == space && memo->head == head &&
        memo->arity == arity && space_theory_token_is_current(memo->program))
        return memo->reaches;
    SymbolId heads[HE_TYPED_REACH_HEADS];
    HeTypedReach reach = {.space = space, .heads = heads};
    bool reaches = he_typed_reach_head(&reach, head, arity, 0u);
    *memo = (HeTypedReachMemo){.space = space,
        .program = space_theory_token(space), .head = head, .arity = arity,
        .ready = true, .reaches = reaches};
    return reaches;
}

/* The same for a body term. */
static bool he_term_reaches_typed_dispatch(Space *space, const Atom *term) {
    SymbolId heads[HE_TYPED_REACH_HEADS];
    HeTypedReach reach = {.space = space, .heads = heads};
    return space && he_typed_reach_term(&reach, term, 0u);
}

/* Whether HE's check of `term` by its argument expressions' types passes
 * for every argument that is a typed call with a dispatch signature: its
 * range unifies with the operation's formal there (an Atom or %Undefined%
 * formal takes it).  An operation with no one function type of the term's
 * arity takes no such argument. */
static bool he_dispatch_arguments_fit(Space *space, Atom *term) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len < 2u)
        return true;
    Arena scratch;
    arena_init(&scratch);
    Atom **types = NULL;
    uint32_t count = 0u;
    bool typed_operation = false;
    bool fit = true;
    for (CettaExprIndex i = 1u; fit && i < term->expr.len; i++) {
        Atom *argument = term->expr.elems[i];
        SymbolId argument_head = atom_head_symbol_id(argument);
        Atom *signature = argument && argument->kind == ATOM_EXPR &&
                argument_head != SYMBOL_ID_NONE
            ? he_dispatch_signature(space, argument_head,
                                    argument->expr.len - 1u) : NULL;
        if (!signature)
            continue;
        if (!typed_operation) {
            typed_operation = true;
            count = eval_get_atom_types_profiled(space, &scratch,
                                                 term->expr.elems[0], &types);
        }
        Atom *operation = NULL;
        for (uint32_t t = 0u; t < count; t++) {
            if (types[t] && types[t]->kind == ATOM_EXPR &&
                types[t]->expr.len == term->expr.len + 1u &&
                atom_is_symbol_id(types[t]->expr.elems[0],
                                  g_builtin_syms.arrow)) {
                fit = !operation;
                operation = types[t];
            }
        }
        if (!fit)
            break;
        if (!operation) {
            /* An untyped operation takes %Undefined% arguments; any other
             * type of the operation is no function of this arity. */
            fit = count == 0u ||
                (count == 1u && atom_is_symbol_id(types[0],
                    g_builtin_syms.undefined_type));
            continue;
        }
        Atom *formal = operation->expr.elems[i];
        Atom *range = signature->expr.elems[signature->expr.len - 1u];
        if (atom_is_symbol_id(formal, g_builtin_syms.atom) ||
            atom_is_symbol_id(formal, g_builtin_syms.undefined_type))
            continue;
        Bindings bindings;
        bindings_init(&bindings);
        fit = match_types(range, formal, &bindings, &scratch);
        bindings_free(&bindings);
    }
    free(types);
    arena_free(&scratch);
    return fit;
}

/* Current machine coverage, not a restriction on HE. A head rejected here
 * retains the canonical interpreter. Keep the root precheck and the full
 * admission walk on the same predicate, including the library exception.
 * A typed head with a dispatch signature runs in the machine through the
 * host's dispatch boundary. */
static inline __attribute__((always_inline)) bool
he_execution_head_requires_canonical(Space *space, SymbolId head,
    CettaExprLen arity, bool intrinsic, bool collection, bool library_stream) {
    SpaceTheoryView view = space_theory_view_borrow(space);
    return !intrinsic && head != SYMBOL_ID_NONE && !collection &&
        !library_stream && (is_grounded_op(head) || symbol_id_is_builtin(head) ||
                           (space_theory_view_head_declares_type(&view, head) &&
                            !he_dispatch_signature(space, head, arity)));
}

/* An equation's left side: its head is the one whose call reached it, judged
 * there, so only its arguments are walked (their constants can become
 * callable through a match binding); a left side with any other head is
 * walked whole. */
static bool he_execution_push_pattern(HeExecutionAdmission *admission,
                                      Atom *lhs, SymbolId head) {
    if (!lhs || lhs->kind != ATOM_EXPR || lhs->expr.len == 0u ||
        !atom_is_symbol_id(lhs->expr.elems[0], head))
        return he_execution_push(admission, lhs);
    for (CettaExprIndex i = 1u; i < lhs->expr.len; i++)
        if (!he_execution_push(admission, lhs->expr.elems[i]))
            return false;
    return true;
}

static bool he_execution_source_admitted(HeExecutionAdmission *admission,
                                         Atom *source) {
    if (__builtin_expect(
            space_may_have_equational_aliases(admission->space), 0) &&
        (eval_admitted_rule_forms() & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
        space_has_active_equations_slow(admission->space))
        return false;
    if (!he_execution_push(admission, source))
        return false;
    while (admission->length) {
        Atom *term = admission->terms[--admission->length];
        if (!admission->stream && term && term->kind == ATOM_GROUNDED &&
            term->ground.gkind == GV_STATE &&
            state_cell_is_managed((StateCell *)term->ground.ptr)) {
            /* A caller's managed handle is an inert value with an
             * independent node lease. Its presence still excludes pure
             * retry and every unqualified resource execution route. */
            admission->effects = true;
            admission->native_resource_operations = true;
            continue;
        }
        if (!admission->stream && he_native_new_space_admitted(
                admission->space, admission->arena, term)) {
            admission->effects = true;
            admission->native_resource_operations = true;
            admission->native_contracts |= 1u;
            continue;
        }
        if (!admission->stream && he_native_new_state_admitted(
                admission->space, admission->arena, term)) {
            /* This operand is not a child computation. The host stores its
             * complete syntax and performs the original type observation;
             * even a nested constructor or faulty arithmetic stays inert.
             * Existing binding/fresh-variable checks still judge the region. */
            if (he_execution_atom_holds_resource(term->expr.elems[1]))
                return false;
            admission->effects = true;
            admission->native_resource_operations = true;
            admission->native_contracts |= 2u;
            continue;
        }
        if (!admission->stream && he_native_state_write_admitted(
                admission->space, admission->arena, term)) {
            admission->effects = true;
            admission->native_resource_operations = true;
            admission->native_contracts |= 4u;
            continue;
        }
        if (term && term->kind == ATOM_EXPR &&
            atom_head_symbol_id(term) == g_builtin_syms.match)
            admission->queries = true;
        /* A match over this space, its atoms complete before any template
         * runs. A template that is itself a match is a chain whose legs the
         * canonical owner orders; it stays there. */
        if (term && term->kind == ATOM_EXPR && term->expr.len == 4u &&
            atom_head_symbol_id(term) == g_builtin_syms.match &&
            (!admission->open_root || admission->stream) && g_registry &&
            resolve_registry_space_payload(g_registry,
                term->expr.elems[1]) == admission->space &&
            atom_head_symbol_id(term->expr.elems[3]) != g_builtin_syms.match) {
            /* A conjunction pattern is walked conjunct by conjunct. */
            Atom *pattern = term->expr.elems[2];
            bool conjunction = pattern->kind == ATOM_EXPR &&
                atom_head_symbol_id(pattern) == g_builtin_syms.comma;
            for (CettaExprIndex index = conjunction ? 1u : 0u;
                 index < (conjunction ? pattern->expr.len : 1u); index++)
                if (!he_execution_push(admission,
                        conjunction ? pattern->expr.elems[index] : pattern))
                    return false;
            if (!he_execution_push(admission, term->expr.elems[3]))
                return false;
            continue;
        }
        /* An effect on the evaluation space, where producers complete before
         * their callers consume them: the machine performs it in HE's order.
         * A rule or a declaration added or removed would change the program
         * the machine runs, so the atom must be plain data. */
        if (!admission->stream && term && term->kind == ATOM_EXPR &&
            term->expr.len == 3u &&
            (atom_head_symbol_id(term) == g_builtin_syms.add_atom ||
             atom_head_symbol_id(term) == g_builtin_syms.remove_atom) &&
            he_execution_effect_atom_plain(term->expr.elems[2]) && g_registry &&
            resolve_registry_space_payload(g_registry,
                term->expr.elems[1]) == admission->space) {
            admission->effects = true;
            if (!he_execution_push(admission, term->expr.elems[2]))
                return false;
            continue;
        }
        if (!term || he_execution_term_holds_resource(term))
            return false;
        /* NotReducible is HE's call-return marker: a body that is
         * NotReducible leaves its own call unreduced, at that call's
         * boundary, which the canonical owner keeps. */
        if (atom_is_symbol_id(term, g_builtin_syms.not_reducible))
            return false;
        /* A superpose's argument is a tuple of alternatives, each walked as
         * a term of its own; the tuple itself is no call. */
        if (!admission->stream && term->kind == ATOM_EXPR && term->expr.len == 2u &&
            atom_head_symbol_id(term) == g_builtin_syms.superpose &&
            term->expr.elems[1]->kind == ATOM_EXPR) {
            Atom *alternatives = term->expr.elems[1];
            for (CettaExprIndex index = 0u; index < alternatives->expr.len; index++)
                if (!he_execution_push(admission, alternatives->expr.elems[index]))
                    return false;
            continue;
        }
        /* A case evaluates its scrutinee and one branch body per answer; its
         * branch list is no call. Patterns are judged as a let's are. */
        if (!admission->stream && term->kind == ATOM_EXPR && term->expr.len == 3u &&
            atom_head_symbol_id(term) == g_builtin_syms.case_text &&
            term->expr.elems[2]->kind == ATOM_EXPR) {
            Atom *branches = term->expr.elems[2];
            if (!he_execution_push(admission, term->expr.elems[1]))
                return false;
            for (CettaExprIndex index = 0u; index < branches->expr.len; index++) {
                Atom *branch = branches->expr.elems[index];
                if (branch->kind != ATOM_EXPR || branch->expr.len != 2u ||
                    he_execution_atom_holds_resource(branch->expr.elems[0]) ||
                    !he_execution_push(admission, branch->expr.elems[1]))
                    return false;
            }
            continue;
        }
        /* let* binds in sequence, as nested lets: its values and body are
         * walked, its patterns judged as a let's is. */
        if (term->kind == ATOM_EXPR && term->expr.len == 3u &&
            atom_head_symbol_id(term) == g_builtin_syms.let_star) {
            Atom *bindings = term->expr.elems[1];
            if (bindings->kind != ATOM_EXPR)
                return false;
            for (CettaExprIndex index = 0u; index < bindings->expr.len; index++) {
                Atom *binding = bindings->expr.elems[index];
                if (binding->kind != ATOM_EXPR || binding->expr.len != 2u ||
                    he_execution_atom_holds_resource(binding->expr.elems[0]) ||
                    !he_execution_push(admission, binding->expr.elems[1]))
                    return false;
            }
            if (!he_execution_push(admission, term->expr.elems[2]))
                return false;
            continue;
        }
        /* Names passed as values can later become a selected call head.
         * Inspect their equation closure as well; merely being inert at the
         * current source position is not a purity certificate. */
        bool expression = term->kind == ATOM_EXPR && term->expr.len;
        /* HE compares numbers by value across representations (1 and 1.0);
         * a streamed relation compares them as written. */
        if (admission->stream && term->kind == ATOM_GROUNDED &&
            (term->ground.gkind == GV_INT || term->ground.gkind == GV_FLOAT ||
             term->ground.gkind == GV_BIGINT ||
             term->ground.gkind == GV_RATIONAL))
            return false;
        if (!expression && term->kind != ATOM_SYMBOL)
            continue;
        SymbolId head = expression ? atom_head_symbol_id(term) : term->sym_id;
        bool intrinsic = he_execution_intrinsic(head);
        /* Empty, and the faults of arithmetic and ordering, would reach a
         * consumer before the completed frontier could remove them. */
        if (admission->stream && intrinsic && head != g_builtin_syms.let &&
            head != g_builtin_syms.if_text && head != g_builtin_syms.op_eq)
            return false;
        if (intrinsic && head != g_builtin_syms.let &&
            head != g_builtin_syms.if_text && head != g_builtin_syms.empty_form &&
            !he_execution_primitive_signature(admission, head))
            return false;
        bool collection = !admission->stream && he_execution_collection(head);
        /* A call of a library collection function is its definition, which
         * the machine runs with the arguments in place: its declared type
         * passes them unevaluated, as the definition reads them. */
        bool library_stream = expression && !admission->stream &&
            he_library_stream_aggregate(admission->space, term) !=
                SYMBOL_ID_NONE;
        /* Some PeTTa machine operations, such as relational list reads,
         * have no PeTTaForm tag. Their spelling grants no HE execution
         * permission. Grounded and shared builtin operations retain their
         * separately checked HE adapters below. */
        if (!intrinsic && head != SYMBOL_ID_NONE && !collection &&
            !library_stream &&
            (petta_semantics_form(head) != PETTA_FORM_NONE ||
             (petta_program_head_is_intrinsic(head) &&
              !is_grounded_op(head) && !symbol_id_is_builtin(head))))
            return false;
        if ((head == g_builtin_syms.if_text ||
             head == g_builtin_syms.empty_form) &&
            !he_execution_intrinsic_signatures(admission, head))
            return false;
        /* The structural machine interprets computed heads by application.
         * HE can instead match an equation against the entire compound head,
         * including a closed SKI term. That boundary needs HE's canonical
         * owner until the machine has a whole-head equation policy. */
        if (expression && head == SYMBOL_ID_NONE &&
            (admission->open_root || term->expr.elems[0]->kind != ATOM_VAR) &&
            !he_execution_scalar_head_inert(admission->space, term))
            return false;
        if (expression && head == g_builtin_syms.if_text) {
            bool truth;
            if ((term->expr.len != 3u && term->expr.len != 4u) ||
                (!petta_semantics_truth_value(term->expr.elems[1], &truth) &&
                 (!he_execution_condition_head(
                      atom_head_symbol_id(term->expr.elems[1])) ||
                  expr_nargs(term->expr.elems[1]) != 2u)))
                return false;
        }
        if (intrinsic && eval_space_has_equations(admission->space, head) &&
            ((head != g_builtin_syms.if_text && head != g_builtin_syms.empty_form) ||
             !he_execution_intrinsic_equations(admission->space, head)))
            return false;
        CettaExprLen term_arity = term->kind == ATOM_EXPR && term->expr.len
            ? term->expr.len - 1u : 0u;
        if (he_execution_head_requires_canonical(admission->space, head,
                term_arity, intrinsic, collection, library_stream))
            return false;
        /* A typed call runs in the machine only where its argument
         * evaluation is the machine's own (he_dispatch_host_mode); any other
         * keeps the whole source canonical. */
        if (!intrinsic && expression) {
            Atom *signature = he_dispatch_signature(admission->space, head,
                                                    term_arity);
            if (signature && he_dispatch_host_mode(admission->space, term,
                    signature) != PETTA_MACHINE_HOST_STRICT_APPLICATION)
                return false;
            admission->typed_dispatch |= signature != NULL;
        }
        /* HE checks a call by its argument expressions' types before it
         * evaluates them, and a type error names the call as written: a
         * typed call whose range the enclosing operation's formal does not
         * take keeps the source canonical. */
        if (expression && !he_dispatch_arguments_fit(admission->space, term))
            return false;
        /* A streamed call of a relation must always meet an equation. */
        if (admission->stream && expression && !intrinsic &&
            head != SYMBOL_ID_NONE &&
            eval_space_has_equations(admission->space, head) &&
            !he_stream_head_total(admission->space, head, term->expr.len - 1u))
            return false;
        if (!intrinsic && head != SYMBOL_ID_NONE &&
            eval_space_has_equations(admission->space, head)) {
            bool seen = false;
            for (size_t index = 0u; index < admission->head_count; index++)
                seen |= admission->heads[index] == head;
            const HeClosureDecision *decided = seen ? NULL :
                he_closure_decision_find(admission->space, head,
                                         admission->open_root, admission->stream);
            /* The closure cache and per-operation authority caches can be
             * evicted independently. Rewalk only resource-bearing closures,
             * refilling their actually used contracts before any effects. */
            if (decided && decided->native_resource_operations)
                decided = NULL;
            if (decided && !decided->admitted)
                return false;
            if (decided) {
                admission->effects |= decided->effects;
                admission->native_resource_operations |= decided->native_resource_operations;
                admission->native_contracts |= decided->native_contracts;
                admission->queries |= decided->queries;
                admission->structured_binder |= decided->structured_binder;
                admission->fresh_variables |= decided->fresh_variables;
                admission->match_bindings_escape |=
                    decided->match_bindings_escape;
                admission->collected_fresh |= decided->collected_fresh;
                admission->raise_unshaped |= decided->raise_unshaped;
                admission->typed_dispatch |= decided->typed_dispatch;
                he_raw_flow_merge(&admission->raw_flow, &decided->raw_flow);
            }
            if (!seen && !decided) {
                if (admission->head_count == admission->head_capacity) {
                    size_t capacity = admission->head_capacity
                        ? admission->head_capacity * 2u : 16u;
                    SymbolId *heads = cetta_realloc(admission->heads,
                        capacity * sizeof(SymbolId));
                    if (!heads) return false;
                    admission->heads = heads;
                    admission->head_capacity = capacity;
                }
                admission->heads[admission->head_count++] = head;
                SpaceEquationCursor cursor;
                SpaceTheoryView theory = space_theory_view_borrow(admission->space);
                if (!space_theory_view_open_rule_cursor(
                        &theory, head, eval_admitted_rule_forms(), &cursor))
                    return false;
                for (;;) {
                    SpaceEquationOccurrenceId id;
                    SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
                    if (step == SPACE_EQUATION_CURSOR_END)
                        break;
                    SpaceEquationOccurrence occurrence;
                    /* Pattern constants can become callable values through
                     * a fresh match binding, just as body constants can. */
                    if (step != SPACE_EQUATION_CURSOR_ITEM ||
                        !space_rule_occurrence_resolve(id, eval_admitted_rule_forms(), &occurrence) ||
                        !he_binding_order_holds(admission->space, occurrence.lhs,
                                                occurrence.rhs,
                                                &admission->structured_binder) ||
                        !he_execution_push_pattern(admission, occurrence.lhs,
                                                   head) ||
                        !he_execution_push(admission, occurrence.rhs))
                        return false;
                    bool introduces = he_equation_introduces_variables(
                        occurrence.lhs, occurrence.rhs);
                    admission->fresh_variables |= introduces;
                    admission->collected_fresh |= introduces &&
                        he_term_collects(occurrence.rhs, 0u);
                    if (he_match_bindings_escape(occurrence.lhs,
                                                 occurrence.rhs))
                        admission->match_bindings_escape = true;
                    if (!admission->raise_unshaped &&
                        !he_body_raise_shaped(admission->space,
                                              occurrence.rhs))
                        admission->raise_unshaped = true;
                    he_raw_flow_body(admission->space, occurrence.rhs, true,
                                     &admission->raw_flow);
                }
            }
        }
        CettaExprIndex first = head == g_builtin_syms.let ? 2u :
            head == SYMBOL_ID_NONE ? 0u : 1u;
        for (CettaExprIndex index = first; expression && index < term->expr.len; index++) {
            if (!he_execution_push(admission, term->expr.elems[index]))
                return false;
        }
    }
    return true;
}

static bool he_stream_admitted(Space *space, Arena *arena, SymbolId head);

/* What a computation returns, as HE marks it: completion is source
 * provenance, not a property of a returned Atom's spelling.
 *   SCALAR     a symbol or grounded value: nothing to mark;
 *   COMPLETED  a value HE marks at every node (each node a call that came
 *              back stuck, or a field such a call held): atom data, a
 *              constructor over values, a function's value;
 *   COLLECTED  a tuple of values (scalars or COMPLETED), itself unmarked:
 *              collapse and the tuple set operations, whose range is Atom;
 *   RAW        an expression HE has not evaluated, kept as data;
 *   STUCK      a call HE answered as itself, marked at its root alone, its
 *              fields scalars or syntax as written (a quote);
 *   VARIABLE   a value that still holds a variable.
 * Scalars are neutral when joining expression-result paths.  RAW, COMPLETED,
 * COLLECTED and STUCK need different marks, so a join of two of them is
 * unknown and retains the canonical entry before any effects. */
typedef enum {
    HE_RETURN_NONE = 0u,
    HE_RETURN_SCALAR = 1u,
    HE_RETURN_VARIABLE = 2u,
    HE_RETURN_COMPLETED = 4u,
    HE_RETURN_RAW = 8u,
    HE_RETURN_UNKNOWN = 16u,
    HE_RETURN_COLLECTED = 32u,
    HE_RETURN_STUCK = 64u,
} HeReturnProvenance;

#define HE_RETURN_MARKINGS \
    (HE_RETURN_COMPLETED | HE_RETURN_RAW | HE_RETURN_COLLECTED | \
     HE_RETURN_STUCK)
/* A value: what a collected tuple's items and an atom's parts are. */
#define HE_RETURN_VALUE \
    ((HeReturnProvenance)(HE_RETURN_SCALAR | HE_RETURN_COMPLETED))

/* A variable a decons-atom bound (pair): it holds an expression of two
 * parts, the value's head (head) and a new tuple of its other fields
 * (tail); read whole, its marks are unknown (value). */
typedef struct {
    VarId variable;
    HeReturnProvenance value;
    bool pair;
    HeReturnProvenance head, tail;
} HeReturnVariable;

typedef struct {
    HeReturnVariable *items;
    size_t length, capacity;
} HeReturnEnvironment;

typedef struct HeReturnAssumption {
    struct HeReturnAssumption *parent;
    SymbolId head;
    CettaExprLen arity;
    const HeReturnProvenance *arguments;
    HeReturnProvenance expected;
    /* Whether a call the reading met took its answers from this one. */
    bool consulted;
} HeReturnAssumption;

typedef struct {
    Space *space;
    size_t steps;
    HeReturnAssumption *assumptions;
    /* The consumer declines a call no equation matches (the prepared
     * machine), so its answers come from equations only. */
    bool declines_unmatched;
    /* The consumer's finish marks an answer at its root alone (the prepared
     * machine's), so a call HE answers as itself is STUCK, not unknown. */
    bool marks_roots;
    /* The consumer is the prepared machine, which expands a macro call,
     * runs HE's minimal instructions where it compiles them, and builds an
     * application whose head a run binds as data where that head's value is
     * data: such forms are read as it compiles them (he_return_macro).
     * `syntax` holds expansions and folds; `metavariables` are the
     * variables of the expansions in scope, which a fold may bind until a
     * value binds them. */
    bool prepared;
    bool syntax_ready;
    Arena syntax;
    VarId *metavariables;
    size_t metavariable_len, metavariable_cap;
    uint32_t expansion_depth;
} HeReturnAnalysis;

static void he_return_analysis_free(HeReturnAnalysis *analysis) {
    if (analysis->syntax_ready)
        arena_free(&analysis->syntax);
    analysis->syntax_ready = false;
    free(analysis->metavariables);
    analysis->metavariables = NULL;
    analysis->metavariable_len = analysis->metavariable_cap = 0u;
}

static HeReturnProvenance he_return_join(HeReturnProvenance left,
                                         HeReturnProvenance right) {
    unsigned joined = (unsigned)left | (unsigned)right;
    unsigned markings = joined & HE_RETURN_MARKINGS;
    return (joined & HE_RETURN_UNKNOWN) || (markings & (markings - 1u))
        ? HE_RETURN_UNKNOWN : (HeReturnProvenance)joined;
}

static HeReturnProvenance he_return_variable(const HeReturnEnvironment *env,
                                              VarId variable) {
    for (size_t i = env->length; i; i--)
        if (var_id_eq(env->items[i - 1u].variable, variable))
            return env->items[i - 1u].value;
    return HE_RETURN_VARIABLE;
}

static bool he_return_bind(HeReturnEnvironment *env, const Atom *pattern,
                            HeReturnProvenance value) {
    if (!pattern) return false;
    if (pattern->kind == ATOM_VAR) {
        for (size_t i = env->length; i; i--)
            if (var_id_eq(env->items[i - 1u].variable, pattern->var_id))
                value = he_return_join(value, env->items[i - 1u].value);
        if (env->length == env->capacity) {
            size_t capacity = env->capacity ? env->capacity * 2u : 16u;
            if (capacity < env->capacity || capacity > SIZE_MAX / sizeof(*env->items))
                return false;
            void *grown = cetta_fallible_realloc(env->items,
                                                capacity * sizeof(*env->items));
            if (!grown) return false;
            env->items = grown;
            env->capacity = capacity;
        }
        env->items[env->length++] = (HeReturnVariable){pattern->var_id, value};
    } else if (pattern->kind == ATOM_EXPR) {
        /* A field of a value, or an item of a collected tuple, is a value. */
        HeReturnProvenance part =
            (value & (HE_RETURN_COMPLETED | HE_RETURN_COLLECTED)) &&
            !(value & (HE_RETURN_RAW | HE_RETURN_VARIABLE | HE_RETURN_UNKNOWN))
            ? HE_RETURN_VALUE : HE_RETURN_UNKNOWN;
        for (CettaExprIndex i = 0u; i < pattern->expr.len; i++)
            if (!he_return_bind(env, pattern->expr.elems[i], part))
                return false;
    }
    return true;
}

/* Every variable of a match pattern names part of an atom the match reads.
 * The machines decline an atom part HE would evaluate further (their
 * value_reducible readers), so a part they bind is inert: evaluated, it is
 * itself, a value. */
static bool he_return_bind_atom(HeReturnEnvironment *env, const Atom *pattern) {
    if (!pattern)
        return false;
    if (pattern->kind == ATOM_VAR)
        return he_return_bind(env, pattern, HE_RETURN_VALUE);
    if (pattern->kind == ATOM_EXPR)
        for (CettaExprIndex i = 0u; i < pattern->expr.len; i++)
            if (!he_return_bind_atom(env, pattern->expr.elems[i]))
                return false;
    return true;
}

/* numeric-eq is a test where the dialect defines it (he, not he-compat or
 * PeTTa, which keep it data, as prepared calls and grounded dispatch do)
 * and no equation of the program redefines it: its value is a truth value. */
static bool he_return_numeric_test(Space *space, SymbolId head) {
    SpaceTheoryView view = space_theory_view_borrow(space);
    return head == g_builtin_syms.numeric_eq &&
        eval_current_language_id() == CETTA_LANGUAGE_HE &&
        !active_profile_uses_rust_he_compat_semantics() &&
        !eval_space_has_equations(space, head) &&
        !space_theory_view_head_declares_type(&view, head);
}

static HeReturnProvenance he_return_body(HeReturnAnalysis *, const Atom *,
                                        HeReturnEnvironment *, uint32_t);

/* A library native's call answers what the native answered.  HE evaluates a
 * call's answer again under the operation's declared range, and only an Atom
 * range returns it as it is.  The canonical route answers a native's
 * completed value as it is under an Atom or a %Undefined% range (an
 * undeclared native has the second), evaluates any other expression the
 * native answers under its range, and checks a completed value against a
 * range of another type.  A prepared route answers the completed value as it
 * is too and hands any other answer to the host, so under those two ranges
 * the answer is raw data or a scalar, which the prepared finish need not
 * mark.  Each operand is a variable or a literal holding a value, so a
 * parameter HE holds and one it evaluates receive the same atom; a native
 * under any other range keeps its canonical entry. */
static bool he_return_native_answers_as_is(
    HeReturnAnalysis *analysis, const Atom *call,
    const HeReturnProvenance *arguments, CettaExprLen arity) {
    SymbolId head = atom_head_symbol_id(call);
    if (head == SYMBOL_ID_NONE || !grounded_op_is_library_native(head))
        return false;
    for (CettaExprIndex i = 0u; i < arity; i++) {
        if (call->expr.elems[i + 1u]->kind == ATOM_EXPR ||
            (arguments[i] & ~(unsigned)HE_RETURN_VALUE))
            return false;
    }
    Arena scratch;
    arena_init(&scratch);
    arena_set_hashcons(&scratch, NULL);
    Atom **types = NULL;
    uint32_t count = eval_get_atom_types_profiled_transient(
        analysis->space, &scratch, call->expr.elems[0], &types);
    bool as_is = count > 0u;
    for (uint32_t i = 0u; as_is && i < count; i++) {
        Atom *type = types[i];
        Atom *range = is_function_type(type)
            ? type->expr.elems[type->expr.len - 1u] : type;
        as_is = atom_is_symbol_id(range, g_builtin_syms.atom) ||
            atom_is_symbol_id(range, g_builtin_syms.undefined_type);
    }
    free(types);
    arena_free(&scratch);
    return as_is;
}

/* Whether SYNTAX, a field HE takes as written, holds no node either route
 * marks: every variable it holds is bound to a scalar, and no node of it is
 * marked. */
static bool he_return_syntax_unmarked(const HeReturnEnvironment *env,
                                      const Atom *syntax, uint32_t depth) {
    if (!syntax || depth >= 256u)
        return false;
    if (syntax->kind == ATOM_VAR)
        return he_return_variable(env, syntax->var_id) == HE_RETURN_SCALAR;
    if (syntax->kind != ATOM_EXPR)
        return true;
    if (atom_is_he_evaluated(syntax))
        return false;
    for (CettaExprIndex i = 0u; i < syntax->expr.len; i++)
        if (!he_return_syntax_unmarked(env, syntax->expr.elems[i], depth + 1u))
            return false;
    return true;
}

/* HE's quote: a definition that takes some arguments as written
 * (he_macro_signature) and whose one equation, over distinct variables,
 * answers NotReducible.  HE answers the call itself, marked at its root
 * (he_stuck_call_value), each field as the call gives it: an argument HE
 * evaluates is its value, one taken as written is that syntax.  Where each
 * field is a scalar or syntax over scalars, no field carries a mark on
 * either route, and the call is STUCK; otherwise its marks are unknown.
 * ARGUMENTS is the call's signature.  False where CALL is no such call, or
 * the consumer's finish cannot mark a root alone. */
static bool he_return_quote(HeReturnAnalysis *analysis, const Atom *call,
                            const HeMacroArgument *arguments,
                            HeReturnEnvironment *env, uint32_t depth,
                            HeReturnProvenance *result) {
    if (!analysis->marks_roots ||
        active_profile_uses_rust_he_compat_semantics())
        return false;
    Atom *equation = space_single_linear_equation(
        analysis->space, call->expr.elems[0]->sym_id);
    if (!equation || equation->kind != ATOM_EXPR || equation->expr.len != 3u ||
        !atom_is_symbol_id(equation->expr.elems[2],
                           g_builtin_syms.not_reducible))
        return false;
    *result = HE_RETURN_STUCK;
    for (CettaExprIndex i = 0u; i + 1u < call->expr.len; i++) {
        const Atom *field = call->expr.elems[i + 1u];
        bool unmarked = arguments[i] == HE_MACRO_ARGUMENT_EVALUATED
            ? he_return_body(analysis, field, env, depth + 1u) ==
                  HE_RETURN_SCALAR
            : he_return_syntax_unmarked(env, field, 0u);
        if (!unmarked) {
            *result = HE_RETURN_UNKNOWN;
            break;
        }
    }
    return true;
}

/* Whether HEAD at LENGTH computes a scalar from scalar operands: an
 * intrinsic test or arithmetic, a math operation no equation redefines, or
 * numeric-eq where it is a test. */
static bool he_return_primitive(Space *space, SymbolId head,
                                CettaExprLen length) {
    bool math_primitive =
        !eval_space_has_equations(space, head) &&
        ((length == 2u &&
          (head == g_builtin_syms.abs_math ||
           head == g_builtin_syms.sqrt_math ||
           head == g_builtin_syms.trunc_math ||
           head == g_builtin_syms.ceil_math ||
           head == g_builtin_syms.floor_math ||
           head == g_builtin_syms.round_math ||
           head == g_builtin_syms.sin_math ||
           head == g_builtin_syms.asin_math ||
           head == g_builtin_syms.cos_math ||
           head == g_builtin_syms.acos_math ||
           head == g_builtin_syms.tan_math ||
           head == g_builtin_syms.atan_math ||
           head == g_builtin_syms.isnan_math ||
           head == g_builtin_syms.isinf_math ||
           head == g_builtin_syms.lib_math_exp ||
           head == g_builtin_syms.lib_math_ln)) ||
         (length == 3u &&
          (head == g_builtin_syms.pow_math ||
           head == g_builtin_syms.log_math ||
           head == g_builtin_syms.lib_math_quot ||
           head == g_builtin_syms.lib_math_rem ||
           head == g_builtin_syms.lib_math_div ||
           head == g_builtin_syms.lib_math_mod ||
           head == g_builtin_syms.lib_math_floor_div ||
           head == g_builtin_syms.lib_math_floor_mod ||
           head == g_builtin_syms.lib_math_min ||
           head == g_builtin_syms.lib_math_max)) ||
         (length == 4u &&
          head == g_builtin_syms.lib_math_clamp));
    return (((he_execution_intrinsic(head) && head != g_builtin_syms.let &&
              head != g_builtin_syms.if_text) ||
             he_return_numeric_test(space, head)) && length == 3u) ||
        math_primitive;
}

/* HE's minimal instructions and macro definitions, read as the prepared
 * machine compiles them (prepared_pure_compile_function, the chain and
 * unify of prepared_pure_compile_eval, prepared_pure_try_expand_macro and
 * prepared_pure_try_inline_syntax_consumer) and as HE's instruction machine
 * runs them.  A macro call is its expansion (he_macro_expand): each
 * argument HE evaluates is bound to its value, each written one stands in
 * place of its parameter.  An instruction the syntax decides is folded
 * (he_minimal_fold_instruction), where an expansion's variables are
 * metavariables until a value binds them.  A unify only a run decides
 * tests the operand that holds a value against the other, whose variables
 * it binds to parts of that value.  A function's returned syntax goes where
 * the function went: evaluated (an equation's or a macro's body), into the
 * template of the chain one evaluation step of which it was, or into the
 * body of a callee given the syntax a call of range Atom answers.  A form
 * the machine computes otherwise than HE keeps its canonical entry: a bare
 * eval, one step whose range is Atom in HE, which the machine evaluates on;
 * a function that is no body, whose return HE answers as it is and the
 * machine evaluates; a function a function's body runs, whose return HE
 * answers with NoReturn; the syntax a call of range Atom answers anywhere
 * else; and an application with an Empty field, which HE drops and the
 * machine builds. */
enum { HE_RETURN_MAX_EXPANSION_DEPTH = 64u };

typedef enum {
    HE_RETURN_DELIVER_EVAL = 0,
    HE_RETURN_DELIVER_CHAIN,
} HeReturnDeliverKind;

/* Where a function's returned syntax goes (PreparedPureDelivery): EVAL, the
 * syntax evaluated, or with `var` `template_atom` evaluated with the syntax
 * in place of `var`; CHAIN, `template_atom` with the syntax in place of
 * `var`, run as a function's body in the continuation `outer`. */
typedef struct HeReturnDelivery {
    HeReturnDeliverKind kind;
    Atom *var;
    Atom *template_atom;
    const struct HeReturnDelivery *outer;
} HeReturnDelivery;

static const HeReturnVariable *he_return_lookup(const HeReturnEnvironment *env,
                                                VarId variable) {
    for (size_t i = env->length; i; i--)
        if (var_id_eq(env->items[i - 1u].variable, variable))
            return &env->items[i - 1u];
    return NULL;
}

static bool he_return_bind_pair(HeReturnEnvironment *env, const Atom *variable,
                                HeReturnProvenance head,
                                HeReturnProvenance tail) {
    if (!variable || variable->kind != ATOM_VAR ||
        !he_return_bind(env, variable, HE_RETURN_UNKNOWN))
        return false;
    HeReturnVariable *item = &env->items[env->length - 1u];
    item->pair = true;
    item->head = head;
    item->tail = tail;
    return true;
}

static Arena *he_return_syntax_arena(HeReturnAnalysis *analysis) {
    if (!analysis->syntax_ready) {
        arena_init_detached(&analysis->syntax);
        analysis->syntax_ready = true;
    }
    return &analysis->syntax;
}

static bool he_return_metavariable(const HeReturnAnalysis *analysis,
                                   VarId variable) {
    for (size_t i = analysis->metavariable_len; i; i--)
        if (var_id_eq(analysis->metavariables[i - 1u], variable))
            return true;
    return false;
}

/* Every variable of ATOM joins the metavariables in scope. */
static bool he_return_collect_metavariables(HeReturnAnalysis *analysis,
                                            const Atom *atom, uint32_t depth) {
    if (!atom || depth >= 256u)
        return false;
    if (atom->kind == ATOM_VAR) {
        if (he_return_metavariable(analysis, atom->var_id))
            return true;
        if (analysis->metavariable_len == analysis->metavariable_cap) {
            size_t capacity = analysis->metavariable_cap
                ? analysis->metavariable_cap * 2u : 16u;
            if (capacity > SIZE_MAX / sizeof(*analysis->metavariables))
                return false;
            VarId *grown = cetta_fallible_realloc(
                analysis->metavariables, capacity * sizeof(*grown));
            if (!grown)
                return false;
            analysis->metavariables = grown;
            analysis->metavariable_cap = capacity;
        }
        analysis->metavariables[analysis->metavariable_len++] = atom->var_id;
        return true;
    }
    if (atom->kind == ATOM_EXPR)
        for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
            if (!he_return_collect_metavariables(
                    analysis, atom->expr.elems[i], depth + 1u))
                return false;
    return true;
}

typedef struct {
    const HeReturnAnalysis *analysis;
    const HeReturnEnvironment *env;
} HeReturnFoldScope;

/* As prepared_pure_fold_metavariable: an expansion's variable that no
 * value binds. */
static bool he_return_fold_metavariable(const void *context, VarId variable) {
    const HeReturnFoldScope *scope = context;
    return !he_return_lookup(scope->env, variable) &&
        he_return_metavariable(scope->analysis, variable);
}

static Atom *he_return_substitute(Arena *arena, Atom *var, Atom *value,
                                  Atom *atom) {
    Bindings bindings;
    bindings_init(&bindings);
    Atom *result = bindings_add_var(&bindings, var, value)
        ? bindings_apply_if_vars(&bindings, arena, atom) : NULL;
    bindings_free(&bindings);
    return result;
}

/* Empty answers nothing, and NotReducible leaves its call to HE: neither is
 * the machine's to answer (prepared_pure_no_answer_here). */
static bool he_return_no_answer(const Atom *value) {
    return atom_is_symbol_id((Atom *)value, g_builtin_syms.empty) ||
        atom_is_symbol_id((Atom *)value, g_builtin_syms.not_reducible);
}

/* if-equal of two atoms of syntax, where the syntax decides it
 * (prepared_pure_static_equal): 1 equal, 0 different, -1 decided only by
 * the values a run holds. */
static int he_return_static_equal(const Atom *left, const Atom *right,
                                  uint32_t depth) {
    if (!left || !right || depth > 256u ||
        left->kind == ATOM_VAR || right->kind == ATOM_VAR)
        return -1;
    if (left->kind != right->kind)
        return 0;
    if (left->kind != ATOM_EXPR)
        return atom_eq((Atom *)left, (Atom *)right) ? 1 : 0;
    if (left->expr.len != right->expr.len)
        return 0;
    bool unknown = false;
    for (CettaExprIndex i = 0u; i < left->expr.len; i++) {
        int equal = he_return_static_equal(left->expr.elems[i],
                                           right->expr.elems[i], depth + 1u);
        if (equal == 0)
            return 0;
        unknown = unknown || equal < 0;
    }
    return unknown ? -1 : 1;
}

/* Whether values bind every variable of ATOM (all) or some (!all). */
static bool he_return_atom_bound(const HeReturnEnvironment *env,
                                 const Atom *atom, bool all, uint32_t depth) {
    if (atom->kind == ATOM_VAR)
        return he_return_lookup(env, atom->var_id) != NULL;
    if (atom->kind != ATOM_EXPR)
        return all;
    if (depth >= 256u)
        return !all;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        if (he_return_atom_bound(env, atom->expr.elems[i], all, depth + 1u) !=
            all)
            return !all;
    return all;
}

/* A unify only a run decides (prepared_pure_unify_value_side): its first
 * operand whose variables values all bind holds the value, tested against
 * the other, its pattern; a pattern whose variable a value bound before it
 * the machine leaves to the canonical evaluator.  0 where it reads none. */
static uint32_t he_return_unify_operand(const HeReturnEnvironment *env,
                                        const Atom *unify,
                                        uint32_t *pattern_out) {
    for (uint32_t index = 1u; index <= 2u; index++) {
        if (!he_return_atom_bound(env, unify->expr.elems[index], true, 0u))
            continue;
        uint32_t pattern = index == 1u ? 2u : 1u;
        if (he_return_atom_bound(env, unify->expr.elems[pattern], false, 0u))
            return 0u;
        *pattern_out = pattern;
        return index;
    }
    return 0u;
}

/* Bind PATTERN's variables to the parts of OPERAND they match, as a unify
 * only a run decides binds them: OPERAND is syntax over the values the
 * program holds, which unify reads as it is written.  A pattern of two
 * parts takes apart a decons-atom's pair; a pattern variable against a
 * variable takes its value, and against other syntax a scalar, or that
 * syntax kept as data where it holds no marked node. */
static bool he_return_bind_operand(HeReturnEnvironment *env,
                                   const Atom *pattern, const Atom *operand,
                                   uint32_t depth) {
    if (!pattern || !operand || depth >= 256u)
        return false;
    if (operand->kind == ATOM_VAR) {
        const HeReturnVariable *item = he_return_lookup(env, operand->var_id);
        if (item && item->pair && pattern->kind == ATOM_EXPR &&
            pattern->expr.len == 2u) {
            HeReturnProvenance head = item->head, tail = item->tail;
            return he_return_bind(env, pattern->expr.elems[0], head) &&
                he_return_bind(env, pattern->expr.elems[1], tail);
        }
        return he_return_bind(env, pattern,
                              item ? item->value : HE_RETURN_VARIABLE);
    }
    if (pattern->kind == ATOM_VAR)
        return he_return_bind(env, pattern,
            atom_is_symbol_id((Atom *)operand, g_builtin_syms.empty)
                ? HE_RETURN_NONE
            : operand->kind != ATOM_EXPR ? HE_RETURN_SCALAR
            : he_return_syntax_unmarked(env, operand, 0u) ? HE_RETURN_RAW
            : HE_RETURN_UNKNOWN);
    if (pattern->kind == ATOM_EXPR && operand->kind == ATOM_EXPR &&
        pattern->expr.len == operand->expr.len) {
        for (CettaExprIndex i = 0u; i < pattern->expr.len; i++)
            if (!he_return_bind_operand(env, pattern->expr.elems[i],
                                        operand->expr.elems[i], depth + 1u))
                return false;
        return true;
    }
    return he_return_bind(env, pattern, HE_RETURN_UNKNOWN);
}

/* A chain whose computation is decons-atom of a variable binds VAR to the
 * pair HE builds: the value's head, a field of a value or an item of a
 * collected tuple, and a new tuple of the others, unmarked.  A value that
 * is no expression is HE's error, which the machine leaves to the canonical
 * evaluator.  False where NESTED is no such computation. */
static bool he_return_decons(HeReturnEnvironment *env, const Atom *nested,
                             const Atom *var) {
    if (atom_head_symbol_id(nested) != g_builtin_syms.decons_atom ||
        nested->expr.len != 2u || nested->expr.elems[1]->kind != ATOM_VAR)
        return false;
    HeReturnProvenance value =
        he_return_variable(env, nested->expr.elems[1]->var_id);
    bool parts = (value & (HE_RETURN_COMPLETED | HE_RETURN_COLLECTED)) &&
        !(value & (HE_RETURN_RAW | HE_RETURN_VARIABLE | HE_RETURN_UNKNOWN |
                   HE_RETURN_STUCK));
    return he_return_bind_pair(env, var,
                               parts ? HE_RETURN_VALUE : HE_RETURN_UNKNOWN,
                               parts ? HE_RETURN_COLLECTED : HE_RETURN_UNKNOWN);
}

/* One evaluation step of a primitive over scalars written as atoms (a
 * literal, or a variable that holds a scalar): HE executes it once, and its
 * value is the scalar it computes. */
static bool he_return_grounded_step(HeReturnAnalysis *analysis,
                                    const Atom *call,
                                    const HeReturnEnvironment *env) {
    SymbolId head = atom_head_symbol_id(call);
    if (head == SYMBOL_ID_NONE ||
        !he_return_primitive(analysis->space, head, call->expr.len))
        return false;
    for (CettaExprIndex i = 1u; i < call->expr.len; i++) {
        const Atom *operand = call->expr.elems[i];
        if (operand->kind == ATOM_EXPR ||
            (operand->kind == ATOM_VAR &&
             he_return_variable(env, operand->var_id) != HE_RETURN_SCALAR))
            return false;
    }
    return true;
}

/* One evaluation step of CALL, where its syntax decides it
 * (prepared_pure_fold_step): the right side of the one equation of its head
 * whose left side the call's syntax matches, instantiated afresh, its
 * variables metavariables from then on; NotReducible where none matches;
 * DYNAMIC where the syntax cannot decide, or two match. */
static HeMinimalFold he_return_fold_step(HeReturnAnalysis *analysis,
                                         const HeReturnEnvironment *env,
                                         Atom *call, Arena *arena,
                                         Atom **result_out) {
    SymbolId head = atom_head_symbol_id(call);
    bool defined = false;
    if (head == SYMBOL_ID_NONE || call->kind != ATOM_EXPR ||
        space_query_effect_for_head(analysis->space, head, &defined) !=
            CETTA_GSLT_QUERY_EFFECT_PURE ||
        !defined)
        return HE_MINIMAL_FOLD_DYNAMIC;
    SpaceEquationCursor cursor;
    SpaceTheoryView theory = space_theory_view_borrow(analysis->space);
    if (!space_theory_view_open_equation_cursor(&theory, head, &cursor))
        return HE_MINIMAL_FOLD_DYNAMIC;
    HeReturnFoldScope scope = {analysis, env};
    Atom *selected = NULL;
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            break;
        SpaceEquationOccurrence occurrence = {0};
        if (step != SPACE_EQUATION_CURSOR_ITEM ||
            !space_equation_occurrence_resolve(id, &occurrence) ||
            !occurrence.equation)
            return HE_MINIMAL_FOLD_DYNAMIC;
        Atom *fresh = cetta_instantiate_frame_syntax(arena,
                                                     occurrence.equation);
        if (!fresh || fresh->kind != ATOM_EXPR || fresh->expr.len != 3u ||
            !atom_is_symbol_id(fresh->expr.elems[0], g_builtin_syms.equals) ||
            fresh->expr.elems[1]->kind != ATOM_EXPR ||
            fresh->expr.elems[1]->expr.len == 0u ||
            !atom_is_symbol_id(fresh->expr.elems[1]->expr.elems[0], head) ||
            !he_return_collect_metavariables(analysis, fresh, 0u))
            return HE_MINIMAL_FOLD_DYNAMIC;
        Bindings matched;
        bindings_init(&matched);
        HeMinimalFold fold = he_minimal_fold_unify(
            fresh->expr.elems[1], call, &matched, arena,
            he_return_fold_metavariable, &scope);
        Atom *rewritten = fold == HE_MINIMAL_FOLD_STATIC
            ? bindings_apply_if_vars(&matched, arena, fresh->expr.elems[2])
            : NULL;
        bindings_free(&matched);
        if (fold == HE_MINIMAL_FOLD_DYNAMIC ||
            (fold == HE_MINIMAL_FOLD_STATIC && (!rewritten || selected)))
            return HE_MINIMAL_FOLD_DYNAMIC;
        if (fold == HE_MINIMAL_FOLD_STATIC)
            selected = rewritten;
    }
    *result_out = selected
        ? selected : atom_symbol_id(arena, g_builtin_syms.not_reducible);
    return *result_out ? HE_MINIMAL_FOLD_STATIC : HE_MINIMAL_FOLD_DYNAMIC;
}

static HeReturnProvenance he_return_function(HeReturnAnalysis *, Atom *,
    const HeReturnDelivery *, HeReturnEnvironment *, uint32_t);

/* The syntax a function returns, delivered
 * (prepared_pure_compile_delivery). */
static HeReturnProvenance he_return_deliver(HeReturnAnalysis *analysis,
    Atom *value, const HeReturnDelivery *delivery, HeReturnEnvironment *env,
    uint32_t depth) {
    Arena *arena = he_return_syntax_arena(analysis);
    if (!value || depth >= 256u)
        return HE_RETURN_UNKNOWN;
    if (delivery->kind == HE_RETURN_DELIVER_CHAIN) {
        Atom *next = he_return_substitute(arena, delivery->var, value,
                                          delivery->template_atom);
        return next ? he_return_function(analysis, next, delivery->outer,
                                         env, depth + 1u)
                    : HE_RETURN_UNKNOWN;
    }
    if (he_return_no_answer(value))
        return HE_RETURN_NONE;
    if (delivery->var) {
        value = he_return_substitute(arena, delivery->var, value,
                                     delivery->template_atom);
        if (!value)
            return HE_RETURN_UNKNOWN;
        if (he_return_no_answer(value))
            return HE_RETURN_NONE;
    }
    return he_return_body(analysis, value, env, depth + 1u);
}

/* A unify in a function's body that only a run decides
 * (prepared_pure_compile_function_unify): both branches continue in the
 * body's continuation, the then branch under the pattern's bind. */
static HeReturnProvenance he_return_function_unify(HeReturnAnalysis *analysis,
    Atom *body, const HeReturnDelivery *delivery, HeReturnEnvironment *env,
    uint32_t depth) {
    uint32_t pattern = 0u;
    uint32_t operand = he_return_unify_operand(env, body, &pattern);
    if (!operand)
        return HE_RETURN_UNKNOWN;
    HeReturnProvenance otherwise = he_return_function(
        analysis, body->expr.elems[4], delivery, env, depth + 1u);
    if (otherwise == HE_RETURN_UNKNOWN)
        return otherwise;
    size_t mark = env->length;
    HeReturnProvenance then = he_return_bind_operand(
            env, body->expr.elems[pattern], body->expr.elems[operand], 0u)
        ? he_return_function(analysis, body->expr.elems[3], delivery, env,
                             depth + 1u)
        : HE_RETURN_UNKNOWN;
    env->length = mark;
    return he_return_join(otherwise, then);
}

/* A function's body in its continuation (prepared_pure_compile_function):
 * return delivers its syntax; a chain runs its computation (one evaluation
 * step of a call, an if-equal, an instruction the syntax decides, or an
 * operation on a value) and continues in its template; a unify continues in
 * the branch the syntax selects, or tests a value when the program runs.
 * Any other body is outside the machine's fragment. */
static HeReturnProvenance he_return_function(HeReturnAnalysis *analysis,
    Atom *body, const HeReturnDelivery *delivery, HeReturnEnvironment *env,
    uint32_t depth) {
    if (!body || depth >= 256u || ++analysis->steps > 32768u)
        return HE_RETURN_UNKNOWN;
    Arena *arena = he_return_syntax_arena(analysis);
    HeReturnFoldScope scope = {analysis, env};
    SymbolId head = atom_head_symbol_id(body);
    CettaExprLen length = body->kind == ATOM_EXPR ? body->expr.len : 0u;
    if (head == g_builtin_syms.return_text && length == 2u)
        return he_return_deliver(analysis, body->expr.elems[1], delivery, env,
                                 depth + 1u);
    /* A function a body runs returns to that body, which HE then answers
     * with NoReturn; the machine continues in it as in its own body. */
    if (head == g_builtin_syms.chain && length == 4u &&
        body->expr.elems[2]->kind == ATOM_VAR) {
        Atom *nested = body->expr.elems[1];
        Atom *var = body->expr.elems[2];
        Atom *rest = body->expr.elems[3];
        Atom *step = NULL;
        bool grounded = false;
        if (atom_head_symbol_id(nested) == g_builtin_syms.eval &&
            nested->expr.len == 2u) {
            Atom *call = nested->expr.elems[1];
            SymbolId call_head = atom_head_symbol_id(call);
            if (call_head == g_builtin_syms.if_equal && call->expr.len == 5u) {
                int equal = he_return_static_equal(call->expr.elems[1],
                                                   call->expr.elems[2], 0u);
                if (equal < 0)
                    return HE_RETURN_UNKNOWN;
                step = call->expr.elems[equal ? 3u : 4u];
            } else if (he_return_grounded_step(analysis, call, env)) {
                grounded = true;
            } else if (call_head == SYMBOL_ID_NONE ||
                       symbol_id_is_builtin(call_head) ||
                       is_grounded_op(call_head) ||
                       he_return_fold_step(analysis, env, call, arena,
                                           &step) != HE_MINIMAL_FOLD_STATIC) {
                return HE_RETURN_UNKNOWN;
            }
            if (step && atom_head_symbol_id(step) == g_builtin_syms.function &&
                step->kind == ATOM_EXPR && step->expr.len == 2u) {
                HeReturnDelivery chained = {HE_RETURN_DELIVER_CHAIN, var, rest,
                                            delivery};
                return he_return_function(analysis, step->expr.elems[1],
                                          &chained, env, depth + 1u);
            }
        } else if (he_minimal_fold_instruction(
                       nested, arena, he_return_fold_metavariable, &scope,
                       &step) != HE_MINIMAL_FOLD_STATIC) {
            step = NULL;
        }
        if (step) {
            Atom *next = he_return_substitute(arena, var, step, rest);
            return next ? he_return_function(analysis, next, delivery, env,
                                             depth + 1u)
                        : HE_RETURN_UNKNOWN;
        }
        size_t mark = env->length;
        HeReturnProvenance result = HE_RETURN_UNKNOWN;
        if (grounded ? he_return_bind(env, var, HE_RETURN_SCALAR)
                     : he_return_decons(env, nested, var))
            result = he_return_function(analysis, rest, delivery, env,
                                        depth + 1u);
        env->length = mark;
        return result;
    }
    if (head == g_builtin_syms.unify && length == 5u) {
        Bindings matched;
        bindings_init(&matched);
        HeMinimalFold fold = he_minimal_fold_unify(
            body->expr.elems[1], body->expr.elems[2], &matched, arena,
            he_return_fold_metavariable, &scope);
        Atom *chosen = fold == HE_MINIMAL_FOLD_STATIC
            ? bindings_apply_if_vars(&matched, arena, body->expr.elems[3])
            : fold == HE_MINIMAL_FOLD_MISMATCH ? body->expr.elems[4] : NULL;
        bindings_free(&matched);
        if (chosen)
            return he_return_function(analysis, chosen, delivery, env,
                                      depth + 1u);
        return fold == HE_MINIMAL_FOLD_DYNAMIC
            ? he_return_function_unify(analysis, body, delivery, env, depth)
            : HE_RETURN_UNKNOWN;
    }
    return HE_RETURN_UNKNOWN;
}

/* An equation's or a macro's body, evaluated: a function there runs in the
 * evaluation step of its call, and what it returns is evaluated under the
 * call's range. */
static HeReturnProvenance he_return_rhs(HeReturnAnalysis *analysis,
                                        const Atom *rhs,
                                        HeReturnEnvironment *env,
                                        uint32_t depth) {
    if (!analysis->prepared ||
        atom_head_symbol_id(rhs) != g_builtin_syms.function ||
        rhs->expr.len != 2u)
        return he_return_body(analysis, rhs, env, depth);
    static const HeReturnDelivery evaluated = {.kind = HE_RETURN_DELIVER_EVAL};
    size_t metavariables = analysis->metavariable_len;
    HeReturnProvenance result = he_return_function(
        analysis, rhs->expr.elems[1], &evaluated, env, depth + 1u);
    analysis->metavariable_len = metavariables;
    return result;
}

/* An instruction evaluated (prepared_pure_compile_eval): what it answers is
 * evaluated in turn.  Where the syntax decides it, that is its answer; a
 * chain whose computation takes a value apart binds the parts and evaluates
 * its template; a unify tests the operand that holds a value, its else
 * evaluated or, where that is Empty or an error, left to the canonical
 * evaluator. */
static HeReturnProvenance he_return_instruction(HeReturnAnalysis *analysis,
                                                const Atom *body,
                                                HeReturnEnvironment *env,
                                                uint32_t depth) {
    Arena *arena = he_return_syntax_arena(analysis);
    HeReturnFoldScope scope = {analysis, env};
    Atom *answered = NULL;
    if (he_minimal_fold_instruction((Atom *)body, arena,
                                    he_return_fold_metavariable, &scope,
                                    &answered) == HE_MINIMAL_FOLD_STATIC &&
        answered != body)
        return he_return_body(analysis, answered, env, depth + 1u);
    size_t mark = env->length;
    HeReturnProvenance result = HE_RETURN_UNKNOWN;
    if (atom_head_symbol_id(body) == g_builtin_syms.chain) {
        if (he_return_decons(env, body->expr.elems[1], body->expr.elems[2]))
            result = he_return_body(analysis, body->expr.elems[3], env,
                                    depth + 1u);
        env->length = mark;
        return result;
    }
    uint32_t pattern = 0u;
    uint32_t operand = he_return_unify_operand(env, body, &pattern);
    if (!operand)
        return HE_RETURN_UNKNOWN;
    const Atom *otherwise = body->expr.elems[4];
    HeReturnProvenance declined =
        atom_is_symbol_id((Atom *)otherwise, g_builtin_syms.empty) ||
                atom_is_error((Atom *)otherwise)
            ? HE_RETURN_NONE
            : he_return_body(analysis, otherwise, env, depth + 1u);
    if (declined == HE_RETURN_UNKNOWN)
        return declined;
    if (he_return_bind_operand(env, body->expr.elems[pattern],
                               body->expr.elems[operand], 0u))
        result = he_return_join(declined,
            he_return_body(analysis, body->expr.elems[3], env, depth + 1u));
    env->length = mark;
    return result;
}

/* The arguments of a macro call: each HE evaluates binds its parameter to
 * its value; a variable given to an Expression parameter is taken as it is,
 * and a value of it that is no expression is HE's type error, which the
 * machine leaves to the canonical evaluator. */
static bool he_return_expansion_arguments(HeReturnAnalysis *analysis,
                                          const HeMacroExpansion *expansion,
                                          const Atom *call,
                                          HeReturnEnvironment *env,
                                          uint32_t depth) {
    for (CettaExprIndex i = 0u; i + 1u < call->expr.len; i++) {
        const Atom *argument = call->expr.elems[i + 1u];
        if (expansion->arguments[i] == HE_MACRO_ARGUMENT_WRITTEN)
            continue;
        if (expansion->arguments[i] == HE_MACRO_ARGUMENT_EXPRESSION_VALUE) {
            const HeReturnVariable *item =
                he_return_lookup(env, argument->var_id);
            if (!item ||
                (item->value & (HE_RETURN_UNKNOWN | HE_RETURN_VARIABLE)))
                return false;
            continue;
        }
        HeReturnProvenance value =
            he_return_body(analysis, argument, env, depth + 1u);
        if (value == HE_RETURN_UNKNOWN || value == HE_RETURN_NONE ||
            !he_return_bind(env, expansion->lhs->expr.elems[i + 1u], value))
            return false;
    }
    return true;
}

/* A macro call evaluated (prepared_pure_try_expand_macro), CALL being one
 * by its signature: its expansion's body evaluated, where its range is not
 * Atom.  A call of range Atom (ANSWERS_SYNTAX) answers syntax as it is,
 * which only a callee given it reads here. */
static HeReturnProvenance he_return_macro(HeReturnAnalysis *analysis,
                                          const Atom *call,
                                          bool answers_syntax,
                                          HeReturnEnvironment *env,
                                          uint32_t depth) {
    HeMacroExpansion expansion;
    if (answers_syntax ||
        analysis->expansion_depth >= HE_RETURN_MAX_EXPANSION_DEPTH ||
        he_macro_expand(analysis->space, he_return_syntax_arena(analysis),
                        (Atom *)call, &expansion) != HE_MACRO_EXPANDED)
        return HE_RETURN_UNKNOWN;
    HeReturnProvenance result = HE_RETURN_UNKNOWN;
    size_t metavariables = analysis->metavariable_len;
    size_t mark = env->length;
    if (he_return_collect_metavariables(analysis, expansion.fresh, 0u) &&
        he_return_expansion_arguments(analysis, &expansion, call, env,
                                      depth)) {
        analysis->expansion_depth++;
        result = he_return_rhs(analysis, expansion.body, env, depth + 1u);
        analysis->expansion_depth--;
    }
    env->length = mark;
    analysis->metavariable_len = metavariables;
    return result;
}

/* A call of a macro of range Atom whose answered syntax goes to DELIVERY
 * (prepared_pure_compile_expansion_body): its function runs, or its body
 * is that syntax. */
static HeReturnProvenance he_return_syntax(HeReturnAnalysis *analysis,
                                           Atom *call,
                                           const HeReturnDelivery *delivery,
                                           HeReturnEnvironment *env,
                                           uint32_t depth) {
    HeMacroExpansion expansion;
    if (he_macro_expand(analysis->space, he_return_syntax_arena(analysis),
                        call, &expansion) != HE_MACRO_EXPANDED ||
        !expansion.answers_syntax)
        return HE_RETURN_UNKNOWN;
    size_t metavariables = analysis->metavariable_len;
    size_t mark = env->length;
    HeReturnProvenance result = HE_RETURN_UNKNOWN;
    Atom *body = expansion.body;
    if (he_return_collect_metavariables(analysis, expansion.fresh, 0u) &&
        he_return_expansion_arguments(analysis, &expansion, call, env,
                                      depth) &&
        !atom_is_symbol_id(body, g_builtin_syms.not_reducible))
        result = atom_head_symbol_id(body) == g_builtin_syms.function &&
                body->expr.len == 2u
            ? he_return_function(analysis, body->expr.elems[1], delivery, env,
                                 depth + 1u)
            : he_return_deliver(analysis, body, delivery, env, depth + 1u);
    env->length = mark;
    analysis->metavariable_len = metavariables;
    return result;
}

/* A call (g ... A ...) whose one argument A calls a macro of range Atom
 * (prepared_pure_try_inline_syntax_consumer): HE evaluates g's other
 * arguments, gives g the syntax A answers as that argument's value, and
 * evaluates g's body.  Where g is one equation over distinct variables that
 * takes values, its body is read in each of A's returns, the returned
 * syntax in place of its parameter.  False where CALL is no such call. */
static bool he_return_consumer(HeReturnAnalysis *analysis, const Atom *call,
                               HeReturnEnvironment *env, uint32_t depth,
                               HeReturnProvenance *result) {
    if (call->expr.len < 2u || call->expr.elems[0]->kind != ATOM_SYMBOL)
        return false;
    CettaExprLen arity = call->expr.len - 1u;
    SymbolId head = call->expr.elems[0]->sym_id;
    Atom *equation = space_single_linear_equation(analysis->space, head);
    if (!equation ||
        !cetta_prepared_pure_head_takes_values(analysis->space, head, arity))
        return false;
    CettaExprLen syntax_index = arity;
    for (CettaExprLen i = 0u; i < arity; i++) {
        HeMacroArgument arguments[HE_MACRO_MAX_ARITY];
        bool answers_syntax = false;
        Atom *argument = call->expr.elems[i + 1u];
        if (argument->kind != ATOM_EXPR ||
            !he_macro_signature(analysis->space, argument, arguments,
                                &answers_syntax) ||
            !answers_syntax)
            continue;
        if (syntax_index != arity)
            return false;
        syntax_index = i;
    }
    if (syntax_index == arity)
        return false;
    Arena *arena = he_return_syntax_arena(analysis);
    Atom *fresh = cetta_instantiate_frame_syntax(arena, equation);
    Atom *lhs = fresh && fresh->kind == ATOM_EXPR && fresh->expr.len == 3u
        ? fresh->expr.elems[1] : NULL;
    if (!lhs || lhs->kind != ATOM_EXPR ||
        lhs->expr.len != (CettaExprLen)(arity + 1u))
        return false;
    *result = HE_RETURN_UNKNOWN;
    if (analysis->expansion_depth >= HE_RETURN_MAX_EXPANSION_DEPTH)
        return true;
    size_t metavariables = analysis->metavariable_len;
    size_t mark = env->length;
    bool ok = he_return_collect_metavariables(analysis, fresh, 0u);
    for (CettaExprLen i = 0u; ok && i < arity; i++) {
        if (i == syntax_index)
            continue;
        HeReturnProvenance value = he_return_body(
            analysis, call->expr.elems[i + 1u], env, depth + 1u);
        ok = value != HE_RETURN_UNKNOWN && value != HE_RETURN_NONE &&
            he_return_bind(env, lhs->expr.elems[i + 1u], value);
    }
    if (ok) {
        HeReturnDelivery into_body = {HE_RETURN_DELIVER_EVAL,
                                      lhs->expr.elems[syntax_index + 1u],
                                      fresh->expr.elems[2], NULL};
        analysis->expansion_depth++;
        *result = he_return_syntax(analysis, call->expr.elems[syntax_index + 1u],
                                   &into_body, env, depth + 1u);
        analysis->expansion_depth--;
    }
    env->length = mark;
    analysis->metavariable_len = metavariables;
    return true;
}

/* An application whose head a run binds
 * (prepared_pure_bound_head_builds_data): the machine builds it as data
 * where the head's value is data (a number or a string, or a symbol that
 * nothing defines or types) and leaves any other to the canonical
 * evaluator.  HE evaluates such data's fields and finds the application
 * unchanged: a value at every node, where the head holds a scalar, each
 * field is a value, and no equation's head may be other than a symbol. */
static HeReturnProvenance he_return_bound_head(HeReturnAnalysis *analysis,
                                               const Atom *body,
                                               HeReturnEnvironment *env,
                                               uint32_t depth) {
    if (he_return_variable(env, body->expr.elems[0]->var_id) !=
            HE_RETURN_SCALAR ||
        space_equations_may_match_unnamed_head(analysis->space))
        return HE_RETURN_UNKNOWN;
    for (CettaExprIndex i = 1u; i < body->expr.len; i++) {
        HeReturnProvenance field =
            he_return_body(analysis, body->expr.elems[i], env, depth + 1u);
        if (field == HE_RETURN_NONE ||
            (field & ~(unsigned)HE_RETURN_VALUE))
            return HE_RETURN_UNKNOWN;
    }
    return HE_RETURN_COMPLETED;
}

/* Check a finite-return invariant for a recursive call family. Recursive
 * uses assume one candidate, while every equation must preserve it. No
 * assumption authorizes a mixed raw/completed return. */
static HeReturnProvenance he_return_call(HeReturnAnalysis *analysis, SymbolId head,
    const HeReturnProvenance *arguments, CettaExprLen arity, uint32_t depth) {
    /* A declared range can make an authored RHS data (not interpreted code).
     * That caller-demand boundary retains its canonical source owner, except
     * for a value-class signature (Number, String, Bool, %Undefined%), whose
     * RHS is code as an untyped head's.  HE evaluates its answer again at a
     * class range: a value of that class answers itself, and any other
     * answer is HE's type error, which takes no further evaluation.  So such
     * a head's answers are scalars where its bodies' are. */
    bool checks_range = false;
    bool structural_range = false;
    SpaceTheoryView view = space_theory_view_borrow(analysis->space);
    if (space_theory_view_head_declares_type(&view, head) &&
        !cetta_prepared_pure_value_signature(analysis->space, head, arity,
                                             &checks_range,
                                             &structural_range)) {
        /* A range written as one parameter's type variable: HE evaluates the
         * answer again at that argument's type.  On a scalar argument, where
         * no symbol is declared at a metatype's name, that type is a class,
         * a symbol's declared type or %Undefined%, none of which leaves the
         * answer as data, so the answers are scalars where the bodies' are,
         * as at a class range. */
        CettaExprLen parameter = 0u;
        SpaceTheoryView theory = space_theory_view_borrow(analysis->space);
        if (!cetta_prepared_pure_parameter_range(analysis->space, head, arity,
                                                 &parameter) ||
            parameter >= arity || arguments[parameter] != HE_RETURN_SCALAR ||
            !space_theory_view_scalar_types_name_no_metatype(&theory))
            return HE_RETURN_UNKNOWN;
        checks_range = true;
    }
    for (HeReturnAssumption *at = analysis->assumptions; at; at = at->parent) {
        if (at->head != head || at->arity != arity) continue;
        bool same = true;
        for (CettaExprIndex i = 0u; same && i < arity; i++)
            same = at->arguments[i] == arguments[i];
        if (same) {
            at->consulted = true;
            return at->expected;
        }
    }
    const HeReturnProvenance candidates[] = {
        HE_RETURN_SCALAR, HE_RETURN_SCALAR | HE_RETURN_COMPLETED,
        HE_RETURN_SCALAR | HE_RETURN_RAW, HE_RETURN_SCALAR | HE_RETURN_COLLECTED,
        HE_RETURN_SCALAR | HE_RETURN_STUCK,
        HE_RETURN_SCALAR | HE_RETURN_VARIABLE,
        HE_RETURN_SCALAR | HE_RETURN_VARIABLE | HE_RETURN_COMPLETED,
        HE_RETURN_SCALAR | HE_RETURN_VARIABLE | HE_RETURN_RAW,
        HE_RETURN_SCALAR | HE_RETURN_VARIABLE | HE_RETURN_COLLECTED};
    for (size_t trial = 0u; trial < sizeof(candidates) / sizeof(candidates[0]); trial++) {
        if ((candidates[trial] & HE_RETURN_STUCK) && !analysis->marks_roots)
            continue;
        HeReturnAssumption assumption = {analysis->assumptions, head, arity,
                                         arguments, candidates[trial]};
        analysis->assumptions = &assumption;
        HeReturnProvenance result = HE_RETURN_NONE;
        bool total = false;
        SpaceEquationCursor cursor;
        SpaceTheoryView theory = space_theory_view_borrow(analysis->space);
        if (!space_theory_view_open_rule_cursor(
                &theory, head, eval_admitted_rule_forms(), &cursor)) {
            analysis->assumptions = assumption.parent;
            return HE_RETURN_UNKNOWN;
        }
        for (;;) {
            SpaceEquationOccurrenceId id;
            SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
            if (step == SPACE_EQUATION_CURSOR_END) break;
            SpaceEquationOccurrence occurrence;
            if (step != SPACE_EQUATION_CURSOR_ITEM ||
                !space_rule_occurrence_resolve(id, eval_admitted_rule_forms(), &occurrence)) {
                result = HE_RETURN_UNKNOWN;
                break;
            }
            const Atom *lhs = occurrence.lhs;
            if (!lhs || lhs->kind != ATOM_EXPR || lhs->expr.len != arity + 1u)
                continue;
            HeReturnEnvironment env = {0};
            bool general = true, valid = true;
            for (CettaExprIndex i = 0u; valid && i < arity; i++) {
                const Atom *parameter = lhs->expr.elems[i + 1u];
                general &= parameter->kind == ATOM_VAR;
                for (CettaExprIndex j = 0u; general && j < i; j++)
                    general = !var_id_eq(parameter->var_id,
                                         lhs->expr.elems[j + 1u]->var_id);
                valid = he_return_bind(&env, parameter, arguments[i]);
            }
            total |= general;
            HeReturnProvenance branch = valid
                ? he_return_rhs(analysis, occurrence.rhs, &env, depth + 1u)
                : HE_RETURN_UNKNOWN;
            free(env.items);
            result = he_return_join(result, branch);
            if (result == HE_RETURN_UNKNOWN) break;
        }
        analysis->assumptions = assumption.parent;
        /* A call no equation matches is HE's answer as written; where the
         * consumer declines such a call instead, a head whose range is
         * checked answers only what its equations answer. */
        if (!total && !(checks_range && analysis->declines_unmatched))
            result = he_return_join(result, HE_RETURN_COMPLETED);
        if (checks_range && result != HE_RETURN_SCALAR)
            return HE_RETURN_UNKNOWN;
        /* A structural range: HE evaluates the answer again there, which a
         * value checked at the range answers as it is. */
        if (structural_range &&
            (result & (HE_RETURN_RAW | HE_RETURN_COLLECTED |
                       HE_RETURN_VARIABLE | HE_RETURN_UNKNOWN)))
            return HE_RETURN_UNKNOWN;
        if (result != HE_RETURN_UNKNOWN &&
            (((unsigned)result & ~(unsigned)candidates[trial]) == 0u))
            return result;
        /* A reading that took nothing from its assumption is every later
         * trial's reading too: it is answered by the first later candidate
         * that covers it, as those trials would answer it. */
        if (!assumption.consulted) {
            for (size_t later = trial + 1u;
                 result != HE_RETURN_UNKNOWN &&
                 later < sizeof(candidates) / sizeof(candidates[0]); later++) {
                if ((candidates[later] & HE_RETURN_STUCK) && !analysis->marks_roots)
                    continue;
                if (((unsigned)result & ~(unsigned)candidates[later]) == 0u)
                    return result;
            }
            return HE_RETURN_UNKNOWN;
        }
    }
    return HE_RETURN_UNKNOWN;
}

static HeReturnProvenance he_return_body(HeReturnAnalysis *analysis,
    const Atom *body, HeReturnEnvironment *env, uint32_t depth) {
    if (!body || depth >= 256u || ++analysis->steps > 32768u)
        return HE_RETURN_UNKNOWN;
    /* The current compiled backends do not carry this input demand marker
     * through every source/slot realization. Preserve its canonical entry. */
    if (atom_is_he_evaluated(body)) return HE_RETURN_UNKNOWN;
    if (body->kind == ATOM_SYMBOL && body->sym_id == g_builtin_syms.not_reducible)
        return HE_RETURN_UNKNOWN;
    /* Empty evaluated has no value: HE drops the alternative, and an
     * application with an Empty argument or field with it. */
    if (body->kind == ATOM_SYMBOL && body->sym_id == g_builtin_syms.empty)
        return HE_RETURN_NONE;
    if (body->kind == ATOM_VAR) {
        /* A whole template evaluates its value again: a value answers
         * itself, while raw data and a collected tuple are read as code. */
        HeReturnProvenance bound = he_return_variable(env, body->var_id);
        return (bound & (HE_RETURN_RAW | HE_RETURN_COLLECTED))
            ? HE_RETURN_UNKNOWN : bound;
    }
    if (body->kind != ATOM_EXPR || !body->expr.len) {
        if (body->kind == ATOM_SYMBOL && eval_space_has_equations(analysis->space, body->sym_id)) {
            SpaceEquationCursor cursor;
            SpaceTheoryView theory = space_theory_view_borrow(analysis->space);
            if (!space_theory_view_open_rule_cursor(
                    &theory, body->sym_id, eval_admitted_rule_forms(), &cursor))
                return HE_RETURN_UNKNOWN;
            for (;;) {
                SpaceEquationOccurrenceId id;
                SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
                if (step == SPACE_EQUATION_CURSOR_END) break;
                SpaceEquationOccurrence occurrence;
                if (step != SPACE_EQUATION_CURSOR_ITEM ||
                    !space_rule_occurrence_resolve(id, eval_admitted_rule_forms(), &occurrence) ||
                    !occurrence.lhs || occurrence.lhs->kind != ATOM_EXPR)
                    return HE_RETURN_UNKNOWN;
            }
        }
        return HE_RETURN_SCALAR;
    }
    SymbolId head = atom_head_symbol_id(body);
    CettaExprLen length = body->expr.len;
    if (head == g_builtin_syms.new_state || head == g_builtin_syms.new_space ||
        head == g_builtin_syms.change_state_bang || head == g_builtin_syms.add_atom ||
        head == g_builtin_syms.remove_atom)
        return HE_RETURN_SCALAR;
    if (head == g_builtin_syms.let && length == 4u) {
        HeReturnProvenance value = he_return_body(analysis, body->expr.elems[2], env, depth + 1u);
        if (value == HE_RETURN_NONE || value == HE_RETURN_UNKNOWN) return value;
        size_t mark = env->length;
        HeReturnProvenance result = he_return_bind(env, body->expr.elems[1], value)
            ? he_return_body(analysis, body->expr.elems[3], env, depth + 1u)
            : HE_RETURN_UNKNOWN;
        env->length = mark;
        return result;
    }
    if (head == g_builtin_syms.if_text && (length == 3u || length == 4u)) {
        bool truth;
        if (!petta_semantics_truth_value(body->expr.elems[1], &truth) &&
            (!he_execution_condition_head(atom_head_symbol_id(body->expr.elems[1])) ||
             expr_nargs(body->expr.elems[1]) != 2u))
            return HE_RETURN_UNKNOWN;
        HeReturnProvenance condition = he_return_body(analysis, body->expr.elems[1], env, depth + 1u);
        if (condition & (HE_RETURN_UNKNOWN | HE_RETURN_RAW | HE_RETURN_VARIABLE))
            return HE_RETURN_UNKNOWN;
        HeReturnProvenance yes = he_return_body(analysis, body->expr.elems[2], env, depth + 1u);
        HeReturnProvenance no = length == 4u
            ? he_return_body(analysis, body->expr.elems[3], env, depth + 1u) : HE_RETURN_NONE;
        return he_return_join(yes, no);
    }
    if (head == g_builtin_syms.superpose && length == 2u &&
        body->expr.elems[1]->kind == ATOM_VAR) {
        /* The items of a collected tuple, each evaluated again: a value. */
        HeReturnProvenance items =
            he_return_variable(env, body->expr.elems[1]->var_id);
        return items == HE_RETURN_COLLECTED ? HE_RETURN_VALUE : HE_RETURN_UNKNOWN;
    }
    if (head == g_builtin_syms.superpose && length == 2u &&
        body->expr.elems[1]->kind == ATOM_EXPR) {
        const Atom *items = body->expr.elems[1];
        HeReturnProvenance result = HE_RETURN_NONE;
        for (CettaExprIndex i = 0u; i < items->expr.len; i++)
            result = he_return_join(result,
                he_return_body(analysis, items->expr.elems[i], env, depth + 1u));
        return result;
    }
    if (eval_is_reify_head(head) && length == 2u) {
        /* collapse answers the tuple of its argument's values, unmarked (its
         * range is Atom), each item keeping the marks its evaluation set. */
        HeReturnProvenance child = he_return_body(analysis, body->expr.elems[1], env, depth + 1u);
        return (child & ~(unsigned)HE_RETURN_VALUE) ? HE_RETURN_UNKNOWN
            : HE_RETURN_COLLECTED;
    }
    if (head == g_builtin_syms.case_text && length == 3u &&
        body->expr.elems[2]->kind == ATOM_EXPR) {
        HeReturnProvenance value = he_return_body(analysis, body->expr.elems[1], env, depth + 1u);
        if (value == HE_RETURN_UNKNOWN) return value;
        if (value == HE_RETURN_NONE) value = HE_RETURN_SCALAR;
        const Atom *branches = body->expr.elems[2];
        HeReturnProvenance result = HE_RETURN_NONE;
        for (CettaExprIndex i = 0u; i < branches->expr.len; i++) {
            const Atom *branch = branches->expr.elems[i];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u)
                return HE_RETURN_UNKNOWN;
            size_t mark = env->length;
            HeReturnProvenance atom = he_return_bind(env, branch->expr.elems[0], value)
                ? he_return_body(analysis, branch->expr.elems[1], env, depth + 1u)
                : HE_RETURN_UNKNOWN;
            env->length = mark;
            result = he_return_join(result, atom);
        }
        return result;
    }
    if (head == g_builtin_syms.unique_atom || head == g_builtin_syms.union_atom ||
        head == g_builtin_syms.intersection_atom || head == g_builtin_syms.subtraction_atom) {
        /* Tuples in, a tuple of their items out; an operand that is not a
         * collected tuple held by a variable is data this reading keeps
         * unknown. */
        for (CettaExprIndex i = 1u; i < length; i++) {
            const Atom *operand = body->expr.elems[i];
            if (operand->kind != ATOM_VAR ||
                he_return_variable(env, operand->var_id) != HE_RETURN_COLLECTED)
                return HE_RETURN_UNKNOWN;
        }
        return length > 1u ? HE_RETURN_COLLECTED : HE_RETURN_UNKNOWN;
    }
    if (head == g_builtin_syms.match && length == 4u) {
        /* A match answers its template evaluated with the atom's parts bound:
         * the template's value. */
        size_t mark = env->length;
        HeReturnProvenance result = he_return_bind_atom(env, body->expr.elems[2])
            ? he_return_body(analysis, body->expr.elems[3], env, depth + 1u)
            : HE_RETURN_UNKNOWN;
        env->length = mark;
        return result;
    }
    if (head == g_builtin_syms.match || head == g_builtin_syms.case_text ||
        he_execution_collection(head) ||
        he_library_stream_aggregate(analysis->space, body) != SYMBOL_ID_NONE)
        return HE_RETURN_UNKNOWN;
    if (head == g_builtin_syms.empty_form) return HE_RETURN_NONE;
    if (analysis->prepared &&
        ((head == g_builtin_syms.chain && length == 4u &&
          body->expr.elems[2]->kind == ATOM_VAR) ||
         (head == g_builtin_syms.unify && length == 5u)))
        return he_return_instruction(analysis, body, env, depth);
    if (analysis->prepared && body->expr.elems[0]->kind == ATOM_VAR)
        return he_return_bound_head(analysis, body, env, depth);
    bool has_equations = head != SYMBOL_ID_NONE &&
        eval_space_has_equations(analysis->space, head);
    if (has_equations && (analysis->marks_roots || analysis->prepared)) {
        /* A call of a definition that takes some arguments as written (a
         * quote or a macro), or of one that takes every argument as a value
         * and is given the syntax a macro call answers: a head is at most
         * one of the two, as one that takes values declares no parameter
         * Atom or Expression. */
        HeMacroArgument signature[HE_MACRO_MAX_ARITY];
        bool answers_syntax = false;
        HeReturnProvenance read = HE_RETURN_NONE;
        if (he_macro_signature(analysis->space, (Atom *)body, signature,
                               &answers_syntax)) {
            if (he_return_quote(analysis, body, signature, env, depth, &read))
                return read;
            if (analysis->prepared)
                return he_return_macro(analysis, body, answers_syntax, env,
                                       depth);
        } else if (analysis->prepared &&
                   he_return_consumer(analysis, body, env, depth, &read)) {
            return read;
        }
    }
    bool math_primitive =
        !has_equations &&
        ((length == 2u &&
          (head == g_builtin_syms.abs_math ||
           head == g_builtin_syms.sqrt_math ||
           head == g_builtin_syms.trunc_math ||
           head == g_builtin_syms.ceil_math ||
           head == g_builtin_syms.floor_math ||
           head == g_builtin_syms.round_math ||
           head == g_builtin_syms.sin_math ||
           head == g_builtin_syms.asin_math ||
           head == g_builtin_syms.cos_math ||
           head == g_builtin_syms.acos_math ||
           head == g_builtin_syms.tan_math ||
           head == g_builtin_syms.atan_math ||
           head == g_builtin_syms.isnan_math ||
           head == g_builtin_syms.isinf_math ||
           head == g_builtin_syms.lib_math_exp ||
           head == g_builtin_syms.lib_math_ln)) ||
         (length == 3u &&
          (head == g_builtin_syms.pow_math ||
           head == g_builtin_syms.log_math ||
           head == g_builtin_syms.lib_math_quot ||
           head == g_builtin_syms.lib_math_rem ||
           head == g_builtin_syms.lib_math_div ||
           head == g_builtin_syms.lib_math_mod ||
           head == g_builtin_syms.lib_math_floor_div ||
           head == g_builtin_syms.lib_math_floor_mod ||
           head == g_builtin_syms.lib_math_min ||
           head == g_builtin_syms.lib_math_max)) ||
         (length == 4u &&
          head == g_builtin_syms.lib_math_clamp));
    bool primitive = (((he_execution_intrinsic(head) && head != g_builtin_syms.let &&
        head != g_builtin_syms.if_text) ||
        he_return_numeric_test(analysis->space, head)) && length == 3u) ||
        math_primitive;
    CettaExprLen arity = length - 1u;
    if (!cetta_expr_len_mul_fits_size(arity, sizeof(HeReturnProvenance)))
        return HE_RETURN_UNKNOWN;
    HeReturnProvenance local[8];
    HeReturnProvenance *arguments = arity <= 8u ? local
        : cetta_fallible_malloc((size_t)arity * sizeof(*arguments));
    if (arity > 8u && !arguments) return HE_RETURN_UNKNOWN;
    HeReturnProvenance result = HE_RETURN_NONE;
    bool valid = true;
    for (CettaExprIndex i = 0u; i < arity; i++) {
        arguments[i] = he_return_body(analysis, body->expr.elems[i + 1u], env, depth + 1u);
        valid &= arguments[i] != HE_RETURN_UNKNOWN && arguments[i] != HE_RETURN_NONE;
    }
    if (!valid) result = HE_RETURN_UNKNOWN;
    else if (primitive) {
        result = HE_RETURN_SCALAR;
        for (CettaExprIndex i = 0u; i < arity; i++)
            if (arguments[i] & (HE_RETURN_RAW | HE_RETURN_VARIABLE |
                                HE_RETURN_COLLECTED))
                result = HE_RETURN_UNKNOWN;
    }
    else if (has_equations)
        result = he_return_call(analysis, head, arguments, arity, depth + 1u);
    else if (he_return_native_answers_as_is(analysis, body, arguments, arity))
        result = (HeReturnProvenance)(HE_RETURN_RAW | HE_RETURN_SCALAR);
    else if ((head != SYMBOL_ID_NONE && !symbol_id_is_builtin(head) && !is_grounded_op(head) &&
               (!space_theory_view_head_declares_type(
                    &(SpaceTheoryView){.space = analysis->space}, head) ||
                cetta_prepared_pure_he_checked_constructor(analysis->space,
                                                           head, arity)) &&
               !space_equations_may_match_unnamed_head(analysis->space)) ||
             he_execution_scalar_head_inert(analysis->space, (Atom *)body)) {
        /* A constructor over values is a value at every node; a raw or
         * collected field is read again as code where HE evaluates the
         * fields, so its marks are unknown, as are a quote's, which keeps
         * fields unmarked under its marked root. */
        result = HE_RETURN_COMPLETED;
        for (CettaExprIndex i = 0u; i < arity; i++) {
            if (arguments[i] & (HE_RETURN_RAW | HE_RETURN_COLLECTED |
                                HE_RETURN_STUCK))
                result = HE_RETURN_UNKNOWN;
            else if (result != HE_RETURN_UNKNOWN &&
                     (arguments[i] & HE_RETURN_VARIABLE))
                result = (HeReturnProvenance)(result | HE_RETURN_VARIABLE);
        }
    }
    else result = HE_RETURN_UNKNOWN;
    if (arguments != local) free(arguments);
    return result;
}

/* Whether every expression node of `value` with fields carries HE's
 * evaluated mark: a value HE marked at every node.  A value too large to
 * walk here is not known to be one. */
static bool he_return_marked_throughout(const Atom *value) {
    if (atom_is_he_evaluated_throughout(value))
        return true;
    const Atom *inline_stack[32];
    const Atom **stack = inline_stack;
    size_t len = 0u, cap = sizeof(inline_stack) / sizeof(inline_stack[0]);
    size_t budget = 4096u;
    bool marked = true;
    stack[len++] = value;
    while (len > 0u && marked) {
        const Atom *current = stack[--len];
        if (!current || current->kind != ATOM_EXPR || current->expr.len == 0u)
            continue;
        if (!atom_is_he_evaluated(current) || budget-- == 0u) {
            marked = false;
            break;
        }
        if (len + current->expr.len > cap) {
            size_t next = cap;
            while (next < len + current->expr.len)
                next *= 2u;
            const Atom **grown = cetta_fallible_malloc(sizeof(*grown) * next);
            if (!grown) {
                marked = false;
                break;
            }
            memcpy(grown, stack, sizeof(*grown) * len);
            if (stack != inline_stack)
                free(stack);
            stack = grown;
            cap = next;
        }
        for (CettaExprIndex i = 0u; i < current->expr.len; i++)
            stack[len++] = current->expr.elems[i];
    }
    if (stack != inline_stack)
        free(stack);
    return marked;
}

/* How HE treats a prepared answer the evaluator expects at a type E.  HE
 * evaluates an untyped head's results again at E, and `if`'s branches too
 * (its range variable takes E), so a value they carry is checked at E.  A
 * head with a declared function type first matches its range R with E,
 * then evaluates its own results at R, never at E: at %Undefined% or Atom
 * nothing is checked, an Expression range is checked only by E itself, at
 * R = E a value of R passes unchanged, and at any other R HE's type error
 * names the call.  So the machine's
 * answer is cast at E where every answer reaches it through untyped heads
 * and `if` alone, is left as it is where every answer leaves a range that
 * checks nothing, and is the canonical evaluator's otherwise. */
typedef struct HeCastAssumption {
    struct HeCastAssumption *parent;
    SymbolId head;
    CettaExprLen arity;
} HeCastAssumption;

typedef struct {
    Space *space;
    Arena *arena;
    Atom *expected;
    uint32_t steps;
    HeCastAssumption *assumptions;
} HeCastAnalysis;

static HeExpectedCast he_cast_join(HeExpectedCast left, HeExpectedCast right) {
    if (left == HE_CAST_NEUTRAL) return right;
    if (right == HE_CAST_NEUTRAL) return left;
    return left == right ? left : HE_CAST_DECLINE;
}

/* The range of the one function type of `arity` parameters that the
 * operator `op` has, as the evaluator types it (a native's included): 1
 * with *range set, 0 where it has no type, -1 otherwise. */
static int he_cast_head_range(HeCastAnalysis *analysis, Atom *op,
                              CettaExprLen arity, Atom **range) {
    Atom **types = NULL;
    uint32_t count = eval_get_atom_types_profiled(
        analysis->space, analysis->arena, op, &types);
    int found = 0;
    bool declared = false;
    for (uint32_t i = 0u; i < count && found >= 0; i++) {
        Atom *type = types[i];
        if (!type || atom_is_symbol_id(type, g_builtin_syms.undefined_type))
            continue;
        declared = true;
        if (type->kind == ATOM_EXPR &&
            type->expr.len == (CettaExprLen)(arity + 2u) &&
            atom_is_symbol_id(type->expr.elems[0], g_builtin_syms.arrow)) {
            if (found) { found = -1; break; }
            *range = type->expr.elems[type->expr.len - 1u];
            found = 1;
        }
    }
    free(types);
    return found != 0 ? found : (declared ? -1 : 0);
}

static HeExpectedCast he_cast_head(HeCastAnalysis *analysis, SymbolId head,
                                   CettaExprLen arity, uint32_t depth);

static HeExpectedCast he_cast_body(HeCastAnalysis *analysis, const Atom *body,
                                   uint32_t depth) {
    if (!body || depth >= 64u || ++analysis->steps > 4096u)
        return HE_CAST_DECLINE;
    if (body->kind != ATOM_EXPR || body->expr.len == 0u) {
        /* Empty is no answer: nothing of it is cast. */
        if (body->kind == ATOM_SYMBOL && body->sym_id == g_builtin_syms.empty)
            return HE_CAST_NEUTRAL;
        /* A symbol with equations is a call HE evaluates. */
        if (body->kind == ATOM_SYMBOL &&
            eval_space_has_equations(analysis->space, body->sym_id))
            return HE_CAST_DECLINE;
        return HE_CAST_AT_EXPECTED;
    }
    SymbolId head = atom_head_symbol_id(body);
    if (head == SYMBOL_ID_NONE)
        return HE_CAST_DECLINE;
    CettaExprLen arity = body->expr.len - 1u;
    if (head == g_builtin_syms.if_text && arity == 3u)
        return he_cast_join(
            he_cast_body(analysis, body->expr.elems[2], depth + 1u),
            he_cast_body(analysis, body->expr.elems[3], depth + 1u));
    Atom *range = NULL;
    int declared = he_cast_head_range(analysis, body->expr.elems[0], arity,
                                      &range);
    if (declared < 0)
        return HE_CAST_DECLINE;
    if (declared > 0) {
        if (atom_is_symbol_id(range, g_builtin_syms.undefined_type) ||
            atom_is_symbol_id(range, g_builtin_syms.atom))
            return HE_CAST_NONE;
        /* HE matches an Expression range with E before it reads the range
         * as %Undefined%: only at E = Expression is the answer left as it
         * is, and any other E rejects the call. */
        if (atom_is_symbol_id(range, g_builtin_syms.expression))
            return atom_is_symbol_id(analysis->expected,
                                     g_builtin_syms.expression)
                ? HE_CAST_NONE : HE_CAST_DECLINE;
        return !atom_has_vars(range) && analysis->expected &&
                atom_eq(range, analysis->expected)
            ? HE_CAST_NEUTRAL : HE_CAST_DECLINE;
    }
    if (eval_space_has_equations(analysis->space, head))
        return he_cast_head(analysis, head, arity, depth + 1u);
    /* An undeclared constructor: a value HE checks at E. */
    return HE_CAST_AT_EXPECTED;
}

/* An untyped head's results at E: the join over its equations' bodies, a
 * call to a head already being read taking the least mode. */
static HeExpectedCast he_cast_head(HeCastAnalysis *analysis, SymbolId head,
                                   CettaExprLen arity, uint32_t depth) {
    for (HeCastAssumption *at = analysis->assumptions; at; at = at->parent)
        if (at->head == head && at->arity == arity)
            return HE_CAST_NEUTRAL;
    HeCastAssumption assumption = {analysis->assumptions, head, arity};
    analysis->assumptions = &assumption;
    HeExpectedCast result = HE_CAST_NEUTRAL;
    bool any = false;
    SpaceEquationCursor cursor;
    SpaceTheoryView theory = space_theory_view_borrow(analysis->space);
    if (!space_theory_view_open_rule_cursor(
            &theory, head, eval_admitted_rule_forms(), &cursor)) {
        result = HE_CAST_DECLINE;
    } else {
        for (;;) {
            SpaceEquationOccurrenceId id;
            SpaceEquationCursorStep step =
                space_equation_cursor_next(&cursor, &id);
            if (step == SPACE_EQUATION_CURSOR_END) break;
            SpaceEquationOccurrence occurrence;
            if (step != SPACE_EQUATION_CURSOR_ITEM ||
                !space_rule_occurrence_resolve(id, eval_admitted_rule_forms(),
                                               &occurrence)) {
                result = HE_CAST_DECLINE;
                break;
            }
            const Atom *lhs = occurrence.lhs;
            if (!lhs || lhs->kind != ATOM_EXPR ||
                lhs->expr.len != (CettaExprLen)(arity + 1u))
                continue;
            any = true;
            result = he_cast_join(result,
                he_cast_body(analysis, occurrence.rhs, depth + 1u));
            if (result == HE_CAST_DECLINE) break;
        }
    }
    analysis->assumptions = assumption.parent;
    return any ? result : HE_CAST_DECLINE;
}

typedef struct {
    const Space *space;
    SpaceTheoryToken program;
    SymbolId head;
    CettaExprLen arity;
    Atom *expected;
    Arena expected_arena;
    bool arena_ready;
    bool ready;
    HeExpectedCast mode;
} HeCastMemo;

static _Thread_local HeCastMemo g_he_cast_memo[8];

/* How the answers of `call`, an untyped head's call the evaluator expects at
 * `expected`, meet that type: the static reading above, kept per program,
 * head and expected type. */
static HeExpectedCast he_expected_cast(Space *space, Atom *call,
                                       Atom *expected) {
    if (!space || !call || call->kind != ATOM_EXPR || !call->expr.len ||
        !expected || atom_has_vars(expected))
        return HE_CAST_DECLINE;
    SymbolId head = atom_head_symbol_id(call);
    if (head == SYMBOL_ID_NONE)
        return HE_CAST_DECLINE;
    CettaExprLen arity = call->expr.len - 1u;
    size_t slot = ((size_t)head * 31u + arity) & 7u;
    HeCastMemo *memo = &g_he_cast_memo[slot];
    if (memo->ready && memo->space == space && memo->head == head &&
        memo->arity == arity && atom_eq(memo->expected, expected) &&
        space_theory_token_is_current(memo->program))
        return memo->mode;
    Arena scratch;
    arena_init(&scratch);
    HeCastAnalysis analysis = {.space = space, .arena = &scratch,
                               .expected = expected};
    HeExpectedCast mode = eval_space_has_equations(space, head)
        ? he_cast_head(&analysis, head, arity, 0u) : HE_CAST_DECLINE;
    arena_free(&scratch);
    if (memo->arena_ready)
        arena_free(&memo->expected_arena);
    arena_init(&memo->expected_arena);
    memo->arena_ready = true;
    memo->expected = atom_deep_copy(&memo->expected_arena, expected);
    memo->space = space;
    memo->program = space_theory_token(space);
    memo->head = head;
    memo->arity = arity;
    memo->mode = mode;
    memo->ready = memo->expected != NULL;
    return mode;
}

/* The marks a call's answers take, by the provenance the return classifier
 * gives it, or HE_PREPARED_MARKS_DECLINED where they are not decided. */
static HePreparedMarks he_prepared_marks_of(HeReturnProvenance provenance) {
    bool completed = (provenance & HE_RETURN_COMPLETED) != 0u;
    bool stuck = (provenance & HE_RETURN_STUCK) != 0u;
    /* A prepared call reports one marking for all its answers; a collected
     * tuple's items need their own marks, which its finish cannot give. */
    bool decided = provenance != HE_RETURN_UNKNOWN &&
        !(provenance & HE_RETURN_COLLECTED) &&
        !((completed || stuck) &&
          ((provenance & HE_RETURN_VARIABLE) ||
           active_profile_uses_rust_he_compat_semantics()));
    if (!decided)
        return HE_PREPARED_MARKS_DECLINED;
    return completed ? HE_PREPARED_MARKS_COMPLETED
        : stuck ? HE_PREPARED_MARKS_ROOT : HE_PREPARED_MARKS_NONE;
}

/* The marks of a call over values, by its head and its arguments' marks.
 * The classifier reads nothing else of such a call: the rest is the
 * space's program (its equations and declarations) and HE's authority, so
 * a call of the same head over arguments of the same marks is decided as
 * the last one was while both are unchanged. */
#define HE_MARKS_DECISIONS 256u
#define HE_MARKS_DECISION_ARITY 8u

_Static_assert((HE_RETURN_SCALAR | HE_RETURN_VARIABLE | HE_RETURN_COMPLETED |
                HE_RETURN_RAW | HE_RETURN_UNKNOWN | HE_RETURN_COLLECTED |
                HE_RETURN_STUCK) <= UINT8_MAX,
               "an argument's marks fit a byte");

typedef struct {
    SymbolId head;
    CettaExprLen arity;
    uint8_t arguments[HE_MARKS_DECISION_ARITY];
    HePreparedMarks marks;
    SpaceTheoryToken token;
    uint64_t authority;
} HeMarksDecision;

static HeMarksDecision *he_marks_decision_slot(
    SymbolId head, const HeReturnProvenance *arguments, CettaExprLen arity) {
    HeMarksDecision *decisions = he_admission_cache(
        &g_he_admission_caches.marks_decisions,
        sizeof(HeMarksDecision) * HE_MARKS_DECISIONS);
    uint64_t key = (uint64_t)head * (HE_MARKS_DECISION_ARITY + 1u) + arity;
    for (CettaExprIndex i = 0u; i < arity; i++)
        key = key * 131u + (uint8_t)arguments[i];
    return &decisions[(uint32_t)((key * 0x9E3779B97F4A7C15ull) >> 40) %
                      HE_MARKS_DECISIONS];
}

static bool he_marks_decision_find(Space *space, SymbolId head,
    const HeReturnProvenance *arguments, CettaExprLen arity,
    HePreparedMarks *marks) {
    if (arity > HE_MARKS_DECISION_ARITY)
        return false;
    uint64_t authority = he_execution_authority_generation();
    const HeMarksDecision *slot =
        he_marks_decision_slot(head, arguments, arity);
    if (!authority || slot->authority != authority || slot->head != head ||
        slot->arity != arity || slot->token.space != space ||
        !space_theory_token_is_current(slot->token))
        return false;
    for (CettaExprIndex i = 0u; i < arity; i++)
        if (slot->arguments[i] != (uint8_t)arguments[i])
            return false;
    *marks = slot->marks;
    return true;
}

static void he_marks_decision_record(Space *space, SymbolId head,
    const HeReturnProvenance *arguments, CettaExprLen arity,
    HePreparedMarks marks) {
    uint64_t authority = he_execution_authority_generation();
    if (arity > HE_MARKS_DECISION_ARITY || !authority)
        return;
    HeMarksDecision *slot = he_marks_decision_slot(head, arguments, arity);
    *slot = (HeMarksDecision){.head = head, .arity = arity, .marks = marks,
        .token = space_theory_token(space), .authority = authority};
    for (CettaExprIndex i = 0u; i < arity; i++)
        slot->arguments[i] = (uint8_t)arguments[i];
}

/* Shared by each HE prepared entrance. A ready invocation carries values;
 * a source call still interprets its operands. Neither mode may infer
 * completed provenance from a result's shape or from its inferred type.
 * A ready value HE marked at every node is a value, and so is an unmarked
 * constructor normal form, which HE's evaluation of the argument answers
 * marked at every node; any other unmarked expression is raw.  One marked in
 * part keeps fields HE has not evaluated, which the prepared finish would
 * mark, and a source operand that is marked keeps a mark a compiled operand
 * does not carry.  The return classifier's provenance gives the marks; a
 * call whose marks it does not decide keeps its canonical entry.  Its
 * unknown also covers forms whose value the machine does not compute as HE
 * does (a bare eval is one step whose range is Atom in HE, and the machine
 * evaluates on), so an undecided call never runs to be judged by its
 * answer. */
static HePreparedMarks he_prepared_completion_admit(Space *space, Arena *arena,
    const CettaInvocation *invocation, Atom *call, bool arguments_are_values) {
    if (eval_current_language_id() != CETTA_LANGUAGE_HE)
        return HE_PREPARED_MARKS_NONE;
    if (!space || space->overlay_base)
        return HE_PREPARED_MARKS_DECLINED;
    if ((!call || arguments_are_values) && invocation)
        call = cetta_invocation_materialize(arena, invocation);
    if (!call) return HE_PREPARED_MARKS_DECLINED;
    HeReturnAnalysis analysis = {.space = space, .declines_unmatched = true,
                                 .marks_roots = true, .prepared = true};
    HeReturnEnvironment env = {0};
    HeReturnProvenance provenance = HE_RETURN_UNKNOWN;
    if (arguments_are_values && call->kind == ATOM_EXPR && call->expr.len &&
        call->expr.elems[0]->kind == ATOM_SYMBOL) {
        CettaExprLen arity = call->expr.len - 1u;
        HeReturnProvenance local[8];
        if (!cetta_expr_len_mul_fits_size(arity, sizeof(*local)))
            return HE_PREPARED_MARKS_DECLINED;
        HeReturnProvenance *arguments = arity <= 8u ? local
            : cetta_fallible_malloc((size_t)arity * sizeof(*arguments));
        if (arity > 8u && !arguments) return HE_PREPARED_MARKS_DECLINED;
        bool valid = true;
        for (CettaExprIndex i = 0u; i < arity; i++) {
            Atom *value = call->expr.elems[i + 1u];
            arguments[i] = atom_is_he_evaluated(value)
                ? (he_return_marked_throughout(value)
                       ? HE_RETURN_VALUE : HE_RETURN_UNKNOWN)
                : value->kind != ATOM_EXPR
                ? he_return_body(&analysis, value, &env, 0u)
                : atom_is_constructor_normal_form(space, arena, value, -1)
                ? HE_RETURN_VALUE : HE_RETURN_RAW;
            valid &= arguments[i] != HE_RETURN_UNKNOWN;
        }
        HePreparedMarks marks = HE_PREPARED_MARKS_DECLINED;
        if (valid) {
            /* The call's reading has its own budget, so that its marks are
             * those of its head and its arguments' marks alone. */
            SymbolId head = call->expr.elems[0]->sym_id;
            analysis.steps = 0u;
            if (!he_marks_decision_find(space, head, arguments, arity, &marks)) {
                marks = he_prepared_marks_of(
                    he_return_call(&analysis, head, arguments, arity, 0u));
                he_marks_decision_record(space, head, arguments, arity, marks);
            }
        }
        if (arguments != local) free(arguments);
        free(env.items);
        he_return_analysis_free(&analysis);
        return marks;
    }
    provenance = he_return_body(&analysis, call, &env, 0u);
    free(env.items);
    he_return_analysis_free(&analysis);
    return he_prepared_marks_of(provenance);
}

/* HE answers an unmatched call with the call itself; a streamed relation
 * has no answer for it. A head some equation of which takes any arguments
 * of this arity (distinct variables) never leaves a call unmatched. */
static bool he_stream_head_total(Space *space, SymbolId head,
                                 CettaExprLen arity) {
    SpaceEquationCursor cursor;
    SpaceTheoryView theory = space_theory_view_borrow(space);
    if (!space_theory_view_open_rule_cursor(
            &theory, head, eval_admitted_rule_forms(), &cursor))
        return false;
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            return false;
        SpaceEquationOccurrence occurrence;
        if (step != SPACE_EQUATION_CURSOR_ITEM ||
            !space_rule_occurrence_resolve(id, eval_admitted_rule_forms(),
                                           &occurrence))
            return false;
        Atom *lhs = occurrence.lhs;
        if (!lhs || lhs->kind != ATOM_EXPR || lhs->expr.len != arity + 1u)
            continue;
        bool general = true;
        for (CettaExprIndex i = 1u; general && i < lhs->expr.len; i++) {
            Atom *argument = lhs->expr.elems[i];
            general = argument->kind == ATOM_VAR;
            for (CettaExprIndex j = 1u; general && j < i; j++)
                general = !var_id_eq(lhs->expr.elems[j]->var_id, argument->var_id);
        }
        if (general)
            return true;
    }
}

/* Whether HE evaluates `symbol` further: it has equations, or it is a
 * grounded operation or a builtin.  Decided once per symbol and program
 * revision, since atoms and collected values ask it of every symbol. */
typedef struct {
    SymbolId symbol;
    bool callable;
    SpaceTheoryToken token;
    uint64_t authority;
} HeSymbolCallability;

#define HE_SYMBOL_CALLABILITIES 1024u

static bool he_symbol_callable(Space *space, SymbolId symbol) {
    uint64_t authority = he_execution_authority_generation();
    HeSymbolCallability *entries = he_admission_cache(
        &g_he_admission_caches.symbol_callabilities,
        sizeof(HeSymbolCallability) * HE_SYMBOL_CALLABILITIES);
    HeSymbolCallability *slot = &entries[
        (uint32_t)((uint64_t)symbol * 2654435761u) % HE_SYMBOL_CALLABILITIES];
    if (authority && slot->authority == authority &&
        slot->symbol == symbol && slot->token.space == space &&
        space_theory_token_is_current(slot->token))
        return slot->callable;
    bool callable = eval_space_has_equations(space, symbol) ||
        is_grounded_op(symbol) || symbol_id_is_builtin(symbol);
    *slot = (HeSymbolCallability){.symbol = symbol, .callable = callable,
        .token = space_theory_token(space), .authority = authority};
    return callable;
}

/* A value HE would not evaluate further: no variable, and no symbol or
 * expression head with equations, a grounded operation or a builtin. */
/* A subexpression met again was inert where it was first met: the walk
 * stops at the first part that is not. */
static bool he_stream_value_inert_in(Space *space, const Atom *value,
                                     AtomVisitSet *seen, bool *fault) {
    if (!value)
        return false;
    switch (value->kind) {
    case ATOM_VAR:
        return false;
    case ATOM_GROUNDED:
        return true;
    case ATOM_SYMBOL:
        return !he_symbol_callable(space, value->sym_id);
    case ATOM_EXPR:
        if (value->expr.len > 1u && !*fault &&
            !atom_visit_set_add(seen, value, fault) && !*fault)
            return true;
        for (CettaExprIndex i = 0u; i < value->expr.len; i++)
            if (!he_stream_value_inert_in(space, value->expr.elems[i],
                                          seen, fault))
                return false;
        return true;
    }
    return false;
}

static bool he_stream_value_inert(Space *space, const Atom *value) {
    AtomVisitSet seen = {0};
    bool fault = false;
    bool inert = he_stream_value_inert_in(space, value, &seen, &fault);
    atom_visit_set_free(&seen);
    return inert;
}

/* Whether calls of `head` with `arity` arguments may stream: the relation
 * is admitted and always meets an equation. Decided once per program
 * revision. */
typedef struct {
    SymbolId head;
    CettaExprLen arity;
    bool admitted;
    SpaceTheoryToken token;
    uint64_t authority;
} HeStreamHeadDecision;

#define HE_STREAM_HEAD_DECISIONS 256u

static bool he_stream_head_admitted(Space *space, Arena *arena,
                                    SymbolId head, CettaExprLen arity) {
    if (!space || head == SYMBOL_ID_NONE)
        return false;
    uint64_t authority = he_execution_authority_generation();
    HeStreamHeadDecision *decisions = he_admission_cache(
        &g_he_admission_caches.stream_head_decisions,
        sizeof(HeStreamHeadDecision) * HE_STREAM_HEAD_DECISIONS);
    HeStreamHeadDecision *slot = &decisions[
        (uint32_t)(((uint64_t)head * 31u + arity) * 2654435761u) %
        HE_STREAM_HEAD_DECISIONS];
    if (authority && slot->authority == authority &&
        slot->head == head && slot->arity == arity &&
        slot->token.space == space && space_theory_token_is_current(slot->token))
        return slot->admitted;
    bool admitted = eval_space_has_equations(space, head) &&
        he_stream_head_total(space, head, arity) &&
        he_stream_admitted(space, arena, head);
    *slot = (HeStreamHeadDecision){.head = head, .arity = arity,
        .admitted = admitted, .token = space_theory_token(space),
        .authority = authority};
    return admitted;
}

/* The arguments of a streamed call are values, as the relation tier takes
 * them. */
static bool he_stream_call_admitted(Space *space, Arena *arena, Atom *call) {
    if (!call || call->kind != ATOM_EXPR || !call->expr.len ||
        call->expr.elems[0]->kind != ATOM_SYMBOL)
        return false;
    if (!he_stream_head_admitted(space, arena, call->expr.elems[0]->sym_id,
                                 call->expr.len - 1u))
        return false;
    for (CettaExprIndex i = 1u; i < call->expr.len; i++)
        if (!he_stream_value_inert(space, call->expr.elems[i]))
            return false;
    return true;
}

/* Whether a call of `head` on the shared machine may stream its answers
 * through the relation tier: its closure, walked under the streaming rules,
 * is decided once per program revision. */
static bool he_stream_admitted(Space *space, Arena *arena, SymbolId head) {
    if (!space || head == SYMBOL_ID_NONE || space_has_dependencies(space) ||
        !eval_space_has_equations(space, head))
        return false;
    const HeClosureDecision *decided =
        he_closure_decision_find(space, head, true, true);
    if (decided)
        return decided->admitted;
    HeExecutionAdmission admission = {.space = space, .arena = arena,
        .open_root = true, .stream = true};
    bool admitted = he_execution_source_admitted(
        &admission, atom_symbol_id(arena, head)) &&
        !(admission.queries && admission.structured_binder);
    if (admitted) {
        for (size_t index = 0u; index < admission.head_count; index++)
            he_closure_decision_record(space, admission.heads[index],
                                       true, true, true, &admission);
    } else {
        he_closure_decision_record(space, head, true, true, false,
                                   &admission);
    }
    free(admission.terms);
    free(admission.heads);
    atom_visit_set_free(&admission.queued);
    return admitted;
}

/* Whether closed calls of `head` may run on the compiled open-equation
 * machine.  That machine takes HE's rules as its policy: an equation's head
 * is a pattern, and a call no head takes is its own value.  It runs answers
 * depth first, where HE completes a producer, effects included, before its
 * consumer reads it.  In a run without effects the two agree on answers,
 * and an error withdraws the cursor so that the run is evaluated again.  A
 * run with effects cannot be (`raises`): its errors raise to the innermost
 * collection, which keeps HE's order for closures of the shape
 * he_body_raise_shaped describes.  Its cells carry no authored name, where
 * HE answers with a fresh variable under its own, so a closure whose bodies
 * introduce variables stays with the shared machine.  So the relation's
 * closure needs the shared machine's own admission of a closed call, no
 * introduced variable and, where it raises, that shape, decided once per
 * program revision. */
static bool he_compiled_admitted(Space *space, Arena *arena, SymbolId head,
                                 bool raises) {
    if (!space || head == SYMBOL_ID_NONE || space_has_dependencies(space) ||
        !eval_space_has_equations(space, head))
        return false;
    const HeClosureDecision *decided =
        he_closure_decision_find(space, head, false, false);
    if (decided)
        return decided->admitted && !decided->native_resource_operations &&
            !(raises && decided->raise_unshaped) &&
            !decided->fresh_variables && !decided->match_bindings_escape &&
            !decided->collected_fresh &&
            !(decided->queries && decided->structured_binder);
    HeExecutionAdmission admission = {.space = space, .arena = arena,
        .open_root = false, .stream = false};
    bool admitted = he_execution_source_admitted(
        &admission, atom_symbol_id(arena, head));
    if (admitted) {
        for (size_t index = 0u; index < admission.head_count; index++)
            he_closure_decision_record(space, admission.heads[index],
                                       false, false, true, &admission);
    } else {
        he_closure_decision_record(space, head, false, false, false,
                                   &admission);
    }
    free(admission.terms);
    free(admission.heads);
    atom_visit_set_free(&admission.queued);
    return admitted && !admission.native_resource_operations &&
        !(raises && admission.raise_unshaped) &&
        !admission.fresh_variables &&
        !admission.match_bindings_escape && !admission.collected_fresh &&
        !(admission.queries && admission.structured_binder);
}

/* A compiled call takes its arguments as values, as the streamed one does. */
static bool he_compiled_call_admitted(Space *space, Arena *arena, Atom *call,
                                      bool raises) {
    if (!call || call->kind != ATOM_EXPR || !call->expr.len ||
        call->expr.elems[0]->kind != ATOM_SYMBOL ||
        !he_compiled_admitted(space, arena, call->expr.elems[0]->sym_id,
                              raises))
        return false;
    for (CettaExprIndex i = 1u; i < call->expr.len; i++)
        if (!he_stream_value_inert(space, call->expr.elems[i]))
            return false;
    return true;
}

/* A scoped set of variables.  Each addition takes a fresh number
 * (versions[i] for items[i]), so the set's state is its last entry's number,
 * or 0 when empty: equal states hold the same variables, whatever was added
 * and dropped before, which lets a walk over shared subterms remember what
 * it found under a scope. */
typedef struct {
    VarId *items;
    uint64_t *versions;
    size_t len, cap;
} HeBoundVariables;

static _Thread_local uint64_t g_he_bound_version;

static uint64_t he_bound_state(const HeBoundVariables *bound) {
    return bound->len ? bound->versions[bound->len - 1u] : 0u;
}

static void he_bound_free(HeBoundVariables *bound) {
    free(bound->items);
    free(bound->versions);
    *bound = (HeBoundVariables){0};
}

/* What a walk found at a subterm under a scope: the subterm, its depth and
 * position, and the states of the scope's sets.  A shared subterm is walked
 * once per scope it meets, not once per path to it. */
typedef struct {
    const Atom *term;
    uint32_t position;
    uint64_t first, second;
    uintptr_t value;
} HeWalkMemoSlot;

typedef struct {
    HeWalkMemoSlot *slots;
    size_t cap, len;
} HeWalkMemo;

static size_t he_walk_memo_slot(const HeWalkMemo *memo, const Atom *term,
                                uint32_t position, uint64_t first,
                                uint64_t second) {
    uint64_t key = (uint64_t)(uintptr_t)term * UINT64_C(0x9E3779B97F4A7C15);
    key ^= ((uint64_t)position + first * UINT64_C(0xff51afd7ed558ccd) +
            second * UINT64_C(0xc4ceb9fe1a85ec53)) * UINT64_C(0x94d049bb133111eb);
    key ^= key >> 31u;
    size_t slot = (size_t)key & (memo->cap - 1u);
    while (memo->slots[slot].term &&
           !(memo->slots[slot].term == term &&
             memo->slots[slot].position == position &&
             memo->slots[slot].first == first &&
             memo->slots[slot].second == second))
        slot = (slot + 1u) & (memo->cap - 1u);
    return slot;
}

static bool he_walk_memo_find(const HeWalkMemo *memo, const Atom *term,
                              uint32_t position, uint64_t first,
                              uint64_t second, uintptr_t *value) {
    if (!memo->cap)
        return false;
    const HeWalkMemoSlot *slot = &memo->slots[
        he_walk_memo_slot(memo, term, position, first, second)];
    if (!slot->term)
        return false;
    *value = slot->value;
    return true;
}

/* False where the memo cannot grow: the walk then goes on unremembered. */
static bool he_walk_memo_store(HeWalkMemo *memo, const Atom *term,
                               uint32_t position, uint64_t first,
                               uint64_t second, uintptr_t value) {
    /* A walk remembers a few positions: the first table is small, and
     * doubling keeps a long walk's stores amortized constant. */
    if ((memo->len + 1u) * 2u > memo->cap) {
        size_t cap = memo->cap ? memo->cap * 2u : 16u;
        HeWalkMemoSlot *slots = calloc(cap, sizeof(*slots));
        if (!slots)
            return false;
        HeWalkMemo grown = {slots, cap, 0u};
        for (size_t index = 0u; index < memo->cap; index++) {
            const HeWalkMemoSlot *old = &memo->slots[index];
            if (!old->term)
                continue;
            grown.slots[he_walk_memo_slot(&grown, old->term, old->position,
                                          old->first, old->second)] = *old;
            grown.len++;
        }
        free(memo->slots);
        *memo = grown;
    }
    HeWalkMemoSlot *slot = &memo->slots[
        he_walk_memo_slot(memo, term, position, first, second)];
    if (!slot->term)
        memo->len++;
    *slot = (HeWalkMemoSlot){term, position, first, second, value};
    return true;
}

static void he_walk_memo_free(HeWalkMemo *memo) {
    free(memo->slots);
    *memo = (HeWalkMemo){0};
}

static bool he_bound_contains(const HeBoundVariables *bound, VarId id) {
    for (size_t index = bound->len; index > 0u; index--)
        if (var_id_eq(bound->items[index - 1u], id))
            return true;
    return false;
}

static void he_bound_add_pattern(HeBoundVariables *bound, const Atom *pattern) {
    if (!pattern || !atom_has_vars(pattern))
        return;
    if (pattern->kind == ATOM_VAR) {
        if (bound->len == bound->cap) {
            size_t capacity = bound->cap ? bound->cap * 2u : 8u;
            VarId *items = cetta_malloc(capacity * sizeof(*items));
            uint64_t *versions = cetta_malloc(capacity * sizeof(*versions));
            if (!items || !versions) { free(items); free(versions); return; }
            if (bound->len) {
                memcpy(items, bound->items, bound->len * sizeof(*items));
                memcpy(versions, bound->versions, bound->len * sizeof(*versions));
            }
            free(bound->items);
            free(bound->versions);
            bound->items = items;
            bound->versions = versions;
            bound->cap = capacity;
        }
        bound->versions[bound->len] = ++g_he_bound_version;
        bound->items[bound->len++] = pattern->var_id;
        return;
    }
    if (pattern->kind == ATOM_EXPR)
        for (CettaExprIndex index = 0u; index < pattern->expr.len; index++)
            he_bound_add_pattern(bound, pattern->expr.elems[index]);
}

/* The set operations HE applies to their tuples as given, returning the
 * result as it is: neither is evaluated again where it is passed. */
static bool he_raw_set_operation(SymbolId id) {
    return id == g_builtin_syms.unique_atom || id == g_builtin_syms.union_atom ||
        id == g_builtin_syms.subtraction_atom ||
        id == g_builtin_syms.intersection_atom;
}

typedef struct {
    Space *space;
    /* Variables bound to a collected value, and to a call's value. */
    HeBoundVariables raw;
    HeBoundVariables called;
    HeRawFlowFlags flags;
    /* The ground subterms walked, with their depth and tail position: a
     * ground subterm reads no binder, so what walking it adds to `flags` is
     * the same wherever it occurs at that depth and position. */
    EvalNodeMemo walked;
    /* The subterms with variables walked, with their depth, position and
     * the binders' states: what walking one adds is the same again. */
    HeWalkMemo open_walked;
} HeRawFlow;

enum { HE_RAW_VALUE = 1, HE_CALL_VALUE = 2 };

/* What `term`'s value may be: collected (a collection, a set operation, or a
 * variable bound to one), a call's (a call of a head with equations), or
 * either through a binder's body, a branch, a template or an alternative. */
static unsigned he_raw_flow_source(HeRawFlow *flow, const Atom *term,
                                   uint32_t depth) {
    if (!term)
        return 0u;
    if (term->kind == ATOM_VAR)
        return (he_bound_contains(&flow->raw, term->var_id)
                    ? HE_RAW_VALUE : 0u) |
            (he_bound_contains(&flow->called, term->var_id)
                 ? HE_CALL_VALUE : 0u);
    if (term->kind != ATOM_EXPR || term->expr.len == 0u)
        return 0u;
    if (depth >= 256u)
        return HE_RAW_VALUE | HE_CALL_VALUE;
    SymbolId id = atom_head_symbol_id(term);
    CettaExprLen len = term->expr.len;
    if (eval_is_reify_head(id) || he_raw_set_operation(id))
        return HE_RAW_VALUE;
    if (id == g_builtin_syms.quote || id == g_builtin_syms.add_atom ||
        id == g_builtin_syms.remove_atom)
        return 0u;
    if (id == g_builtin_syms.let && len == 4u)
        return he_raw_flow_source(flow, term->expr.elems[3], depth + 1u) |
            he_raw_flow_source(flow, term->expr.elems[2], depth + 1u);
    if (id == g_builtin_syms.let_star && len == 3u &&
        term->expr.elems[1]->kind == ATOM_EXPR) {
        unsigned source = he_raw_flow_source(flow, term->expr.elems[2],
                                             depth + 1u);
        const Atom *bindings = term->expr.elems[1];
        for (CettaExprIndex index = 0u; index < bindings->expr.len; index++) {
            const Atom *binding = bindings->expr.elems[index];
            if (binding->kind != ATOM_EXPR || binding->expr.len != 2u)
                return HE_RAW_VALUE | HE_CALL_VALUE;
            source |= he_raw_flow_source(flow, binding->expr.elems[1],
                                         depth + 1u);
        }
        return source;
    }
    if (id == g_builtin_syms.if_text && (len == 3u || len == 4u))
        return he_raw_flow_source(flow, term->expr.elems[2], depth + 1u) |
            (len == 4u
                 ? he_raw_flow_source(flow, term->expr.elems[3], depth + 1u)
                 : 0u);
    if (id == g_builtin_syms.match && len == 4u)
        return he_raw_flow_source(flow, term->expr.elems[3], depth + 1u);
    /* A case's value is a branch's, which may be its scrutinee's through a
     * pattern variable.  A superpose's alternatives are its items, each
     * evaluated; the elements of a tuple it is given are evaluated values. */
    if (id == g_builtin_syms.case_text && len == 3u &&
        term->expr.elems[2]->kind == ATOM_EXPR) {
        unsigned source = he_raw_flow_source(flow, term->expr.elems[1],
                                             depth + 1u);
        const Atom *branches = term->expr.elems[2];
        for (CettaExprIndex index = 0u; index < branches->expr.len; index++) {
            const Atom *branch = branches->expr.elems[index];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u)
                return HE_RAW_VALUE | HE_CALL_VALUE;
            source |= he_raw_flow_source(flow, branch->expr.elems[1],
                                         depth + 1u);
        }
        return source;
    }
    if (id == g_builtin_syms.superpose && len == 2u) {
        const Atom *items = term->expr.elems[1];
        if (items->kind != ATOM_EXPR)
            return 0u;
        unsigned source = 0u;
        for (CettaExprIndex index = 0u; index < items->expr.len; index++)
            source |= he_raw_flow_source(flow, items->expr.elems[index],
                                         depth + 1u);
        return source;
    }
    if (id != SYMBOL_ID_NONE && !he_execution_intrinsic(id) &&
        eval_space_has_equations(flow->space, id))
        return HE_CALL_VALUE;
    return 0u;
}

static void he_raw_flow_bind(HeRawFlow *flow, const Atom *pattern,
                             unsigned source) {
    if (source & HE_RAW_VALUE)
        he_bound_add_pattern(&flow->raw, pattern);
    if (source & HE_CALL_VALUE)
        he_bound_add_pattern(&flow->called, pattern);
}

/* Walks `term`, evaluated by HE where it stands, with the binders in scope.
 * A variable bound to a collected value is read again wherever it is
 * instantiated into syntax HE evaluates: a body, a branch, a template, an
 * argument, a condition.  It is not where a set operation takes it, where
 * an add-atom stores it, or under a quote.  A collected value passed to a
 * call of a head with equations is read where the callee's body reads its
 * parameter.  `tail` marks the equation's answer. */
static void he_raw_flow_walk(HeRawFlow *flow, const Atom *term, bool tail,
                             uint32_t depth) {
    if (!term)
        return;
    if (term->kind == ATOM_VAR) {
        if (he_bound_contains(&flow->raw, term->var_id))
            flow->flags.raw_read = true;
        if (he_bound_contains(&flow->called, term->var_id))
            flow->flags.call_read = true;
        return;
    }
    if (term->kind != ATOM_EXPR || term->expr.len == 0u)
        return;
    if (depth >= 256u) {
        flow->flags.raw_read = flow->flags.raw_literal = true;
        return;
    }
    if (!atom_has_vars(term) && term->expr.len > 1u) {
        uint32_t position = depth * 2u + (tail ? 1u : 0u);
        uintptr_t walked = 0u;
        if (eval_node_memo_find(&flow->walked, term, position, &walked))
            return;
        eval_node_memo_store(&flow->walked, term, position, 1u);
    } else if (term->expr.len > 1u) {
        uint32_t position = depth * 2u + (tail ? 1u : 0u);
        uint64_t raw = he_bound_state(&flow->raw);
        uint64_t called = he_bound_state(&flow->called);
        uintptr_t walked = 0u;
        if (he_walk_memo_find(&flow->open_walked, term, position, raw, called,
                              &walked))
            return;
        (void)he_walk_memo_store(&flow->open_walked, term, position, raw,
                                 called, 1u);
    }
    SymbolId id = atom_head_symbol_id(term);
    CettaExprLen len = term->expr.len;
    if (id == g_builtin_syms.quote)
        return;
    if ((id == g_builtin_syms.add_atom || id == g_builtin_syms.remove_atom) &&
        len == 3u) {
        he_raw_flow_walk(flow, term->expr.elems[1], false, depth + 1u);
        return;
    }
    if (eval_is_reify_head(id) && len == 2u) {
        flow->flags.raw_tail |= tail;
        he_raw_flow_walk(flow, term->expr.elems[1], false, depth + 1u);
        return;
    }
    if (he_raw_set_operation(id)) {
        flow->flags.raw_tail |= tail;
        for (CettaExprIndex index = 1u; index < len; index++) {
            const Atom *argument = term->expr.elems[index];
            if (argument->kind != ATOM_VAR &&
                !he_stream_value_inert(flow->space, argument))
                flow->flags.raw_literal = true;
        }
        return;
    }
    if (id == g_builtin_syms.let && len == 4u) {
        he_raw_flow_walk(flow, term->expr.elems[2], false, depth + 1u);
        unsigned source = he_raw_flow_source(flow, term->expr.elems[2],
                                             depth + 1u);
        size_t raw = flow->raw.len, called = flow->called.len;
        he_raw_flow_bind(flow, term->expr.elems[1], source);
        he_raw_flow_walk(flow, term->expr.elems[3], tail, depth + 1u);
        flow->raw.len = raw;
        flow->called.len = called;
        return;
    }
    if (id == g_builtin_syms.let_star && len == 3u &&
        term->expr.elems[1]->kind == ATOM_EXPR) {
        const Atom *bindings = term->expr.elems[1];
        size_t raw = flow->raw.len, called = flow->called.len;
        for (CettaExprIndex index = 0u; index < bindings->expr.len; index++) {
            const Atom *binding = bindings->expr.elems[index];
            if (binding->kind != ATOM_EXPR || binding->expr.len != 2u) {
                flow->flags.raw_read = true;
                continue;
            }
            he_raw_flow_walk(flow, binding->expr.elems[1], false, depth + 1u);
            he_raw_flow_bind(flow, binding->expr.elems[0],
                             he_raw_flow_source(flow, binding->expr.elems[1],
                                                depth + 1u));
        }
        he_raw_flow_walk(flow, term->expr.elems[2], tail, depth + 1u);
        flow->raw.len = raw;
        flow->called.len = called;
        return;
    }
    if (id == g_builtin_syms.case_text && len == 3u &&
        term->expr.elems[2]->kind == ATOM_EXPR) {
        he_raw_flow_walk(flow, term->expr.elems[1], false, depth + 1u);
        unsigned source = he_raw_flow_source(flow, term->expr.elems[1],
                                             depth + 1u);
        const Atom *branches = term->expr.elems[2];
        for (CettaExprIndex index = 0u; index < branches->expr.len; index++) {
            const Atom *branch = branches->expr.elems[index];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u)
                continue;
            size_t raw = flow->raw.len, called = flow->called.len;
            he_raw_flow_bind(flow, branch->expr.elems[0], source);
            he_raw_flow_walk(flow, branch->expr.elems[1], tail, depth + 1u);
            flow->raw.len = raw;
            flow->called.len = called;
        }
        return;
    }
    if (id == g_builtin_syms.match && len == 4u) {
        he_raw_flow_walk(flow, term->expr.elems[1], false, depth + 1u);
        he_raw_flow_walk(flow, term->expr.elems[3], tail, depth + 1u);
        return;
    }
    if (id == g_builtin_syms.if_text && (len == 3u || len == 4u)) {
        he_raw_flow_walk(flow, term->expr.elems[1], false, depth + 1u);
        for (CettaExprIndex index = 2u; index < len; index++)
            he_raw_flow_walk(flow, term->expr.elems[index], tail, depth + 1u);
        return;
    }
    if (id == g_builtin_syms.superpose && len == 2u &&
        term->expr.elems[1]->kind == ATOM_EXPR) {
        const Atom *items = term->expr.elems[1];
        for (CettaExprIndex index = 0u; index < items->expr.len; index++)
            he_raw_flow_walk(flow, items->expr.elems[index], tail, depth + 1u);
        return;
    }
    /* A call of a head with equations reads its arguments again in its
     * body; any other expression evaluates them where they stand. */
    bool callee = id != SYMBOL_ID_NONE && !he_execution_intrinsic(id) &&
        eval_space_has_equations(flow->space, id);
    for (CettaExprIndex index = 0u; index < len; index++) {
        const Atom *argument = term->expr.elems[index];
        if (callee && index > 0u) {
            unsigned source = he_raw_flow_source(flow, argument, depth + 1u);
            flow->flags.raw_read |= (source & HE_RAW_VALUE) != 0u;
            flow->flags.call_read |= (source & HE_CALL_VALUE) != 0u;
        }
        he_raw_flow_walk(flow, argument, false, depth + 1u);
    }
}

/* The collected-value flow of a body; `tail` when its value is an
 * equation's answer. */
static void he_raw_flow_body(Space *space, const Atom *body, bool tail,
                             HeRawFlowFlags *out) {
    HeRawFlow flow = {.space = space};
    he_raw_flow_walk(&flow, body, tail, 0u);
    he_raw_flow_merge(out, &flow.flags);
    he_bound_free(&flow.raw);
    he_bound_free(&flow.called);
    eval_node_memo_free(&flow.walked);
    he_walk_memo_free(&flow.open_walked);
}

/* Whether `term` has a variable not bound by an enclosing binder of `term`
 * itself. The binders are a match's pattern over its template, a let's
 * pattern over its body, let*'s patterns in sequence, and a case's branch
 * pattern over its branch body. */
static bool he_free_variable_under(HeBoundVariables *bound, const Atom *term) {
    if (!term || !atom_has_vars(term))
        return false;
    if (term->kind == ATOM_VAR)
        return !he_bound_contains(bound, term->var_id);
    if (term->kind != ATOM_EXPR || term->expr.len == 0u)
        return false;
    SymbolId head = atom_head_symbol_id(term);
    size_t mark = bound->len;
    bool free_found = false;
    if (head == g_builtin_syms.match && term->expr.len == 4u) {
        free_found = he_free_variable_under(bound, term->expr.elems[1]);
        he_bound_add_pattern(bound, term->expr.elems[2]);
        free_found = free_found || he_free_variable_under(bound, term->expr.elems[3]);
    } else if (head == g_builtin_syms.let && term->expr.len == 4u) {
        free_found = he_free_variable_under(bound, term->expr.elems[2]);
        he_bound_add_pattern(bound, term->expr.elems[1]);
        free_found = free_found || he_free_variable_under(bound, term->expr.elems[3]);
    } else if (head == g_builtin_syms.let_star && term->expr.len == 3u &&
               term->expr.elems[1]->kind == ATOM_EXPR) {
        Atom *pairs = term->expr.elems[1];
        for (CettaExprIndex index = 0u; !free_found && index < pairs->expr.len; index++) {
            Atom *pair = pairs->expr.elems[index];
            if (pair->kind != ATOM_EXPR || pair->expr.len != 2u) {
                free_found = true;
                break;
            }
            free_found = he_free_variable_under(bound, pair->expr.elems[1]);
            he_bound_add_pattern(bound, pair->expr.elems[0]);
        }
        free_found = free_found || he_free_variable_under(bound, term->expr.elems[2]);
    } else if (head == g_builtin_syms.case_text && term->expr.len == 3u &&
               term->expr.elems[2]->kind == ATOM_EXPR) {
        free_found = he_free_variable_under(bound, term->expr.elems[1]);
        Atom *branches = term->expr.elems[2];
        for (CettaExprIndex index = 0u; !free_found && index < branches->expr.len; index++) {
            Atom *branch = branches->expr.elems[index];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u) {
                free_found = true;
                break;
            }
            size_t branch_mark = bound->len;
            he_bound_add_pattern(bound, branch->expr.elems[0]);
            free_found = he_free_variable_under(bound, branch->expr.elems[1]);
            bound->len = branch_mark;
        }
    } else {
        for (CettaExprIndex index = 0u; !free_found && index < term->expr.len; index++)
            free_found = he_free_variable_under(bound, term->expr.elems[index]);
    }
    bound->len = mark;
    return free_found;
}

static bool he_execution_has_free_variable(const Atom *root) {
    HeBoundVariables bound = {0};
    bool free_found = he_free_variable_under(&bound, root);
    he_bound_free(&bound);
    return free_found;
}

/* The occurrences of the variable `id` in `term`; past the depth bound,
 * SIZE_MAX, which reads as an escape and only keeps the closure canonical. */
static size_t he_variable_occurrences(const Atom *term, VarId id,
                                      uint32_t depth) {
    if (!term || !atom_has_vars(term))
        return 0u;
    if (depth >= 256u)
        return SIZE_MAX;
    if (term->kind == ATOM_VAR)
        return var_id_eq(term->var_id, id);
    size_t count = 0u;
    if (term->kind == ATOM_EXPR)
        for (CettaExprIndex index = 0u; index < term->expr.len; index++) {
            size_t part = he_variable_occurrences(term->expr.elems[index], id,
                                                  depth + 1u);
            if (part == SIZE_MAX)
                return SIZE_MAX;
            count += part;
        }
    return count;
}

/* Whether a variable of `pattern` outside `bound` occurs in `rhs` more often
 * than in `match`. */
static bool he_pattern_variable_outside(const HeBoundVariables *bound,
                                        const Atom *pattern, const Atom *match,
                                        const Atom *rhs, uint32_t depth) {
    if (!pattern || !atom_has_vars(pattern))
        return false;
    if (depth >= 256u)
        return true;
    if (pattern->kind == ATOM_VAR) {
        if (he_bound_contains(bound, pattern->var_id))
            return false;
        size_t in_body = he_variable_occurrences(rhs, pattern->var_id, 0u);
        size_t in_match = he_variable_occurrences(match, pattern->var_id, 0u);
        return in_body == SIZE_MAX || in_match == SIZE_MAX ||
            in_body > in_match;
    }
    if (pattern->kind == ATOM_EXPR)
        for (CettaExprIndex index = 0u; index < pattern->expr.len; index++)
            if (he_pattern_variable_outside(bound, pattern->expr.elems[index],
                                            match, rhs, depth + 1u))
                return true;
    return false;
}

/* Walks `term` with the binders in scope, as he_free_variable_under does: a
 * match's pattern variables that no binder in scope binds yet are the
 * match's own, and one of them occurring in `rhs` past the match escapes. */
static _Thread_local HeWalkMemo *g_he_escape_memo;

static bool he_match_bindings_escape_walk(HeBoundVariables *bound,
                                          const Atom *term, const Atom *rhs,
                                          uint32_t depth);

/* The answer at a subterm depends on it, its depth and the binders' state
 * (`rhs` is fixed for one question): a shared subterm is asked once. */
static bool he_match_bindings_escape_under(HeBoundVariables *bound,
                                           const Atom *term, const Atom *rhs,
                                           uint32_t depth) {
    if (!term || term->kind != ATOM_EXPR || !atom_has_vars(term))
        return false;
    uint64_t state = he_bound_state(bound);
    uintptr_t known = 0u;
    if (g_he_escape_memo &&
        he_walk_memo_find(g_he_escape_memo, term, depth, state, 0u, &known))
        return known == 2u;
    bool escape = he_match_bindings_escape_walk(bound, term, rhs, depth);
    if (g_he_escape_memo)
        (void)he_walk_memo_store(g_he_escape_memo, term, depth, state, 0u,
                                 escape ? 2u : 1u);
    return escape;
}

static bool he_match_bindings_escape_walk(HeBoundVariables *bound,
                                          const Atom *term, const Atom *rhs,
                                          uint32_t depth) {
    if (depth >= 256u)
        return true;
    SymbolId head = atom_head_symbol_id(term);
    size_t mark = bound->len;
    bool escape = false;
    if (head == g_builtin_syms.match && term->expr.len == 4u) {
        escape = he_match_bindings_escape_under(bound, term->expr.elems[1],
                                                rhs, depth + 1u) ||
            he_pattern_variable_outside(bound, term->expr.elems[2], term, rhs,
                                        0u);
        he_bound_add_pattern(bound, term->expr.elems[2]);
        escape = escape || he_match_bindings_escape_under(
            bound, term->expr.elems[3], rhs, depth + 1u);
    } else if (head == g_builtin_syms.let && term->expr.len == 4u) {
        escape = he_match_bindings_escape_under(bound, term->expr.elems[2],
                                                rhs, depth + 1u);
        he_bound_add_pattern(bound, term->expr.elems[1]);
        escape = escape || he_match_bindings_escape_under(
            bound, term->expr.elems[3], rhs, depth + 1u);
    } else if (head == g_builtin_syms.let_star && term->expr.len == 3u &&
               term->expr.elems[1]->kind == ATOM_EXPR) {
        const Atom *pairs = term->expr.elems[1];
        for (CettaExprIndex index = 0u; !escape && index < pairs->expr.len;
             index++) {
            const Atom *pair = pairs->expr.elems[index];
            if (pair->kind != ATOM_EXPR || pair->expr.len != 2u) {
                escape = true;
                break;
            }
            escape = he_match_bindings_escape_under(bound, pair->expr.elems[1],
                                                    rhs, depth + 1u);
            he_bound_add_pattern(bound, pair->expr.elems[0]);
        }
        escape = escape || he_match_bindings_escape_under(
            bound, term->expr.elems[2], rhs, depth + 1u);
    } else if (head == g_builtin_syms.case_text && term->expr.len == 3u &&
               term->expr.elems[2]->kind == ATOM_EXPR) {
        escape = he_match_bindings_escape_under(bound, term->expr.elems[1],
                                                rhs, depth + 1u);
        const Atom *branches = term->expr.elems[2];
        for (CettaExprIndex index = 0u; !escape && index < branches->expr.len;
             index++) {
            const Atom *branch = branches->expr.elems[index];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u) {
                escape = true;
                break;
            }
            size_t branch_mark = bound->len;
            he_bound_add_pattern(bound, branch->expr.elems[0]);
            escape = he_match_bindings_escape_under(bound, branch->expr.elems[1],
                                                    rhs, depth + 1u);
            bound->len = branch_mark;
        }
    } else {
        for (CettaExprIndex index = 0u; !escape && index < term->expr.len;
             index++)
            escape = he_match_bindings_escape_under(bound, term->expr.elems[index],
                                                    rhs, depth + 1u);
    }
    bound->len = mark;
    return escape;
}

/* Whether the body of `(= lhs rhs)` reads, outside a match, a variable the
 * match's pattern binds first (no binder in scope binding it yet).  HE's
 * match answers carry their atom bindings to that reader as raw atom values,
 * which HE evaluates again where it instantiates them, while the shared
 * machine keeps a variable's value as it stands.  Past the depth bound the
 * walks answer yes, which only keeps the closure canonical. */
static bool he_match_bindings_escape(const Atom *lhs, const Atom *rhs) {
    HeBoundVariables bound = {0};
    he_bound_add_pattern(&bound, lhs);
    HeWalkMemo memo = {0};
    HeWalkMemo *enclosing = g_he_escape_memo;
    g_he_escape_memo = &memo;
    bool escape = he_match_bindings_escape_under(&bound, rhs, rhs, 0u);
    g_he_escape_memo = enclosing;
    he_walk_memo_free(&memo);
    he_bound_free(&bound);
    return escape;
}

/* Whether the body of `(= lhs rhs)` has a variable that neither the head
 * nor a binder in whose scope it stands binds: a call can answer with it
 * unbound.  Scopes are he_free_variable_under's, so a binder in one branch
 * binds only within that branch. */
static bool he_equation_introduces_variables(const Atom *lhs,
                                             const Atom *rhs) {
    HeBoundVariables bound = {0};
    he_bound_add_pattern(&bound, lhs);
    bool introduced = he_free_variable_under(&bound, rhs);
    he_bound_free(&bound);
    return introduced;
}

/* Whether evaluating `term` collects alternatives (a collapse).  Past the
 * depth bound it answers yes, which only keeps the closure canonical. */
/* The answer at a subterm depends on it and its depth, which keep the
 * bound exact: a subterm a value shares is asked once per depth. */
static bool he_term_collects_in(const Atom *term, uint32_t depth,
                                EvalNodeMemo *memo) {
    if (!term || term->kind != ATOM_EXPR)
        return false;
    if (depth >= 256u ||
        eval_is_reify_head(atom_head_symbol_id(term)))
        return true;
    uintptr_t known = 0u;
    if (eval_node_memo_find(memo, term, depth, &known))
        return known != 0u;
    bool collects = false;
    for (CettaExprIndex index = 0u; !collects && index < term->expr.len;
         index++)
        collects = he_term_collects_in(term->expr.elems[index], depth + 1u,
                                       memo);
    eval_node_memo_store(memo, term, depth, collects);
    return collects;
}

static bool he_term_collects(const Atom *term, uint32_t depth) {
    EvalNodeMemo memo = {0};
    bool collects = he_term_collects_in(term, depth, &memo);
    eval_node_memo_free(&memo);
    return collects;
}

/*
 * HE evaluates a form's body after its binders with their bindings applied,
 * so a value computed while one of its variables was unbound is computed
 * again once a later binder binds that variable: `(let $a (+ $b 1) (let $b 1
 * $a))` is 2, and let* is nested lets. The machine reads a bound value as
 * computed, so a body that reads a variable in an evaluated position before
 * the binder that binds it stays with the canonical frames, which evaluate
 * the instantiated body. So do a pattern other than a variable unified with
 * a value that reads an unbound variable, and an equation whose body passes a
 * variable no binder binds to a call (its stuck result can be bound into by a
 * caller's pattern). Bindings are scoped by their form, as in
 * he_free_variable_under; a quoted term is read as data.
 */
typedef struct {
    Space *space;
    bool structured_binder;
    HeBoundVariables bound;
    HeBoundVariables unbound_reads;
    /* Variables read unbound as an argument of a call that can reduce once
     * they are bound: a grounded or builtin operation, or a head with
     * equations. */
    HeBoundVariables stuck_reads;
    /* Subterms walked, with the states of `bound` and of the two read sets
     * (which only grow): walking one again under the same states changes
     * nothing and answers the same. */
    HeWalkMemo walked;
} HeBindingOrder;

static bool he_binding_order_walk(HeBindingOrder *order, const Atom *term);

static bool he_binding_order_bind(HeBindingOrder *order, const Atom *pattern) {
    if (!pattern || !atom_has_vars(pattern))
        return true;
    if (pattern->kind == ATOM_VAR) {
        if (he_bound_contains(&order->bound, pattern->var_id))
            return true;
        if (he_bound_contains(&order->unbound_reads, pattern->var_id))
            return false;
        he_bound_add_pattern(&order->bound, pattern);
        return true;
    }
    if (pattern->kind == ATOM_EXPR)
        for (CettaExprIndex index = 0u; index < pattern->expr.len; index++)
            if (!he_binding_order_bind(order, pattern->expr.elems[index]))
                return false;
    return true;
}

/* Whether `term` reads a variable that is unbound at this point. A pattern
 * other than a variable, unified with such a value, can bind inside it. */
static bool he_binding_order_reads_unbound(const HeBindingOrder *order,
                                           const Atom *term) {
    if (!term || !atom_has_vars(term))
        return false;
    if (term->kind == ATOM_VAR)
        return !he_bound_contains(&order->bound, term->var_id);
    if (term->kind != ATOM_EXPR ||
        atom_head_symbol_id(term) == g_builtin_syms.quote)
        return false;
    for (CettaExprIndex index = 0u; index < term->expr.len; index++)
        if (he_binding_order_reads_unbound(order, term->expr.elems[index]))
            return true;
    return false;
}

/* A binder of `pattern` to `value`: the value is read first. */
/* A value that may be open: a call, or a term with variables. */
static bool he_binding_order_may_be_open(const Atom *value) {
    return value && (value->kind == ATOM_EXPR || atom_has_vars(value));
}

static bool he_binding_order_pair(HeBindingOrder *order, const Atom *pattern,
                                  const Atom *value) {
    if (pattern && pattern->kind != ATOM_VAR &&
        he_binding_order_may_be_open(value))
        order->structured_binder = true;
    if (pattern && pattern->kind != ATOM_VAR && atom_has_vars(pattern) &&
        he_binding_order_reads_unbound(order, value))
        return false;
    return he_binding_order_walk(order, value) &&
           he_binding_order_bind(order, pattern);
}

static bool he_binding_order_walk_term(HeBindingOrder *order,
                                       const Atom *term);

static bool he_binding_order_walk(HeBindingOrder *order, const Atom *term) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len < 2u ||
        !atom_has_vars(term))
        return he_binding_order_walk_term(order, term);
    uint64_t bound = he_bound_state(&order->bound);
    uint64_t reads = ((uint64_t)order->unbound_reads.len << 32u) ^
        (uint64_t)order->stuck_reads.len;
    uintptr_t known = 0u;
    if (he_walk_memo_find(&order->walked, term, 0u, bound, reads, &known))
        return known == 1u;
    bool ok = he_binding_order_walk_term(order, term);
    (void)he_walk_memo_store(&order->walked, term, 0u, bound, reads,
                             ok ? 1u : 2u);
    return ok;
}

static bool he_binding_order_walk_term(HeBindingOrder *order,
                                       const Atom *term) {
    if (!term || !atom_has_vars(term))
        return true;
    if (term->kind == ATOM_VAR) {
        if (!he_bound_contains(&order->bound, term->var_id) &&
            !he_bound_contains(&order->unbound_reads, term->var_id))
            he_bound_add_pattern(&order->unbound_reads, term);
        return true;
    }
    if (term->kind != ATOM_EXPR || term->expr.len == 0u)
        return true;
    SymbolId head = atom_head_symbol_id(term);
    if (head == g_builtin_syms.quote)
        return true;
    size_t mark = order->bound.len;
    bool ok = true;
    if ((head == g_builtin_syms.let || head == g_builtin_syms.chain) &&
        term->expr.len == 4u) {
        /* (let pattern value body), (chain value variable body) */
        bool chain = head == g_builtin_syms.chain;
        ok = he_binding_order_pair(order, term->expr.elems[chain ? 2u : 1u],
                                   term->expr.elems[chain ? 1u : 2u]) &&
             he_binding_order_walk(order, term->expr.elems[3]);
    } else if (head == g_builtin_syms.let_star && term->expr.len == 3u &&
               term->expr.elems[1]->kind == ATOM_EXPR) {
        Atom *pairs = term->expr.elems[1];
        for (CettaExprIndex index = 0u; ok && index < pairs->expr.len; index++) {
            Atom *pair = pairs->expr.elems[index];
            if (pair->kind != ATOM_EXPR || pair->expr.len != 2u) {
                ok = he_binding_order_walk(order, pair);
                continue;
            }
            ok = he_binding_order_pair(order, pair->expr.elems[0],
                                       pair->expr.elems[1]);
        }
        ok = ok && he_binding_order_walk(order, term->expr.elems[2]);
    } else if (head == g_builtin_syms.match && term->expr.len == 4u) {
        ok = he_binding_order_walk(order, term->expr.elems[1]) &&
             he_binding_order_bind(order, term->expr.elems[2]) &&
             he_binding_order_walk(order, term->expr.elems[3]);
    } else if (head == g_builtin_syms.unify && term->expr.len == 5u) {
        order->structured_binder = true;
        ok = !he_binding_order_reads_unbound(order, term->expr.elems[1]) &&
             !he_binding_order_reads_unbound(order, term->expr.elems[2]) &&
             he_binding_order_bind(order, term->expr.elems[1]) &&
             he_binding_order_bind(order, term->expr.elems[2]) &&
             he_binding_order_walk(order, term->expr.elems[3]);
        order->bound.len = mark;
        ok = ok && he_binding_order_walk(order, term->expr.elems[4]);
    } else if (head == g_builtin_syms.case_text && term->expr.len == 3u &&
               term->expr.elems[2]->kind == ATOM_EXPR) {
        bool open_scrutinee =
            he_binding_order_reads_unbound(order, term->expr.elems[1]);
        if (he_binding_order_may_be_open(term->expr.elems[1])) {
            Atom *cases = term->expr.elems[2];
            for (CettaExprIndex index = 0u; index < cases->expr.len; index++) {
                Atom *branch = cases->expr.elems[index];
                if (branch->kind == ATOM_EXPR && branch->expr.len == 2u &&
                    branch->expr.elems[0]->kind != ATOM_VAR)
                    order->structured_binder = true;
            }
        }
        ok = he_binding_order_walk(order, term->expr.elems[1]);
        Atom *branches = term->expr.elems[2];
        for (CettaExprIndex index = 0u; ok && index < branches->expr.len; index++) {
            Atom *branch = branches->expr.elems[index];
            size_t branch_mark = order->bound.len;
            ok = branch->kind == ATOM_EXPR && branch->expr.len == 2u
                ? !(open_scrutinee && branch->expr.elems[0]->kind != ATOM_VAR &&
                    atom_has_vars(branch->expr.elems[0])) &&
                  he_binding_order_bind(order, branch->expr.elems[0]) &&
                  he_binding_order_walk(order, branch->expr.elems[1])
                : he_binding_order_walk(order, branch);
            order->bound.len = branch_mark;
        }
    } else {
        bool computes = head != SYMBOL_ID_NONE &&
            (is_grounded_op(head) || symbol_id_is_builtin(head) ||
             (order->space && eval_space_has_equations(order->space, head)));
        for (CettaExprIndex index = 0u; ok && index < term->expr.len; index++) {
            const Atom *child = term->expr.elems[index];
            if (computes && index > 0u && child->kind == ATOM_VAR &&
                !he_bound_contains(&order->bound, child->var_id) &&
                !he_bound_contains(&order->stuck_reads, child->var_id))
                he_bound_add_pattern(&order->stuck_reads, child);
            ok = he_binding_order_walk(order, child);
        }
    }
    order->bound.len = mark;
    return ok;
}

/* Whether every variable a binder of `body` binds is unbound until that
 * binder runs, the equation's own head (when given) binding first. */
static bool he_binding_order_holds(Space *space, const Atom *head,
                                   const Atom *body, bool *structured_out) {
    if (!body || body->kind != ATOM_EXPR)
        return true;
    HeBindingOrder order = {.space = space};
    he_bound_add_pattern(&order.bound, head);
    bool ok = he_binding_order_walk(&order, body);
    /* An equation whose body passes a variable no binder binds to a call
     * returns that call stuck, and a later pattern of its caller can bind
     * inside it. Free variables in data are the caller's to bind. The root's
     * own free variables are its caller's. */
    ok = ok && (!head || order.stuck_reads.len == 0u);
    he_bound_free(&order.bound);
    he_bound_free(&order.unbound_reads);
    he_bound_free(&order.stuck_reads);
    he_walk_memo_free(&order.walked);
    if (structured_out)
        *structured_out |= order.structured_binder;
    return ok;
}

static bool he_shared_execution_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *setting = getenv("CETTA_HE_SHARED_EXECUTION");
        enabled = !setting || strcmp(setting, "1") == 0;
    }
    return enabled;
}

/* Whether a term computes anywhere: an application of something with
 * equations, a grounded or builtin operation other than the structural
 * forms around it, or a head that is not a symbol. */
static bool he_execution_term_computes(Space *space, const Atom *term) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u)
        return false;
    const Atom *head = term->expr.elems[0];
    if (head->kind != ATOM_SYMBOL)
        return true;
    SymbolId id = head->sym_id;
    bool structural = id == g_builtin_syms.match || id == g_builtin_syms.comma ||
        he_execution_collection(id);
    if (!structural && (eval_space_has_equations(space, id) ||
                        is_grounded_op(id) || symbol_id_is_builtin(id)))
        return true;
    for (CettaExprIndex index = 1u; index < term->expr.len; index++)
        if (he_execution_term_computes(space, term->expr.elems[index]))
            return true;
    return false;
}

/* A call whose arguments read no equations: a refusal is its head's. */
static bool he_execution_plain_arguments(Atom *source) {
    for (CettaExprIndex index = 1u; index < source->expr.len; index++)
        if (source->expr.elems[index]->kind == ATOM_EXPR)
            return false;
    return true;
}

/* What the admission of a source to HE's shared execution decided for
 * its run: the run's effects, whether it reads a collected value where HE
 * evaluates it again, and whether a caller can bind or observe one of its
 * variables. */
typedef struct {
    bool effects;
    bool native_resource_operations;
    unsigned native_contracts;
    bool rereads;
    bool open_root;
    /* A typed call runs at the dispatch boundary: every call then goes
     * through the machine's own dispatch, never a prepared realization,
     * whose typed checks are not HE's. */
    bool typed_dispatch;
    HeReturnProvenance result_provenance;
} HeSharedExecutionPlan;

/* The checks that need no read window: the language, the switches, the
 * evaluation's context, and the source's head. */
static bool he_shared_execution_candidate(Space *space, Atom *source,
                                          Atom *type, int fuel) {
    if (he_retained_execution_active()) return false;
    if (eval_current_language_id() != CETTA_LANGUAGE_HE)
        return false;
    /* A completed scalar is interpreted by HE's value/cast boundary. Only
     * expression calls can acquire a compiled computation owner. */
    if (!source || source->kind != ATOM_EXPR ||
        !he_shared_execution_enabled() || g_he_shared_execution ||
        cetta_parallel_worker_active() ||
        !g_library_context || fuel >= 0 ||
        (type && !atom_is_symbol_id(type, g_builtin_syms.undefined_type)) ||
        /* An overlay reads its atoms through its base; the shared program
         * and the machine's queries read a space's own atoms. */
        space->overlay_base ||
        space_has_dependencies(space) || g_active_search_controller_requested ||
        g_active_search_controller_auto || gslt_match_chain_trace_active() ||
        petta_eval_machine_diagnostic_transition_limit())
        return false;
    /* Intrinsic controls retain the canonical demand adapter; their ordinary
     * children may select a compiled realization at their own call boundary. */
    SymbolId source_head = atom_head_symbol_id(source);
    if (he_execution_intrinsic(source_head))
        return false;
    /* A grounded or builtin operation never owns a compiled computation; the
     * admission walk would refuse it at its first term. A match and the
     * collection forms are the builtins the walk judges itself. */
    if (source_head != SYMBOL_ID_NONE &&
        (is_grounded_op(source_head) || symbol_id_is_builtin(source_head)) &&
        source_head != g_builtin_syms.match &&
        !he_execution_collection(source_head))
        return false;
    /* Typed ordinary heads are refused by full admission before their
     * closure is visited. Do not first walk their argument/flow trees just
     * to rediscover that refusal. This is an uncached fallback selection;
     * the canonical call still observes the current declarations and body. */
    CettaExprLen source_arity = source && source->kind == ATOM_EXPR &&
            source->expr.len ? source->expr.len - 1u : 0u;
    if (source_head != g_builtin_syms.match &&
        he_execution_head_requires_canonical(space, source_head, source_arity,
            false, he_execution_collection(source_head),
            he_library_stream_aggregate(space, source) != SYMBOL_ID_NONE))
        return false;
    Atom *source_signature = he_dispatch_signature(space, source_head,
                                                   source_arity);
    if (source_signature && he_dispatch_host_mode(space, source,
            source_signature) != PETTA_MACHINE_HOST_STRICT_APPLICATION)
        return false;
    /* Such a root gains on the machine only when something in it computes;
     * a match that only builds data is the canonical frame's single query. */
    if ((source_head == g_builtin_syms.match ||
         he_execution_collection(source_head)) &&
        !he_execution_term_computes(space, source))
        return false;
    /* A closed data tuple computes only in its fields.  Each field that is a
     * call meets its own call boundary, where a closed realization is tried
     * before any program is synchronized.  A match and a collection are no
     * data: they compute themselves, judged above. */
    if (source_head != SYMBOL_ID_NONE && !atom_has_vars(source) &&
        !eval_space_has_equations(space, source_head) &&
        source_head != g_builtin_syms.match &&
        !he_execution_collection(source_head))
        return false;
    return true;
}

/* The admission, inside the caller's read window: the source and the
 * closure it reaches keep HE's rules on the shared machine.  Records the
 * closure decisions as it walks. */
static bool he_shared_execution_admit_environment(Space *space, Arena *arena,
                                      Atom *source, bool preserve_bindings,
                                      const Bindings *environment,
                                      HeSharedExecutionPlan *plan) {
    SymbolId source_head = atom_head_symbol_id(source);
    /* A root is open when a caller can bind or observe one of its
     * variables: a caller that keeps the root's bindings observes them all,
     * and any caller binds a free one. When the caller keeps none, a
     * variable bound inside the root (by a match pattern within its
     * template, a let pattern within its body, a case pattern within its
     * branch) is the root's own. */
    bool open_root = atom_has_vars(source) &&
        (preserve_bindings || he_execution_has_free_variable(source));
    HeExecutionAdmission admission = {.space = space, .arena = arena,
        .open_root = open_root};
    /* The source is a body too: a match's bindings it reads past the
     * match, and a variable it shares across collected alternatives, keep
     * the canonical owner, as they do in an equation of the closure. */
    admission.match_bindings_escape = he_match_bindings_escape(NULL, source);
    admission.collected_fresh = he_term_collects(source, 0u) &&
        he_execution_has_free_variable(source);
    /* The run's collected values flow through the source and its closure;
     * the closure's own flow is what its heads' decisions keep. */
    HeRawFlowFlags run_flow = {0};
    he_raw_flow_body(space, source, false, &run_flow);
    bool admitted = !admission.match_bindings_escape &&
        !admission.collected_fresh &&
        he_binding_order_holds(space, NULL, source,
                               &admission.structured_binder) &&
        he_execution_source_admitted(&admission, source) &&
        !(admission.queries && admission.structured_binder) &&
        !admission.match_bindings_escape && !admission.collected_fresh;
    he_raw_flow_merge(&run_flow, &admission.raw_flow);
    /* A collected value read where HE evaluates it again is checked where
     * it is collected, and a run that meets one that would evaluate further
     * is declined and evaluated again, which a run with effects cannot be.
     * A set operation's literal is not collected, so it is not checked. */
    admitted = admitted && !run_flow.raw_literal &&
        !(admission.effects && he_raw_flow_rereads(&run_flow));
    /* Native resource operations use the established effectful eager
     * schedule only: no escaping bindings, source-query discovery, or
     * non-tail producer whose completion could interleave an effect. */
    admitted = admitted && (!admission.native_resource_operations ||
        (!admission.open_root && !admission.queries &&
         !admission.structured_binder && !admission.fresh_variables &&
         !admission.match_bindings_escape && !admission.collected_fresh &&
         !admission.raise_unshaped));
    bool source_admitted = admitted;
    HeReturnProvenance provenance = HE_RETURN_UNKNOWN;
    if (admitted) {
        Atom *resolved = environment
            ? bindings_apply_if_vars(environment, arena, source) : source;
        HeReturnAnalysis analysis = {.space = space};
        HeReturnEnvironment scope = {0};
        provenance = he_return_body(&analysis, resolved, &scope, 0u);
        free(scope.items);
        admitted = provenance != HE_RETURN_UNKNOWN &&
            !((provenance & (HE_RETURN_COMPLETED | HE_RETURN_COLLECTED)) &&
              ((provenance & HE_RETURN_VARIABLE) ||
               active_profile_uses_rust_he_compat_semantics()));
    }
    /* Every closure walked to the end is admitted; a refused call with plain
     * arguments refuses its head's closure. */
    if (admitted) {
        for (size_t index = 0u; index < admission.head_count; index++)
            he_closure_decision_record(space, admission.heads[index],
                                       admission.open_root, false, true,
                                       &admission);
    } else if (!source_admitted && source_head != SYMBOL_ID_NONE &&
               !symbol_id_is_builtin(source_head) &&
               he_execution_plain_arguments(source) &&
               eval_space_has_equations(space, source_head)) {
        he_closure_decision_record(space, source_head, admission.open_root,
                                   false, false, &admission);
    }
    free(admission.terms);
    free(admission.heads);
    atom_visit_set_free(&admission.queued);
    *plan = (HeSharedExecutionPlan){
        .effects = admission.effects,
        .native_resource_operations = admission.native_resource_operations,
        .native_contracts = admission.native_contracts,
        .rereads = he_raw_flow_rereads(&run_flow),
        .open_root = admission.open_root,
        .typed_dispatch = admission.typed_dispatch,
        .result_provenance = provenance,
    };
    return admitted;
}

/* Work objects have already captured their source and enter with no base
 * environment. Keep their established admission interface explicit. */
static bool he_shared_execution_admit(Space *space, Arena *arena,
    Atom *source, bool preserve_bindings, HeSharedExecutionPlan *plan) {
    return he_shared_execution_admit_environment(space, arena, source,
                                                preserve_bindings, NULL, plan);
}

/* Only source-certified results cross this boundary with marks: a
 * completed value marked at every node, as HE's evaluation of each stuck
 * call marks it, and a collected tuple whose items are such values. Raw
 * producer returns keep their original carrier. */
static void he_shared_complete_returns(Arena *arena, OutcomeSet *outcomes,
    CettaCount start, HeReturnProvenance provenance) {
    if (!(provenance & (HE_RETURN_COMPLETED | HE_RETURN_COLLECTED)) ||
        eval_current_language_id() != CETTA_LANGUAGE_HE ||
        active_profile_uses_rust_he_compat_semantics())
        return;
    for (CettaCount i = start; i < outcomes->len; i++) {
        Outcome *item = &outcomes->items[i];
        Atom *value = outcome_atom_materialize(arena, item);
        if (!value) {
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
            return;
        }
        Atom *completed = (provenance & HE_RETURN_COLLECTED)
            ? he_collected_value(arena, value)
            : he_completed_value(arena, value);
        if (!completed || completed == value) continue;
        /* Preserve the complete logical/conditional carrier. The closed
         * materialized term needs no private slots, but delayed data can. */
        item->atom = completed;
        item->materialized_atom = completed;
    }
}

static void he_prepared_completion_finish(Arena *arena, OutcomeSet *outcomes,
                                          CettaCount start,
                                          HePreparedMarks marks) {
    if (marks == HE_PREPARED_MARKS_COMPLETED) {
        he_shared_complete_returns(arena, outcomes, start, HE_RETURN_COMPLETED);
        return;
    }
    if (marks != HE_PREPARED_MARKS_ROOT)
        return;
    for (CettaCount i = start; i < outcomes->len; i++) {
        Outcome *item = &outcomes->items[i];
        Atom *value = outcome_atom_materialize(arena, item);
        if (!value) {
            eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
            return;
        }
        Atom *marked = he_stuck_call_value(arena, value);
        if (!marked || marked == value) continue;
        item->atom = marked;
        item->materialized_atom = marked;
    }
}

static bool he_shared_execution_try(Space *space, Arena *arena, Atom *source,
    Atom *type, int fuel, const Bindings *environment, bool preserve_bindings,
    OutcomeSet *outcomes) {
    if (!he_shared_execution_candidate(space, source, type, fuel))
        return false;
    /* The source qualification and the program observation form one read
     * window. A suspended program owner alone cannot establish currency.
     * Workers retain their canonical adapter until shared program mutation
     * and compiled episodes have a separately qualified concurrent contract. */
    CETTA_SCOPED_SPACE_OBSERVE(he_execution_observation, space);
    HeSharedExecutionPlan plan;
    if (!he_shared_execution_admit_environment(space, arena, source, preserve_bindings,
                                               environment, &plan))
        return false;
    CettaCount result_start = outcomes->len;
    SymbolId source_head = atom_head_symbol_id(source);
    /* HE's closed collapse consumes the complete, ordered bag. Try the
     * prepared producer at the collector itself, before allocating a
     * search episode. Its unmarked tuple keeps each completed item's mark. */
    if (source_head == g_builtin_syms.collapse && source->expr.len == 2u &&
        !plan.open_root && !plan.effects && !plan.typed_dispatch &&
        !plan.native_resource_operations && !preserve_bindings &&
        plan.result_provenance == HE_RETURN_COLLECTED &&
        !space_equations_may_match_known_head(space, source_head)) {
        if (eval_try_tcalc_collapse_slow(space, arena, source, CETTA_LANGUAGE_HE,
                                        environment, outcomes))
            return true;
        CettaPreparedPureAnswersResult reified = prepared_pure_closed_answers_execute(
            space, arena, source->expr.elems[1], fuel,
            eval_execution_prepared_cache(), NULL, false, outcomes, true);
        if (reified == CETTA_PREPARED_PURE_ANSWERS_COMPLETE ||
            reified == CETTA_PREPARED_PURE_ANSWERS_STOPPED)
            return true;
    }
    /* Retain the existing qualified closed realizations before allocating a
     * relational episode. A decline publishes nothing and leaves the source
     * for the general machine; open calls never enter this closed attempt. */
    if (!plan.open_root && !plan.native_resource_operations &&
        !plan.typed_dispatch &&
        source && source->kind == ATOM_EXPR &&
        source_head != SYMBOL_ID_NONE && !symbol_id_is_builtin(source_head)) {
        Bindings empty;
        bindings_init(&empty);
        const Bindings *outer = environment ? environment : &empty;
        PreparedPureProgramCache *cache = eval_execution_prepared_cache();
        CettaCallOutcome returned;
        if (prepared_pure_closed_call_try(
                space, arena, source, fuel, false, false, cache, &returned)) {
            if (returned.kind == CETTA_CALL_VALUE)
                outcome_set_add_prefixed(arena, outcomes, returned.term, &empty,
                    outer, preserve_bindings);
            he_shared_complete_returns(arena, outcomes, result_start, plan.result_provenance);
            return true;
        }
        if (eval_unwinding() || eval_cancel_check())
            return true;
        CettaPreparedPureAnswersResult answers = prepared_pure_closed_answers_try(
            space, arena, source, fuel, cache, outer, preserve_bindings, outcomes);
        if (answers == CETTA_PREPARED_PURE_ANSWERS_COMPLETE ||
            answers == CETTA_PREPARED_PURE_ANSWERS_STOPPED) {
            he_shared_complete_returns(arena, outcomes, result_start, plan.result_provenance);
            return true;
        }
    }
    if (!g_library_context->petta_program)
        g_library_context->petta_program = petta_program_new_with_rules(eval_admitted_rule_forms());
    if (!g_library_context->petta_program ||
        !petta_program_synchronize_space(g_library_context->petta_program, space))
        return false;
    bool enclosing_active = g_active_petta_search_machine;
    bool enclosing_resource_operations = g_he_shared_execution_native_resource_operations;
    g_he_shared_execution = true;
    g_he_shared_execution_native_resource_operations = plan.native_resource_operations;
    g_he_shared_execution_effect_free = !plan.effects;
    g_he_shared_execution_rereads = plan.rereads;
    bool enclosing_typed_dispatch = g_he_shared_execution_typed_dispatch;
    g_he_shared_execution_typed_dispatch = plan.typed_dispatch;
    g_active_petta_search_machine = true;
    bool complete = petta_eval_machine_run(space, arena, source, type, fuel,
        environment, preserve_bindings, outcomes, PETTA_RELATION_SAFETY_STATIC,
        CETTA_SEARCH_CONTROLLER_INLINE_DEPTH_FIRST, false, false);
    g_active_petta_search_machine = enclosing_active;
    g_he_shared_execution_typed_dispatch = enclosing_typed_dispatch;
    g_he_shared_execution = false;
    g_he_shared_execution_native_resource_operations = enclosing_resource_operations;
    he_shared_complete_returns(arena, outcomes, result_start, plan.result_provenance);
    return complete;
}
