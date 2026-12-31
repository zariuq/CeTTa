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

/* A closure joins the obligations of all its matches. A local query
 * may introduce fresh names. A query admitted using the current rows
 * must finish inside this read window, even if its receiver is local. */
enum {
    HE_QUERY_LOCAL = 1u,
    HE_QUERY_LIVE = 2u,
};

typedef struct {
    const Atom *pattern;
    const Atom *key;
} HeCaseDemand;

/* A caller's proof can leave named row checks to repeat at entry.
 * Contract only identical checks, never receiver rows or call sites.
 * More dependencies than fit here just keep the full admission walk. */
typedef struct {
    SymbolId receiver, relation;
    uint64_t instance;
} HeRowCheck;

typedef struct {
    HeRowCheck checks[4];
    unsigned count;
} HeRowChecks;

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
    HeCaseDemand *cases;
    size_t case_count, case_capacity;
    bool body_requires_canonical;
    HeRowChecks *live_checks;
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
    unsigned queries;
    bool structured_binder;
    bool truth_case;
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
    /* Whether some equation body applies a typed operation to an argument it
     * evaluates (he_typed_operation_computes). */
    bool typed_operations_compute;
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
    /* Some body applies a typed operation to an argument it evaluates. */
    bool typed_operations_compute;
    /* A typed call in the closure runs at the dispatch boundary. */
    bool typed_dispatch;
    HeRawFlowFlags raw_flow;
    SpaceTheoryToken token;
    uint64_t authority;
} HeClosureDecision;

/* A decision that is pushed out costs a walk through all that its function
 * reaches, so there is room for the functions of a large program. */
#define HE_CLOSURE_DECISIONS 2048u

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
    if (admission->queries & HE_QUERY_LIVE)
        return;
    uint64_t authority = he_execution_authority_generation();
    HeClosureDecision *slot = he_closure_decision_slot(head, open_root, stream);
    *slot = (HeClosureDecision){.head = head, .open_root = open_root,
        .stream = stream, .admitted = admitted,
        .effects = admitted && admission->effects,
        .native_resource_operations = admitted && admission->native_resource_operations,
        .native_contracts = admitted ? admission->native_contracts : 0u,
        .queries = admitted && admission->queries,
        /* A caller reaching a new query must re-establish row closure
         * before relaxing a comparison. This summary carries no row proof. */
        .structured_binder = admitted &&
            (admission->structured_binder || admission->truth_case),
        .fresh_variables = admitted && admission->fresh_variables,
        .match_bindings_escape = admitted && admission->match_bindings_escape,
        .collected_fresh = admitted && admission->collected_fresh,
        .raise_unshaped = admitted && admission->raise_unshaped,
        .typed_operations_compute = admitted && admission->typed_operations_compute,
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

/* State construction is the native host's, which observes the type of the
 * value: it must supersede PeTTa's data-wrapper form without making
 * allocation retryable. */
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

/* Whether new-state's operand needs no evaluation: it is evaluated already,
 * or what it says is a value, as a constructor over values is. */
static bool he_state_operand_ready(Space *space, Arena *arena, Atom *operand,
                                   int fuel) {
    if (operand->kind != ATOM_EXPR || !operand->expr.len ||
        atom_is_he_evaluated(operand))
        return true;
    bool over_values = !atom_is_error(operand) &&
        atom_has_constructor_head(space, arena, operand);
    for (CettaExprIndex i = 1u; over_values && i < operand->expr.len; i++) {
        Atom *part = operand->expr.elems[i];
        over_values = !atom_is_legacy_empty_or_error(part) &&
            (atom_eval_is_immediate_value(part, fuel) || atom_is_he_evaluated(part));
    }
    return over_values ||
        eval_has_normal_constructor_value(space, arena, operand, fuel);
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
         (eval_space_has_equations(space, atom_symbol_current_id(value)) ||
          is_grounded_op(atom_symbol_current_id(value)) ||
          (symbol_id_is_builtin_for(atom_symbol_current_id(value), eval_current_language_id()) &&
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
    return he_execution_literal_head(term->expr.elems[0]) &&
        !space_equations_may_match_unnamed_head(space);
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

/* The standard let row: three distinct variables on the left, and the right
 * `(unify <atom> <pattern> <template> Empty)` using those same variables.
 * Names are irrelevant. One such row is the library fast path; any other
 * multiset, including a duplicate of this wiring, is not. */
static bool he_let_library_wiring(const Atom *lhs, const Atom *rhs) {
    if (!lhs || lhs->kind != ATOM_EXPR || lhs->expr.len != 4u ||
        atom_head_symbol_id(lhs) != g_builtin_syms.let)
        return false;
    Atom *pattern = lhs->expr.elems[1];
    Atom *atom = lhs->expr.elems[2];
    Atom *template = lhs->expr.elems[3];
    if (!pattern || !atom || !template ||
        pattern->kind != ATOM_VAR || atom->kind != ATOM_VAR ||
        template->kind != ATOM_VAR ||
        var_id_eq(pattern->var_id, atom->var_id) ||
        var_id_eq(pattern->var_id, template->var_id) ||
        var_id_eq(atom->var_id, template->var_id))
        return false;
    if (!rhs || rhs->kind != ATOM_EXPR || rhs->expr.len != 5u ||
        atom_head_symbol_id(rhs) != g_builtin_syms.unify)
        return false;
    Atom *value = rhs->expr.elems[1];
    Atom *matched = rhs->expr.elems[2];
    Atom *body = rhs->expr.elems[3];
    return value && matched && body &&
        value->kind == ATOM_VAR && var_id_eq(value->var_id, atom->var_id) &&
        matched->kind == ATOM_VAR && var_id_eq(matched->var_id, pattern->var_id) &&
        body->kind == ATOM_VAR && var_id_eq(body->var_id, template->var_id) &&
        atom_is_symbol_id(rhs->expr.elems[4], g_builtin_syms.empty);
}

static bool he_let_proven_library_snapshot(Space *space) {
    SpaceEquationCursor cursor;
    if (!space || !space_equation_cursor_init(space, g_builtin_syms.let, &cursor))
        return false;
    unsigned count = 0u;
    for (;;) {
        SpaceEquationOccurrenceId id;
        SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
        if (step == SPACE_EQUATION_CURSOR_END)
            break;
        SpaceEquationOccurrence occurrence;
        if (step != SPACE_EQUATION_CURSOR_ITEM ||
            !space_rule_occurrence_resolve(id, eval_admitted_rule_forms(), &occurrence) ||
            !he_let_library_wiring(occurrence.lhs, occurrence.rhs))
            return false;
        if (++count > 1u)
            return false;
    }
    return count == 1u;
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
    if (!space_equation_cursor_init(space, head, &cursor))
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
            /* HE's if rows are keyed by its Bool values only; PeTTa's
             * lowercase spellings are ordinary symbols in HE. */
            bool truth = lhs->expr.len >= 2u && is_true_atom(lhs->expr.elems[1]);
            if ((lhs->expr.len != 3u && lhs->expr.len != 4u) ||
                (!truth && !is_false_atom(lhs->expr.elems[1])) ||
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

static bool he_binding_order_holds(HeExecutionAdmission *admission,
                                   const Atom *head, const Atom *body);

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

/* The parts of a text that one walk has asked, each in its position (its
 * depth, and a flag where the question has one).  An equation's body may be
 * a value that holds a part many times, with far more paths than parts; a
 * walk that ends at its first refusal need ask a part once in a position.
 * A small text is walked without a memory. */
typedef struct {
    CettaNodeMemo asked;
    uint32_t steps;
} HeTextWalk;

enum { HE_TEXT_WALK_SMALL = 64u };

static bool he_text_walk_enters(HeTextWalk *walk, const Atom *part,
                                uint32_t position) {
    if (walk->steps < HE_TEXT_WALK_SMALL) {
        walk->steps++;
        return true;
    }
    uintptr_t asked = 0u;
    if (cetta_node_memo_find(&walk->asked, part, position, &asked))
        return false;
    cetta_node_memo_store(&walk->asked, part, position, 1u);
    return true;
}

/* Heads whose single answer is being decided (he_head_single_answer_in),
 * and the parts that were asked. */
typedef struct {
    SymbolId *heads;
    size_t len, cap;
    HeTextWalk walk;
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
/* Depth bound for HE admission walks (all walks carry memoization / visited
 * sets so deep linear let/case/arithmetic chains stay O(N)). */
#define HE_EXECUTION_WALK_MAX_DEPTH 2048u

static bool he_term_single_answer_in(Space *space, const Atom *term,
                                     HeSingleAnswerScope *scope,
                                     uint32_t depth) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u)
        return true;
    if (depth >= HE_EXECUTION_WALK_MAX_DEPTH)
        return false;
    if (!he_text_walk_enters(&scope->walk, term, depth))
        return true;
    const Atom *head = term->expr.elems[0];
    CettaExprLen len = term->expr.len;
    SymbolId id = head->kind == ATOM_SYMBOL ? atom_symbol_current_id(head)
                                            : SYMBOL_ID_NONE;
    HeOccurrenceBound bound = he_intrinsic_occurrences(id, eval_is_reify_head(id));
    if (bound != HE_OCCURRENCES_UNDECIDED)
        return bound == HE_OCCURRENCES_AT_MOST_ONE;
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
    if (depth >= HE_EXECUTION_WALK_MAX_DEPTH)
        return false;
    SpaceEquationCursor cursor;
    if (!space_rule_cursor_init(
            space, head, eval_admitted_rule_forms(), &cursor))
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

/* Closed data clauses have the same occurrence bounds before and after
 * preparation. Retain the HE syntax walk for open or inconclusive calls. */
static bool he_term_may_branch(Space *space, Arena *arena, Atom *term,
                               uint32_t depth) {
    if (term && term->kind == ATOM_EXPR && term->expr.len && !atom_has_vars(term)) {
        CettaPreparedPureBranching fact;
        if (prepared_pure_branching(eval_execution_prepared_cache(), space, arena, term, &fact)) {
            HeOccurrenceBound bound = he_data_occurrences(&fact, space, term);
            if (bound != HE_OCCURRENCES_UNDECIDED)
                return bound == HE_OCCURRENCES_KEEP_CHOICES;
        }
    }
    HeSingleAnswerScope scope = {0};
    bool single = he_term_single_answer_in(space, term, &scope, depth);
    free(scope.heads);
    cetta_node_memo_free(&scope.walk.asked);
    return !single;
}

/* Whether `term`, read where its value is consumed in place, keeps every
 * evaluation within it that may give more than one answer out of that
 * place: such an evaluation must not be there, and a collection within it
 * must itself be in shape. */
static bool he_answers_leave_in_tail(Space *space, const Atom *term,
                                     bool tail, uint32_t depth,
                                     HeTextWalk *walk,
                                     HeSingleAnswerScope *single_scope);

static bool he_value_in_place(Space *space, const Atom *term,
                              uint32_t depth, HeTextWalk *walk,
                              HeSingleAnswerScope *single_scope) {
    return he_term_single_answer_in(space, term, single_scope, depth) &&
        he_answers_leave_in_tail(space, term, false, depth, walk, single_scope);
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
                                     bool tail, uint32_t depth,
                                     HeTextWalk *walk,
                                     HeSingleAnswerScope *single_scope) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u)
        return true;
    if (depth >= HE_EXECUTION_WALK_MAX_DEPTH)
        return false;
    if (!he_text_walk_enters(walk, term, depth * 2u + tail))
        return true;
    const Atom *head = term->expr.elems[0];
    SymbolId id = head->kind == ATOM_SYMBOL ? atom_symbol_current_id(head) : SYMBOL_ID_NONE;
    CettaExprLen len = term->expr.len;
    if (eval_is_reify_head(id) && len == 2u)
        return he_answers_leave_in_tail(space, term->expr.elems[1], true,
                                        depth + 1u, walk, single_scope);
    if (id == g_builtin_syms.quote || id == g_builtin_syms.add_atom ||
        id == g_builtin_syms.remove_atom)
        return true;
    if (id == g_builtin_syms.let && len == 4u)
        return he_value_in_place(space, term->expr.elems[2], depth + 1u,
                                 walk, single_scope) &&
            he_answers_leave_in_tail(space, term->expr.elems[3], tail,
                                     depth + 1u, walk, single_scope);
    if (id == g_builtin_syms.let_star && len == 3u) {
        const Atom *bindings = term->expr.elems[1];
        if (bindings->kind != ATOM_EXPR)
            return false;
        for (CettaExprIndex index = 0u; index < bindings->expr.len; index++) {
            const Atom *binding = bindings->expr.elems[index];
            if (binding->kind != ATOM_EXPR || binding->expr.len != 2u ||
                !he_value_in_place(space, binding->expr.elems[1], depth + 1u,
                                   walk, single_scope))
                return false;
        }
        return he_answers_leave_in_tail(space, term->expr.elems[2], tail,
                                        depth + 1u, walk, single_scope);
    }
    if (id == g_builtin_syms.if_text && (len == 3u || len == 4u))
        return he_value_in_place(space, term->expr.elems[1], depth + 1u,
                                 walk, single_scope) &&
            he_answers_leave_in_tail(space, term->expr.elems[2], tail,
                                     depth + 1u, walk, single_scope) &&
            (len == 3u ||
             he_answers_leave_in_tail(space, term->expr.elems[3], tail,
                                      depth + 1u, walk, single_scope));
    if (id == g_builtin_syms.case_text && len == 3u) {
        const Atom *branches = term->expr.elems[2];
        if (!he_value_in_place(space, term->expr.elems[1], depth + 1u,
                               walk, single_scope) ||
            branches->kind != ATOM_EXPR)
            return false;
        for (CettaExprIndex index = 0u; index < branches->expr.len; index++) {
            const Atom *branch = branches->expr.elems[index];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u ||
                !he_answers_leave_in_tail(space, branch->expr.elems[1], tail,
                                          depth + 1u, walk, single_scope))
                return false;
        }
        return true;
    }
    /* A match's template instances answer for the match. */
    if (id == g_builtin_syms.match && len == 4u)
        return tail && he_answers_leave_in_tail(space, term->expr.elems[3],
                                                true, depth + 1u, walk,
                                                single_scope);
    if (id == g_builtin_syms.superpose)
        return false;
    if (id != SYMBOL_ID_NONE && !he_execution_intrinsic(id) && !tail &&
        eval_space_has_equations(space, id) &&
        !he_term_single_answer_in(space, term, single_scope, depth))
        return false;
    for (CettaExprIndex index = id != SYMBOL_ID_NONE ? 1u : 0u;
         index < len; index++) {
        if (!he_value_in_place(space, term->expr.elems[index], depth + 1u,
                               walk, single_scope))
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
static bool he_raise_forms_admitted(const Atom *term, uint32_t depth,
                                    HeTextWalk *walk) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u)
        return true;
    if (depth >= HE_EXECUTION_WALK_MAX_DEPTH)
        return false;
    if (!he_text_walk_enters(walk, term, depth))
        return true;
    SymbolId id = atom_head_symbol_id(term);
    if (id == g_builtin_syms.quote)
        return true;
    if (id == g_builtin_syms.case_text || id == g_builtin_syms.superpose)
        return false;
    for (CettaExprIndex index = 0u; index < term->expr.len; index++)
        if (!he_raise_forms_admitted(term->expr.elems[index], depth + 1u,
                                     walk))
            return false;
    return true;
}

/* Whether an equation body keeps HE's order on the compiled machine where
 * errors raise to the innermost collection (raises_he_errors): its answers
 * leave in tail (he_answers_leave_in_tail), and its forms are those
 * he_raise_forms_admitted takes. */
static bool he_body_raise_shaped(Space *space, const Atom *body) {
    HeTextWalk answers = {0}, forms = {0};
    HeSingleAnswerScope single_scope = {0};
    bool shaped = he_answers_leave_in_tail(space, body, true, 0u, &answers,
                                           &single_scope) &&
        he_raise_forms_admitted(body, 0u, &forms);
    free(single_scope.heads);
    cetta_node_memo_free(&single_scope.walk.asked);
    cetta_node_memo_free(&answers.asked);
    cetta_node_memo_free(&forms.asked);
    return shaped;
}

/* Whether `term` applies arithmetic, an order or an equality to an argument
 * that is itself evaluated (an expression).  HE checks the operation's
 * written arguments before it evaluates any and casts each value at its
 * formal (he_machine_argument_formals); the compiled machine evaluates the
 * arguments and applies the operation to their values, which agrees with HE
 * on every answer but a refusal.  Where errors withdraw the run, a refusal
 * hands the run back whole; where they raise, the refusal would raise the
 * operation's own error, so such a closure stays with the shared machine. */
static bool he_typed_operation_computes_in(const Atom *term, uint32_t depth,
                                           HeTextWalk *walk) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u)
        return false;
    if (depth >= HE_EXECUTION_WALK_MAX_DEPTH)
        return true;
    if (!he_text_walk_enters(walk, term, depth))
        return false;
    SymbolId id = atom_head_symbol_id(term);
    if (id == g_builtin_syms.quote)
        return false;
    if (term->expr.len == 3u && he_typed_intrinsic(id))
        for (CettaExprIndex index = 1u; index < 3u; index++)
            if (term->expr.elems[index]->kind == ATOM_EXPR &&
                term->expr.elems[index]->expr.len)
                return true;
    for (CettaExprIndex index = 0u; index < term->expr.len; index++)
        if (he_typed_operation_computes_in(term->expr.elems[index],
                                           depth + 1u, walk))
            return true;
    return false;
}

static bool he_typed_operation_computes(const Atom *term) {
    HeTextWalk walk = {0};
    bool computes = he_typed_operation_computes_in(term, 0u, &walk);
    cetta_node_memo_free(&walk.asked);
    return computes;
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
    SymbolId head = atom_symbol_current_id(term->expr.elems[0]);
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
    if (!space_rule_cursor_init(
            space, head, eval_admitted_rule_forms(), &cursor))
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

/* All three head caches need a completed enumeration, including when
 * the correct answer is empty. Never publish a failed lookup as empty. */
static bool he_read_head_types(Space *space, Arena *arena, SymbolId head,
                               Atom ***types, uint32_t *count) {
    Atom *subject = atom_symbol_id(arena, head);
    if (subject) {
        *count = eval_get_atom_types_profiled(space, arena, subject, types);
        if (!(cetta_native_memory_failed && cetta_native_memory_failed()))
            return true;
        free(*types);
    }
    eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
    return false;
}

/* A type kept for later calls, with its variables numbered: the table that
 * lives as long as the program then holds one atom for it however often it
 * is read, where the fresh variables of each reading would be new ones
 * there.  A call that matches against it takes a fresh copy
 * (cetta_instantiate_frame_syntax). */
static Atom *he_kept_type(Arena *arena, Atom *type) {
    CettaVarMap numbers;
    cetta_var_map_init(&numbers);
    Atom *kept = cetta_compile_frame_syntax(arena, type, &numbers);
    cetta_var_map_free(&numbers);
    return kept;
}

/* An HE head whose typed calls the shared machine runs at HE's dispatch
 * boundary: user equations and one declared function type of the call's
 * arity, closed, with no metatype and no function among its formals and
 * range.  Answers that type, kept per program, head and arity; NULL for any
 * other head. */
static Atom *he_dispatch_signature(Space *space, SymbolId head,
                                   CettaExprLen arity) {
    if (!space || head == SYMBOL_ID_NONE || is_grounded_op(head) ||
        symbol_id_is_builtin_for(head, eval_current_language_id()) || arity == 0u ||
        !space_head_declares_type(space, head) ||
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
    uint32_t count;
    if (!he_read_head_types(space, &scratch, head, &types, &count)) {
        arena_free(&scratch);
        return NULL;
    }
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
    if (ok && !memo->signature) {
        memo->ready = false;
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return NULL;
    }
    memo->space = space;
    memo->program = space_theory_token(space);
    memo->head = head;
    memo->arity = arity;
    memo->ready = true;
    return memo->signature;
}

/* HE's literal types, interned per symbol table: no builtin names them. */
typedef struct {
    SymbolId number;
    SymbolId string;
    SymbolId boolean;
} HeLiteralTypeIds;

static const HeLiteralTypeIds *he_literal_type_ids(void) {
    static _Thread_local const SymbolTable *table = NULL;
    static _Thread_local uint64_t table_instance_id = 0u;
    static _Thread_local HeLiteralTypeIds ids = {
        SYMBOL_ID_NONE, SYMBOL_ID_NONE, SYMBOL_ID_NONE};
    if (!g_symbols)
        return &ids;
    uint64_t instance = symbol_table_instance_id(g_symbols);
    if (table != g_symbols || table_instance_id != instance) {
        table = g_symbols;
        table_instance_id = instance;
        ids.number = symbol_intern_cstr(g_symbols, "Number");
        ids.string = symbol_intern_cstr(g_symbols, "String");
        ids.boolean = symbol_intern_cstr(g_symbols, "Bool");
    }
    return &ids;
}

/* A formal whose members are literals: HE's cast of an answer at it is
 * settled by the answer's kind in nearly every case, so where the machine
 * evaluates such an argument, it casts the argument's value as it returns
 * (he_machine_argument_formals) instead of the host evaluating the whole
 * call itself. */
static bool he_value_checked_formal(Atom *formal) {
    if (!formal || formal->kind != ATOM_SYMBOL)
        return false;
    SymbolId id = atom_symbol_current_id(formal);
    const HeLiteralTypeIds *ids = he_literal_type_ids();
    return id != SYMBOL_ID_NONE &&
        (id == ids->number || id == ids->string || id == ids->boolean);
}

/* Whether the host casts the machine's values at literal formals: in the
 * profiles whose HE checks a %Undefined% answer at its formal (HE-fixed
 * #1154). he-compat keeps Rust HE main, which leaves that answer unchecked. */
static bool he_host_casts_literal_formals(void) {
    return !active_profile_uses_rust_he_compat_semantics() || eval_he_dtt_active();
}

/* Whether `value` is a member of the literal formal, a symbol that
 * he_value_checked_formal accepts, by its kind alone. */
static bool he_value_fits_literal_formal(Atom *value, Atom *formal) {
    if (!value)
        return false;
    SymbolId id = atom_symbol_current_id(formal);
    const HeLiteralTypeIds *ids = he_literal_type_ids();
    if (id == ids->boolean)
        return is_true_atom(value) || is_false_atom(value);
    if (value->kind != ATOM_GROUNDED)
        return false;
    switch (value->ground.gkind) {
    case GV_INT: case GV_FLOAT: case GV_BIGINT: case GV_RATIONAL:
        return id == ids->number;
    case GV_STRING:
        return id == ids->string;
    default:
        return false;
    }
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
    arena_init_detached(&scratch);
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
             atom_symbol_current_id(argument) == g_builtin_syms.empty) ||
            (argument->kind == ATOM_SYMBOL &&
             eval_space_has_equations(space, atom_symbol_current_id(argument)))) {
            strict = false;
            break;
        }
        /* A value fits %Undefined%; an expression whose typings are all
         * errors fits nowhere. */
        if (undefined && (argument->kind != ATOM_EXPR || eval_he_dtt_active()))
            continue;
        Atom **types = NULL;
        bool more = false;
        uint32_t count = he_read_value_types(space, &scratch, argument, &types,
                                             &more);
        /* he-dtt: the shortcut needs the argument's types in full; when the
         * bound leaves them unfinished, the host's lazy check decides. */
        if (he_dtt_types_unfinished()) {
            free(types);
            strict = false;
            break;
        }
        bool fits = false;
        for (uint32_t t = 0u; !fits && t < count; t++) {
            Bindings bindings;
            bindings_init(&bindings);
            fits = types[t] && match_types(types[t], formal, &bindings,
                                           &scratch);
            bindings_free(&bindings);
        }
        bool exact = count == 1u && !more && types[0] &&
            atom_eq(types[0], formal);
        free(types);
        strict = fits;
        if (!strict || undefined || argument->kind != ATOM_EXPR)
            continue;
        SymbolId head = atom_head_symbol_id(argument);
        if (head != SYMBOL_ID_NONE && !is_grounded_op(head) &&
            !symbol_id_is_builtin_for(head, eval_current_language_id()) &&
            cetta_call_untyped(
                space, CETTA_LANGUAGE_HE, head, argument->expr.len - 1u)) {
            HeExpectedCast cast = he_expected_cast(space, argument, formal);
            /* Where the machine casts each value at a literal formal
             * (he_machine_argument_formals), an argument whose every answer
             * HE casts there, or meets it exactly, runs in the machine; one
             * HE leaves unchecked is the host's to evaluate. */
            if (he_host_casts_literal_formals() && he_value_checked_formal(formal))
                strict = cast == HE_CAST_NEUTRAL || cast == HE_CAST_AT_EXPECTED;
            else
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

static bool he_typed_dispatch_match_expr(Space *space, const Atom *expr,
                                         bool eval_pos, void *ctx) {
    (void)eval_pos;
    (void)ctx;
    SymbolId head = atom_head_symbol_id(expr);
    return head != SYMBOL_ID_NONE &&
           he_dispatch_signature(space, head, expr->expr.len - 1u) != NULL;
}

typedef struct {
    const Space *space;
    SpaceTheoryToken program;
    SpaceReadToken data;
    SymbolId head;
    CettaExprLen arity;
    bool ready;
    bool reaches;
} HeTypedReachMemo;

static _Thread_local HeTypedReachMemo g_he_typed_reach_memo[64];

/* Whether a call of `head` can reach a typed call at the dispatch boundary
 * (he_dispatch_signature), through the equations it and its callees have;
 * kept per program, head and arity.  Delegates to the unified reachability
 * walk in space_theory.{h,c}. */
static bool he_head_reaches_typed_dispatch(Space *space, SymbolId head,
                                           CettaExprLen arity) {
    if (!space || head == SYMBOL_ID_NONE)
        return false;
    HeTypedReachMemo *memo =
        &g_he_typed_reach_memo[((size_t)head * 31u + arity) & 63u];
    if (memo->ready && memo->space == space && memo->head == head &&
        memo->arity == arity && space_theory_token_is_current(memo->program) &&
        space_read_token_unmoved(memo->data, space))
        return memo->reaches;
    bool reaches = he_dispatch_signature(space, head, arity) != NULL;
    if (!reaches) {
        SpaceTheoryReachTarget target = {
            .match_expr = he_typed_dispatch_match_expr,
            .admitted_rule_forms = eval_admitted_rule_forms(),
            .check_data_on_match = true,
        };
        reaches = space_theory_head_reaches(space, head, &target) !=
                  SPACE_THEORY_REACH_NO;
    }
    *memo = (HeTypedReachMemo){.space = space,
        .program = space_theory_token(space),
        .data = space_read_token(space),
        .head = head, .arity = arity,
        .ready = true, .reaches = reaches};
    return reaches;
}

/* The same for a body term. */
static bool he_term_reaches_typed_dispatch(Space *space, const Atom *term) {
    if (!space || !term)
        return false;
    SpaceTheoryReachTarget target = {
        .match_expr = he_typed_dispatch_match_expr,
        .admitted_rule_forms = eval_admitted_rule_forms(),
        .check_data_on_match = true,
    };
    return space_theory_term_reaches(space, term, &target) !=
           SPACE_THEORY_REACH_NO;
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
    arena_init_detached(&scratch);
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
            if (he_dtt_types_unfinished()) {
                fit = false;
                break;
            }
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
    return !intrinsic && head != SYMBOL_ID_NONE && !collection &&
        !library_stream && (is_grounded_op(head) || symbol_id_is_builtin_for(head, eval_current_language_id()) ||
                           (space_head_declares_type(space, head) &&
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

static bool he_execution_term_computes(Space *space, const Atom *term);

static bool he_query_receiver_ready(Space *program, Space *data, bool local) {
    return data && (local || (!data->overlay_base && space_match_scan_reads_as_engine(data))) &&
        data->native.universe == program->native.universe &&
        !space_reads_type_evidence(data) &&
        !space_equations_may_match_unnamed_head(program);
}

static void he_note_row_checks(HeExecutionAdmission *admission,
                               const Atom *reference, bool local, const Atom *pattern) {
    HeRowChecks *set = admission->live_checks;
    if (!set)
        return;
    SymbolId receiver = SYMBOL_ID_NONE;
    uint64_t instance = 0;
    if (!local && reference->kind == ATOM_SYMBOL) {
        receiver = atom_symbol_current_id(reference);
    } else if (!local && reference->kind == ATOM_GROUNDED) {
        /* A reader can resolve a name at parse time. A registry key is
         * a way to find the live space again, not a license to substitute
         * another definition for the captured space. */
        for (uint32_t j = 0u; j < g_registry->len; ++j) {
            RegistryEntry *entry = &g_registry->entries[j];
            Atom *value = entry->value;
            if (value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_SPACE &&
                value->ground.ptr == reference->ground.ptr) {
                instance = space_instance_id(value->ground.ptr);
                if (instance) receiver = entry->key;
                break;
            }
        }
    }
    if (receiver == SYMBOL_ID_NONE) {
        admission->live_checks = NULL;
        return;
    }
    bool conjunction = atom_head_symbol_id(pattern) == g_builtin_syms.comma;
    for (CettaExprIndex i = conjunction ? 1u : 0u;
         i < (conjunction ? pattern->expr.len : 1u); ++i) {
        SymbolId relation = atom_head_symbol_id(conjunction ? pattern->expr.elems[i] : pattern);
        unsigned j = 0;
        while (j < set->count && (set->checks[j].receiver != receiver ||
                                   set->checks[j].instance != instance ||
                                   set->checks[j].relation != relation))
            ++j;
        if (j != set->count)
            continue;
        if (set->count == sizeof(set->checks) / sizeof(*set->checks)) {
            admission->live_checks = NULL;
            return;
        }
        set->checks[set->count++] = (HeRowCheck){receiver, relation, instance};
    }
}

/* A match has two contexts. Lookup enumerates occurrences in the
 * receiver. The enclosing program interprets each resulting instance.
 * Only synchronous, read-only plans may borrow another native Space. */
static bool he_execution_match_source(HeExecutionAdmission *admission,
                                       Atom *match) {
    Atom *reference = match->expr.elems[1];
    Space *data = g_registry
        ? resolve_registry_space_payload(g_registry, reference) : NULL;
    bool direct = reference->kind == ATOM_GROUNDED &&
        reference->ground.gkind == GV_SPACE;
    bool local = data == admission->space && (direct ||
        atom_is_symbol_id(reference, g_builtin_syms.self));
    if (local && !admission->truth_case) {
        admission->queries |= HE_QUERY_LOCAL;
        return true;
    }
    /* A projection with no computation is already one canonical query. */
    if (!local && !he_execution_term_computes(admission->space, match->expr.elems[3]))
        return false;
    admission->queries |= HE_QUERY_LIVE;
    bool valid = data && !admission->stream &&
        (direct || reference->kind == ATOM_SYMBOL) &&
        he_query_receiver_ready(admission->space, data, local) &&
        match_pattern_has_ground_rows(data, match->expr.elems[2]);
    if (valid && admission->live_checks)
        he_note_row_checks(admission, reference, local, match->expr.elems[2]);
    cetta_runtime_stats_inc(valid ? CETTA_RUNTIME_COUNTER_HE_QUERY_ROWS_VALIDATED
                                  : CETTA_RUNTIME_COUNTER_HE_QUERY_ROWS_DECLINE);
    return valid;
}

static bool he_case_row_key(Space *space, const Atom *pattern, const Atom *key);

static bool he_literal_tuple_argument(Space *space, const Atom *value);

/* A nonempty tuple of literal fields can neither run code nor bind into
 * the caller. Splitting it has one result at the declared syntax boundary.
 * Keep this shape fact separate from the multiplicity of the enclosing call. */
static bool he_literal_split(Space *space, const Atom *pattern, const Atom *value) {
    if (pattern->kind != ATOM_EXPR || pattern->expr.len != 2u ||
        pattern->expr.elems[0]->kind != ATOM_VAR ||
        pattern->expr.elems[1]->kind != ATOM_VAR ||
        var_id_eq(pattern->expr.elems[0]->var_id, pattern->expr.elems[1]->var_id) ||
        atom_head_symbol_id(value) != g_builtin_syms.decons_atom ||
        value->expr.len != 2u || atom_is_he_evaluated(value) ||
        !he_literal_tuple_argument(space, value->expr.elems[1]) ||
        !value->expr.elems[1]->expr.len ||
        !cetta_prepared_pure_he_structural_enabled() ||
        eval_space_has_equations(space, g_builtin_syms.decons_atom))
        return false;
    HeMacroArgument modes[HE_MACRO_MAX_ARITY];
    bool raw = false;
    return he_macro_signature(space, (Atom *)value, modes, &raw) && raw &&
        modes[0] == HE_MACRO_ARGUMENT_WRITTEN && !he_dtt_types_unfinished();
}

/* A function at an equation's producer boundary delivers its immediate
 * return to the ordinary return continuation. The same form in a value
 * position denotes syntax. The producer law is in MeTTapedia,
 * Mettapedia/Languages/MeTTa/HE/ImmediateEquationReturn.lean (equations). */
static Atom *he_immediate_return(const Atom *body) {
    if (atom_head_symbol_id(body) != g_builtin_syms.function ||
        body->expr.len != 2u || atom_is_he_evaluated(body))
        return NULL;
    Atom *step = body->expr.elems[1];
    return atom_head_symbol_id(step) == g_builtin_syms.return_text &&
            step->expr.len == 2u && !atom_is_he_evaluated(step)
        ? step->expr.elems[1] : NULL;
}

/* A fixed outer constructor cannot become a delimiter by substitution.
 * A variable or a computed head needs the ordinary return continuation.
 * The admission walk still checks the payload and all its callees. */
static Atom *he_return_payload(const Atom *body) {
    Atom *value = he_immediate_return(body);
    if (!value || value->kind == ATOM_VAR || atom_is_he_evaluated(value))
        return NULL;
    if (value->kind == ATOM_EXPR && value->expr.len) {
        SymbolId head = atom_head_symbol_id(value);
        if (head == SYMBOL_ID_NONE || head == g_builtin_syms.function ||
            head == g_builtin_syms.return_text)
            return NULL;
    }
    return value;
}

static bool he_equation_body_view(Space *space, const Atom *lhs, const Atom *source,
                                   Atom **body, const PettaPlanNode **plan) {
    Atom *value = he_return_payload(source);
    if (!value || space_head_declares_type(space, atom_head_symbol_id(lhs)))
        return false;
    Atom *payload = *body == source ? value : he_return_payload(*body);
    if (!payload || payload->kind != value->kind ||
        (value->kind == ATOM_EXPR && (payload->expr.len != value->expr.len ||
         atom_head_symbol_id(payload) != atom_head_symbol_id(value))))
        return false;
    *body = payload;
    *plan = petta_plan_child(petta_plan_child(*plan, 1u), 1u);
    return true;
}

static bool he_return_control_signature(HeExecutionAdmission *admission, SymbolId head) {
    if (eval_space_has_equations(admission->space, head))
        return false;
    Atom **types = NULL;
    uint32_t count = eval_get_atom_types_profiled(admission->space,
        admission->arena, atom_symbol_id(admission->arena, head), &types);
    bool valid = count == 1u && is_function_type(types[0]) && types[0]->expr.len == 3u;
    if (valid) {
        Atom *in = types[0]->expr.elems[1], *out = types[0]->expr.elems[2];
        if (head == g_builtin_syms.function || head == g_builtin_syms.collapse)
            valid = he_execution_type_name(in, "Atom") && he_execution_type_name(out, "Atom");
        else if (head == g_builtin_syms.reify)
            valid = he_execution_type_name(in, "Atom") &&
                atom_is_symbol_id(out, g_builtin_syms.undefined_type);
        else
            valid = in->kind == ATOM_VAR && out->kind == ATOM_VAR &&
                var_id_eq(in->var_id, out->var_id);
    }
    free(types);
    return valid;
}

static bool he_return_controls_valid(HeExecutionAdmission *admission) {
    static _Thread_local struct {
        SpaceTheoryToken token;
        uint64_t authority;
        bool valid;
    } memo;
    Space *space = admission->space;
    uint64_t authority = he_execution_authority_generation();
    if (authority && authority == memo.authority && memo.token.space == space &&
        space_theory_token_is_current(memo.token))
        return memo.valid;
    SpaceTheoryToken start = space_theory_token(space);
    bool valid = he_return_control_signature(admission, g_builtin_syms.function) &&
                 he_return_control_signature(admission, g_builtin_syms.return_text);
    if (authority && space_theory_token_cacheable(start) &&
        space_theory_token_is_current(start)) {
        memo.token = start;
        memo.authority = authority;
        memo.valid = valid;
    }
    return valid;
}

static bool he_execution_binding_source(HeExecutionAdmission *admission,
                                         Atom *pattern, Atom *producer) {
    return (!admission->stream && he_literal_split(admission->space, pattern, producer)) ||
        he_execution_push(admission, producer);
}

static bool he_execution_source_admitted(HeExecutionAdmission *admission,
                                         Atom *source) {
    if (__builtin_expect(
            space_may_have_equational_aliases(admission->space), 0) &&
        (eval_admitted_rule_forms() & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) &&
        space_theory_term_reaches_equational(
            admission->space, source, eval_admitted_rule_forms()) !=
            SPACE_THEORY_REACH_NO)
        return false;
    if (!he_execution_push(admission, source))
        return false;
    /* The LIFO walk visits the source arguments before the equations
     * queued below them. After crossing that boundary all remaining
     * operations belong to the program, including transitive callees. */
    size_t body_frontier = 0u;
    bool in_body = false;
    while (admission->length) {
        Atom *term = admission->terms[--admission->length];
        in_body |= admission->length < body_frontier;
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
            /* The operand is a value or a variable, which the host receives
             * with its actual binding. A computed operand retains the
             * canonical region, whose typed application evaluates it.
             * Existing binding/fresh-variable checks still judge the region. */
            if (he_execution_atom_holds_resource(term->expr.elems[1]) ||
                !he_state_operand_ready(admission->space, admission->arena,
                                        term->expr.elems[1], -1))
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
        /* A match completes its atoms before any template runs.
         * A template that is itself a match is a chain whose legs the
         * canonical owner orders; it stays there. */
        if (term && term->kind == ATOM_EXPR &&
            atom_head_symbol_id(term) == g_builtin_syms.match) {
            if (term->expr.len != 4u || (admission->open_root && !admission->stream) ||
                !he_execution_match_source(admission, term) ||
                atom_head_symbol_id(term->expr.elems[3]) == g_builtin_syms.match)
                return false;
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
        if (!term || he_execution_term_holds_resource(term) ||
            he_not_reducible(term))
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
            bool may_bind_empty = term->expr.elems[1]->kind == ATOM_EXPR;
            for (CettaExprIndex index = 0u; index < branches->expr.len; index++) {
                Atom *branch = branches->expr.elems[index];
                if (branch->kind != ATOM_EXPR || branch->expr.len != 2u ||
                    he_execution_atom_holds_resource(branch->expr.elems[0]) ||
                    !he_execution_push(admission, branch->expr.elems[1]))
                    return false;
                /* The shared identity arm can deliver Empty as source.
                 * If a branch embeds the missing key in a computation,
                 * HE must classify the whole instantiated expression. */
                Atom *test = branch->expr.elems[0];
                if (may_bind_empty && test->kind == ATOM_VAR &&
                    branch->expr.elems[1]->kind == ATOM_EXPR &&
                    cetta_observation_atom_contains_var(branch->expr.elems[1],
                                                        test->var_id))
                    return false;
                if (test->kind == ATOM_VAR ||
                    atom_is_symbol_id(test, g_builtin_syms.empty))
                    may_bind_empty = false;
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
                    !he_execution_binding_source(admission, binding->expr.elems[0],
                                                 binding->expr.elems[1]))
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
        /* Extended semantic handlers keep their owned coefficient,
         * demand and return continuations on the native evaluator.
         * Check callable symbol values through the same source view. */
        Atom head_call = {.kind = ATOM_EXPR,
            .expr = {.elems = &term, .len = 1u}};
        if (prepared_pure_requires_native_handler(admission->space,
                expression ? term : &head_call))
            return false;
        SymbolId head = expression ? atom_head_symbol_id(term) : atom_symbol_current_id(term);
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
              !is_grounded_op(head) &&
              !symbol_id_is_builtin_for(head, eval_current_language_id()))))
            return false;
        if ((head == g_builtin_syms.if_text ||
             head == g_builtin_syms.empty_form) &&
            !he_execution_intrinsic_signatures(admission, head)) {
            admission->body_requires_canonical = in_body;
            return false;
        }
        /* The structural machine interprets computed heads by application.
         * HE can instead match an equation against the entire compound head,
         * including a closed SKI term. That boundary needs HE's canonical
         * owner until the machine has a whole-head equation policy. */
        if (expression && head == SYMBOL_ID_NONE &&
            (admission->open_root || term->expr.elems[0]->kind != ATOM_VAR) &&
            !he_execution_scalar_head_inert(admission->space, term))
            return false;
        if (expression && head == g_builtin_syms.if_text) {
            /* A literal condition is admitted only as an HE Bool value: any
             * other symbol, PeTTa's lowercase false included, leaves the if
             * call unreduced, which the canonical evaluator answers. */
            Atom *condition = term->expr.elems[1];
            if ((term->expr.len != 3u && term->expr.len != 4u) ||
                (!is_true_atom(condition) &&
                 !is_false_atom(condition) &&
                 (!he_execution_condition_head(
                      atom_head_symbol_id(condition)) ||
                  expr_nargs(condition) != 2u)))
                return false;
            /* The check of a condition as it is written names a formal as it
             * is declared, the machine's check of its call as it is bound.
             * Where a type atom may type an operand whole, HE says which of
             * its typings the condition takes. */
            for (CettaExprIndex i = 1u; condition->kind == ATOM_EXPR &&
                 i < condition->expr.len; i++) {
                SymbolId operand = atom_head_symbol_id(condition->expr.elems[i]);
                if (condition->expr.elems[i]->kind == ATOM_EXPR &&
                    operand != SYMBOL_ID_NONE &&
                    !space_type_atoms_type_no_expression_of(admission->space,
                                                            operand))
                    return false;
            }
        }
        bool let_library = head == g_builtin_syms.let &&
            he_let_proven_library_snapshot(admission->space);
        /* He-compat specializes let only for that one library row. No row,
         * a different row, or a duplicate falls through to the equations. */
        if (intrinsic && head == g_builtin_syms.let &&
            active_profile_uses_rust_he_compat_semantics() && !let_library)
            return false;
        if (intrinsic && eval_space_has_equations(admission->space, head) &&
            !let_library &&
            ((head != g_builtin_syms.if_text && head != g_builtin_syms.empty_form) ||
             !he_execution_intrinsic_equations(admission->space, head)))
            return false;
        CettaExprLen term_arity = term->kind == ATOM_EXPR && term->expr.len
            ? term->expr.len - 1u : 0u;
        if (he_execution_head_requires_canonical(admission->space, head,
                term_arity, intrinsic, collection, library_stream)) {
            admission->body_requires_canonical = in_body;
            return false;
        }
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
                if (decided->queries)
                    admission->queries |= HE_QUERY_LOCAL;
                admission->structured_binder |= decided->structured_binder;
                admission->fresh_variables |= decided->fresh_variables;
                admission->match_bindings_escape |=
                    decided->match_bindings_escape;
                admission->collected_fresh |= decided->collected_fresh;
                admission->raise_unshaped |= decided->raise_unshaped;
                admission->typed_operations_compute |=
                    decided->typed_operations_compute;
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
                if (!space_rule_cursor_init(
                        admission->space, head, eval_admitted_rule_forms(), &cursor))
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
                        !space_rule_occurrence_resolve(id, eval_admitted_rule_forms(), &occurrence))
                        return false;
                    Atom *test = admission->stream ? NULL : he_return_payload(occurrence.rhs);
                    if (test) {
                        if (space_head_declares_type(admission->space, head) ||
                            he_equation_introduces_variables(occurrence.lhs, test) ||
                            !he_return_controls_valid(admission))
                            return false;
                        occurrence.rhs = test;
                    }
                    if (!he_binding_order_holds(admission, occurrence.lhs, occurrence.rhs) ||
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
                    if (!admission->typed_operations_compute &&
                        he_typed_operation_computes(occurrence.rhs))
                        admission->typed_operations_compute = true;
                    he_raw_flow_body(admission->space, occurrence.rhs, true,
                                     &admission->raw_flow);
                }
            }
        }
        if (term == source)
            body_frontier = admission->length;
        if (head == g_builtin_syms.let && term->kind == ATOM_EXPR && term->expr.len == 4u) {
            /* The worklist is a stack. Judge the producer before reading
             * the continuation against a program it may replace. */
            if (!he_execution_push(admission, term->expr.elems[3]) ||
                !he_execution_binding_source(admission, term->expr.elems[1], term->expr.elems[2]))
                return false;
            continue;
        }
        CettaExprIndex first = head == g_builtin_syms.let ? 2u :
            head == SYMBOL_ID_NONE ? 0u : 1u;
        for (CettaExprIndex index = first; expression && index < term->expr.len; index++) {
            if (!he_execution_push(admission, term->expr.elems[index]))
                return false;
        }
    }
    /* A query reached before the comparison, or via a program-only
     * summary, has no evidence about the freshness of its rows. */
    if (admission->truth_case && (admission->queries & HE_QUERY_LOCAL))
        return false;
    /* Check demanded call results only after the closure and the query
     * readers qualify. A refused operation needs no return analysis. */
    for (size_t i = 0u; i < admission->case_count; ++i) {
        const HeCaseDemand *demand = &admission->cases[i];
        if (!he_case_row_key(admission->space, demand->pattern, demand->key))
            return false;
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
    /* Separate argument tags (fit in uint8_t), never joined as return
     * markings. These distinguish marked literal tuples, recursively inert
     * projections, inert grounded scalars, and unmarked literal lists. */
    HE_ARGUMENT_LITERAL_TUPLE = 128u,
    HE_ARGUMENT_INERT_TREE = 129u,
    HE_ARGUMENT_LITERAL_FIELD = 130u,
    HE_ARGUMENT_LITERAL_VIEW = 131u,
    /* The empty tuple carries no evaluation mark. A row of inert grounded
     * fields can be returned with the marks its producer actually gave it. */
    HE_RETURN_UNIT_TUPLE = 256u,
    HE_RETURN_LITERAL_ROW = 512u,
} HeReturnProvenance;

#define HE_RETURN_MARKINGS \
    (HE_RETURN_COMPLETED | HE_RETURN_RAW | HE_RETURN_COLLECTED | \
     HE_RETURN_STUCK | HE_RETURN_LITERAL_ROW)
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
    /* An argument-only tag, separate from the marks on this binding. */
    uint8_t structure;
    bool comparison; /* fresh slot initialized by a comparison */
} HeReturnVariable;

typedef struct {
    HeReturnVariable *items;
    size_t length, capacity;
    CettaVarIndex index;
    bool has_shadow;
} HeReturnEnvironment;

static void he_return_env_free(HeReturnEnvironment *env) {
    free(env->items);
    cetta_var_index_free(&env->index);
    *env = (HeReturnEnvironment){0};
}

typedef struct HeReturnAssumption {
    struct HeReturnAssumption *parent;
    SymbolId head;
    CettaExprLen arity;
    const HeReturnProvenance *arguments;
    /* The functions the call names (cetta_prepared_pure_function_arguments),
     * NULL for none. */
    const PpnSymbols *functions;
    HeReturnProvenance expected;
    /* When a call the reading met last took its answers from this one, on
     * the analysis's clock; 0 for never. */
    size_t consulted;
    /* The call's reading began with half of each limit left at least. */
    bool roomy;
} HeReturnAssumption;

/* A call whose reading is done, by its head, the classes of its arguments
 * and the functions it names.  `needs` is the innermost assumption the
 * reading took answers from, NULL for none: what was read holds as long as
 * that one stands. */
typedef struct {
    SymbolId head;
    CettaExprLen arity;
    /* The place of its classes; behind them, if it is `named`, the symbols
     * of its functions, as many again. */
    size_t arguments;
    bool named;
    HeReturnProvenance result;
    HeReturnAssumption *needs;
    size_t next;
} HeReturnReading;

#define HE_RETURN_READING_CHAINS 64u

/* The readings, newest last, with the classes of all their arguments.  A
 * chain links those of one hash, newest first; its members are counted from
 * 1, and 0 ends it. */
typedef struct {
    HeReturnReading *items;
    size_t length, capacity;
    HeReturnProvenance *arguments;
    size_t argument_length, argument_capacity;
    size_t chains[HE_RETURN_READING_CHAINS];
} HeReturnReadings;

#define HE_RETURN_MAX_STEPS 32768u
#define HE_RETURN_MAX_DEPTH 2048u

typedef struct {
    Space *space;
    size_t steps;
    /* The function whose reading used up a limit, SYMBOL_ID_NONE for none. */
    SymbolId too_large;
    HeReturnAssumption *assumptions;
    /* Calls already read, and the clock that tells which assumptions a
     * reading has consulted. */
    HeReturnReadings readings;
    size_t clock;
    /* Optional footprint of a caller's finite-return proof. */
    SpaceTheoryReads *reads;
    /* The consumer declines a call no equation matches (the prepared
     * machine), so its answers come from equations only. */
    bool declines_unmatched;
    /* The consumer's finish marks an answer at its root alone (the prepared
     * machine's), so a call HE answers as itself is STUCK, not unknown. */
    bool marks_roots;
    /* The consumer is the prepared machine, which expands a macro call,
     * runs HE's minimal instructions where it compiles them, puts the
     * functions a call or a let names in the place of their variables, and
     * builds an application whose head a run binds as data where that
     * head's value is data: such forms are read as it compiles them
     * (he_return_macro).  `syntax` holds expansions and folds;
     * `metavariables` are the variables of the expansions in scope, which a
     * fold may bind until a value binds them. */
    bool prepared;
    bool projects_inputs;
    bool literal_rows;
    bool syntax_ready;
    Arena syntax;
    VarId *metavariables;
    size_t metavariable_len, metavariable_cap;
    uint32_t expansion_depth;
} HeReturnAnalysis;

static size_t he_return_reading_chain(SymbolId head, CettaExprLen arity) {
    return (size_t)((((uint64_t)head << 3) + arity) *
                    UINT64_C(0x9E3779B97F4A7C15) >> 58u);
}

static size_t he_return_reading_width(CettaExprLen arity, bool named) {
    return (size_t)arity * (named ? 2u : 1u);
}

static const HeReturnReading *he_return_reading_find(
    const HeReturnReadings *readings, SymbolId head,
    const HeReturnProvenance *arguments, const PpnSymbols *functions,
    CettaExprLen arity) {
    for (size_t at = readings->chains[he_return_reading_chain(head, arity)];
         at; at = readings->items[at - 1u].next) {
        const HeReturnReading *reading = &readings->items[at - 1u];
        if (reading->head != head || reading->arity != arity ||
            reading->named != (functions != NULL))
            continue;
        const HeReturnProvenance *read = readings->arguments + reading->arguments;
        bool same = true;
        for (CettaExprIndex i = 0u; same && i < arity; i++)
            same = read[i] == arguments[i] &&
                (!functions || (uint32_t)read[arity + i] == functions->id[i]);
        if (same)
            return reading;
    }
    return NULL;
}

/* Without room the call is read again where it is met next. */
static void he_return_reading_keep(HeReturnReadings *readings, SymbolId head,
    const HeReturnProvenance *arguments, const PpnSymbols *functions,
    CettaExprLen arity, HeReturnProvenance result, HeReturnAssumption *needs) {
    size_t wanted = readings->argument_length +
        he_return_reading_width(arity, functions != NULL);
    if (wanted < readings->argument_length)
        return;
    if (wanted > readings->argument_capacity) {
        size_t capacity = wanted < 32u ? 64u : wanted * 2u;
        if (capacity < wanted || capacity > SIZE_MAX / sizeof(*arguments))
            return;
        void *grown = cetta_fallible_realloc(readings->arguments,
                                             capacity * sizeof(*arguments));
        if (!grown)
            return;
        readings->arguments = grown;
        readings->argument_capacity = capacity;
    }
    if (readings->length == readings->capacity) {
        size_t capacity = readings->capacity ? readings->capacity * 2u : 16u;
        if (capacity < readings->capacity ||
            capacity > SIZE_MAX / sizeof(*readings->items))
            return;
        void *grown = cetta_fallible_realloc(readings->items,
                                             capacity * sizeof(*readings->items));
        if (!grown)
            return;
        readings->items = grown;
        readings->capacity = capacity;
    }
    HeReturnProvenance *kept = readings->arguments + readings->argument_length;
    for (CettaExprIndex i = 0u; i < arity; i++) {
        kept[i] = arguments[i];
        if (functions)
            kept[arity + i] = (HeReturnProvenance)functions->id[i];
    }
    size_t *chain = &readings->chains[he_return_reading_chain(head, arity)];
    readings->items[readings->length] = (HeReturnReading){
        .head = head, .arity = arity, .arguments = readings->argument_length,
        .named = functions != NULL, .result = result, .needs = needs,
        .next = *chain};
    *chain = ++readings->length;
    readings->argument_length = wanted;
}

/* ASSUMPTION's trial is over: of the readings made since then, FIRST on,
 * those that took answers from it are dropped. */
static void he_return_readings_end(HeReturnReadings *readings, size_t first,
                                   const HeReturnAssumption *assumption) {
    if (readings->length == first)
        return;
    size_t end = readings->length;
    for (size_t at = end; at > first; at--) {
        const HeReturnReading *reading = &readings->items[at - 1u];
        readings->chains[he_return_reading_chain(reading->head,
                                                 reading->arity)] = reading->next;
    }
    readings->length = first;
    readings->argument_length = readings->items[first].arguments;
    for (size_t at = first; at < end; at++) {
        HeReturnReading reading = readings->items[at];
        if (reading.needs == assumption)
            continue;
        size_t width = he_return_reading_width(reading.arity, reading.named);
        if (width)
            memmove(readings->arguments + readings->argument_length,
                    readings->arguments + reading.arguments,
                    width * sizeof(*readings->arguments));
        reading.arguments = readings->argument_length;
        readings->argument_length += width;
        size_t *chain = &readings->chains[he_return_reading_chain(
            reading.head, reading.arity)];
        reading.next = *chain;
        readings->items[readings->length] = reading;
        *chain = ++readings->length;
    }
}

/* A reading that meets a limit ends as a whole: what it could not decide is
 * then never taken for something it has decided.  The outermost call is too
 * large if it used up half of the limit by itself; else the limit is due to
 * what was read before it. */
static bool he_return_within_limits(HeReturnAnalysis *analysis, uint32_t depth) {
    if (depth < HE_RETURN_MAX_DEPTH && analysis->steps < HE_RETURN_MAX_STEPS) {
        analysis->steps++;
        return true;
    }
    if (analysis->steps <= HE_RETURN_MAX_STEPS) {
        analysis->steps = HE_RETURN_MAX_STEPS + 1u;
        const HeReturnAssumption *call = analysis->assumptions;
        while (call && call->parent)
            call = call->parent;
        if (call && call->roomy)
            analysis->too_large = call->head;
    }
    return false;
}

static void he_return_analysis_free(HeReturnAnalysis *analysis) {
    free(analysis->readings.items);
    free(analysis->readings.arguments);
    analysis->readings = (HeReturnReadings){0};
    if (analysis->syntax_ready)
        arena_free(&analysis->syntax);
    analysis->syntax_ready = false;
    free(analysis->metavariables);
    analysis->metavariables = NULL;
    analysis->metavariable_len = analysis->metavariable_cap = 0u;
}

static inline bool he_return_is_scalar_arg(HeReturnProvenance value) {
    return value == HE_RETURN_SCALAR || value == HE_ARGUMENT_LITERAL_FIELD;
}

static inline bool he_return_is_scalar_value(HeReturnProvenance value) {
    return value != HE_RETURN_NONE &&
        (value & ~(unsigned)(HE_RETURN_SCALAR | HE_RETURN_UNIT_TUPLE)) == 0u;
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
    if (!env->has_shadow && env->length > CETTA_VAR_INDEX_SCAN &&
        env->index.slots) {
        size_t pos = cetta_var_index_find_records(
            &env->index, env->items, sizeof(*env->items), env->length,
            variable);
        return pos == SIZE_MAX ? HE_RETURN_VARIABLE : env->items[pos].value;
    }
    for (size_t i = env->length; i; i--)
        if (var_id_eq(env->items[i - 1u].variable, variable))
            return env->items[i - 1u].value;
    return HE_RETURN_VARIABLE;
}

typedef struct {
    HeReturnEnvironment *env;
    HeReturnProvenance value;
} HeReturnPart;

static bool he_return_part_refused(const Atom *atom, void *part);

static bool he_returns_literal_row(HeReturnProvenance value) {
    return (value & HE_RETURN_LITERAL_ROW) != 0u &&
        !(value & ~(unsigned)(HE_RETURN_LITERAL_ROW | HE_RETURN_UNIT_TUPLE));
}

static bool he_return_bind(HeReturnEnvironment *env, const Atom *pattern,
                            HeReturnProvenance value) {
    if (!pattern) return false;
    uint8_t structure = 0u;
    if (value == HE_ARGUMENT_LITERAL_FIELD) {
        structure = (uint8_t)value;
        value = HE_RETURN_SCALAR;
    } else if (value == HE_ARGUMENT_LITERAL_VIEW ||
               he_returns_literal_row(value)) {
        structure = HE_ARGUMENT_LITERAL_VIEW;
        value = HE_RETURN_COLLECTED;
    } else if (value == HE_RETURN_UNIT_TUPLE) {
        structure = HE_ARGUMENT_LITERAL_TUPLE;
        value = HE_RETURN_VALUE;
    } else if (value == HE_ARGUMENT_LITERAL_TUPLE || value == HE_ARGUMENT_INERT_TREE) {
        structure = (uint8_t)value;
        value = HE_RETURN_VALUE;
    }
    if (pattern->kind == ATOM_VAR) {
        bool found_prev = false;
        if (!env->has_shadow && env->length > CETTA_VAR_INDEX_SCAN &&
            env->index.slots) {
            size_t pos = cetta_var_index_find_records(
                &env->index, env->items, sizeof(*env->items), env->length,
                pattern->var_id);
            if (pos != SIZE_MAX) {
                value = he_return_join(value, env->items[pos].value);
                structure = 0u;
                found_prev = true;
            }
        } else {
            for (size_t i = env->length; i; i--)
                if (var_id_eq(env->items[i - 1u].variable, pattern->var_id)) {
                    value = he_return_join(value, env->items[i - 1u].value);
                    structure = 0u;
                    found_prev = true;
                }
        }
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
        env->items[env->length++] = (HeReturnVariable){
            .variable = pattern->var_id, .value = value, .structure = structure};
        if (found_prev) {
            env->has_shadow = true;
            cetta_var_index_free(&env->index);
        } else if (!env->has_shadow &&
                   !cetta_var_index_note_records(
                       &env->index, env->items, sizeof(*env->items),
                       env->length)) {
            cetta_var_index_free(&env->index);
        }
    } else if (pattern->kind == ATOM_EXPR) {
        /* A field of a value, or an item of a collected tuple, is a value,
         * and so are its fields: every variable below has the same marks. */
        HeReturnPart part = {env,
            (value & (HE_RETURN_COMPLETED | HE_RETURN_COLLECTED)) &&
            !(value & (HE_RETURN_RAW | HE_RETURN_VARIABLE | HE_RETURN_UNKNOWN))
            ? HE_RETURN_VALUE : HE_RETURN_UNKNOWN};
        return !atom_shared_any(pattern, he_return_part_refused,
                                atom_is_closed, &part);
    }
    return true;
}

static bool he_return_part_refused(const Atom *atom, void *context) {
    const HeReturnPart *part = context;
    return atom->kind == ATOM_VAR &&
        !he_return_bind(part->env, atom, part->value);
}

/* Whether an equation's PARAMETER matches no argument of these marks: a
 * symbol or a grounded value has no fields, so an expression with fields
 * meets it nowhere.  Under he-dtt a space, a grounded value, is matched by
 * its atoms (match_space_custom). */
static bool he_return_never_matches(const Atom *parameter,
                                    HeReturnProvenance value) {
    return (value == HE_RETURN_SCALAR || value == HE_ARGUMENT_LITERAL_FIELD) &&
        parameter->kind == ATOM_EXPR &&
        parameter->expr.len != 0u && !eval_he_dtt_active();
}

/* Every variable of a match pattern names part of an atom the match reads.
 * The machines decline an atom part HE would evaluate further (their
 * value_reducible readers), so a part they bind is inert: evaluated, it is
 * itself, a value. */
static bool he_return_bind_atom(HeReturnEnvironment *env, const Atom *pattern) {
    return he_return_bind(env, pattern, HE_RETURN_VALUE);
}

/* numeric-eq is a test where the dialect defines it (he, not he-compat or
 * PeTTa, which keep it data, as prepared calls and grounded dispatch do)
 * and no equation of the program redefines it: its value is a truth value. */
static bool he_return_numeric_test(Space *space, SymbolId head) {
    return head == g_builtin_syms.numeric_eq &&
        eval_current_language_id() == CETTA_LANGUAGE_HE &&
        !active_profile_uses_rust_he_compat_semantics() &&
        !eval_space_has_equations(space, head) &&
        !space_head_declares_type(space, head);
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
    arena_init_detached(&scratch);
    arena_set_hashcons(&scratch, NULL);
    Atom **types = NULL;
    uint32_t count = eval_get_atom_types_profiled_transient(
        analysis->space, &scratch, call->expr.elems[0], &types);
    bool as_is = count > 0u && !he_dtt_types_unfinished();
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
    if (!syntax || depth >= HE_EXECUTION_WALK_MAX_DEPTH)
        return false;
    if (syntax->kind == ATOM_VAR)
        return he_return_is_scalar_value(he_return_variable(env, syntax->var_id));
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
        analysis->space, atom_symbol_current_id(call->expr.elems[0]));
    if (!equation || equation->kind != ATOM_EXPR || equation->expr.len != 3u ||
        !atom_is_symbol_id(equation->expr.elems[2],
                           g_builtin_syms.not_reducible))
        return false;
    *result = HE_RETURN_STUCK;
    for (CettaExprIndex i = 0u; i + 1u < call->expr.len; i++) {
        const Atom *field = call->expr.elems[i + 1u];
        bool unmarked = arguments[i] == HE_MACRO_ARGUMENT_EVALUATED
            ? he_return_is_scalar_value(
                  he_return_body(analysis, field, env, depth + 1u))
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
                                CettaExprLen length, bool has_equations) {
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
    if (!env->has_shadow && env->length > CETTA_VAR_INDEX_SCAN &&
        env->index.slots) {
        size_t pos = cetta_var_index_find_records(
            &env->index, env->items, sizeof(*env->items), env->length,
            variable);
        return pos == SIZE_MAX ? NULL : &env->items[pos];
    }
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
    if (!atom || depth >= HE_EXECUTION_WALK_MAX_DEPTH)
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
    if (!left || !right || depth > HE_EXECUTION_WALK_MAX_DEPTH ||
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
    if (depth >= HE_EXECUTION_WALK_MAX_DEPTH)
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
    if (!pattern || !operand || depth >= HE_EXECUTION_WALK_MAX_DEPTH)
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

/* A projected tail has a fresh, unmarked root. If every possible
 * head is an inert literal, evaluating that tail as an argument can
 * only complete the same tuple. Keep its actual marks for all other
 * observations. Never grant this fact to a tuple headed by a symbol. */
static bool he_literal_tuple_argument(Space *space, const Atom *value) {
    if (value->kind != ATOM_EXPR)
        return false;
    for (CettaExprIndex i = 0u; i < value->expr.len; ++i)
        if (!he_execution_literal_head(value->expr.elems[i]))
            return false;
    return !space_equations_may_match_unnamed_head(space);
}

/* LiteralArgumentEntry.packet. An unmarked tuple is source. Under
 * undefined demand we can complete it here only when every field is
 * an inert scalar and no visible equation can call its head. Typed and
 * dependent demands retain the ordinary argument continuation. */
static Atom *he_complete_literal_entry(Space *space, Arena *arena, Atom *call) {
    if (!call || call->kind != ATOM_EXPR || call->expr.len < 2u || call->expr.len > 65u)
        return NULL;
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *ref = getenv("CETTA_HE_LITERAL_ENTRY_REFERENCE");
        enabled = !ref || !*ref || strcmp(ref, "0") == 0;
    }
    SymbolId head = atom_head_symbol_id(call);
    if (!enabled || head == SYMBOL_ID_NONE ||
        !cetta_call_untyped(space, CETTA_LANGUAGE_HE, head, call->expr.len - 1u) ||
        !space_type_atoms_type_no_expression_of(space, head))
        return NULL;

    bool tuple = false;
    for (CettaExprIndex i = 1u; i < call->expr.len; ++i) {
        Atom *arg = call->expr.elems[i];
        if (he_execution_literal_head(arg))
            continue;
        if (!arg || !he_literal_tuple_argument(space, arg))
            return NULL;
        tuple = true;
    }
    if (!tuple)
        return NULL;
    /* Use the same entry arity bound as the prepared call. Mark copies
     * only after every check succeeds. A decline leaves the source intact. */
    Atom *parts[65] = {call->expr.elems[0]};
    for (CettaExprIndex i = 1u; i < call->expr.len; ++i) {
        parts[i] = atom_he_evaluated_copy(arena, call->expr.elems[i]);
        if (!parts[i])
            return NULL;
    }
    return atom_expr(arena, parts, call->expr.len);
}

/* A value at insertion can have a tail which runs as code. Require every
 * possible suffix head to be inert, including the head of a nested field.
 * The bound covers the whole graph. Sharing never multiplies inspection. */
static bool he_projection_refused(const Atom *a, void *context) {
    Space *space = context;
    if (a->kind == ATOM_SYMBOL)
        return symbol_id_is_builtin_for(atom_symbol_current_id(a), eval_current_language_id()) ||
            (eval_native_weight_head(atom_symbol_current_id(a)) && native_control_profile_active()) ||
            is_grounded_op(atom_symbol_current_id(a)) || space_head_declares_type(space, atom_symbol_current_id(a)) ||
            !space_type_atoms_type_no_expression_of(space, atom_symbol_current_id(a)) ||
            eval_space_has_equations(space, atom_symbol_current_id(a));
    if (a->kind == ATOM_GROUNDED)
        return !he_execution_literal_head(a);
    return a->kind != ATOM_EXPR || atom_is_list_form(a);
}

static bool he_inert_projection(Space *space, const Atom *value) {
    if (!value || atom_has_vars(value) || atom_has_registry_refs(value) ||
        atom_has_thread_local_resource(value) || atom_term_graph_built())
        return false;
    bool complete = false;
    return !atom_graph_any_checked(value, he_projection_refused, NULL,
        space, 4096u, &complete) && complete;
}

static HeReturnProvenance he_entry_shape(HeReturnAnalysis *analysis, const Atom *value) {
    if (he_literal_tuple_argument(analysis->space, value)) return HE_ARGUMENT_LITERAL_TUPLE;
    if (analysis->projects_inputs) {
        if (he_inert_projection(analysis->space, value)) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_PROJECTION_TREE);
            return HE_ARGUMENT_INERT_TREE;
        }
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_PROJECTION_REFUSED);
    }
    return HE_RETURN_NONE;
}

static HeReturnProvenance he_projection_slot(const HeReturnEnvironment *env,
                                            const Atom *operand) {
    const HeReturnVariable *slot = operand->kind == ATOM_VAR && !atom_is_he_evaluated(operand)
        ? he_return_lookup(env, operand->var_id) : NULL;
    return slot ? (HeReturnProvenance)slot->structure : HE_RETURN_NONE;
}

/* LiteralList.construct and LiteralList.project. Every field must be
 * inert even when it becomes the first field of a new expression. */
static bool he_literal_cons(HeReturnAnalysis *analysis, const HeReturnEnvironment *env,
                            const Atom *call) {
    if (!analysis->literal_rows || call->kind != ATOM_EXPR || call->expr.len != 3u ||
        atom_head_symbol_id(call) != g_builtin_syms.cons_atom ||
        !cetta_prepared_pure_intrinsic_scope_supported(g_builtin_syms.cons_atom, 2u) ||
        eval_space_has_equations(analysis->space, g_builtin_syms.cons_atom) ||
        !space_type_atoms_type_no_expression_of(analysis->space, g_builtin_syms.cons_atom))
        return false;
    const Atom *first = call->expr.elems[1], *tail = call->expr.elems[2];
    HeReturnProvenance rest = he_projection_slot(env, tail);
    if ((!he_execution_literal_head(first) &&
         he_projection_slot(env, first) != HE_ARGUMENT_LITERAL_FIELD) ||
        (rest != HE_ARGUMENT_LITERAL_TUPLE && rest != HE_ARGUMENT_LITERAL_VIEW &&
         !he_literal_tuple_argument(analysis->space, tail)))
        return false;
    HeMacroArgument modes[HE_MACRO_MAX_ARITY];
    bool raw = false;
    return he_macro_signature(analysis->space, (Atom *)call, modes, &raw) &&
        raw && !he_dtt_types_unfinished();
}

/* An evaluated literal tuple can keep its own marks across an untyped
 * call. A view needs completion if it is inspected as code. A value
 * returned under a declared range must obey the original range checks. */
static HeReturnProvenance he_literal_operand(HeReturnAnalysis *analysis,
        const HeReturnEnvironment *env, const Atom *arg, HeReturnProvenance value) {
    if (value == HE_RETURN_UNIT_TUPLE) return HE_ARGUMENT_LITERAL_TUPLE;
    if (he_returns_literal_row(value)) return HE_ARGUMENT_LITERAL_VIEW;
    if (value == HE_RETURN_SCALAR) {
        if (he_execution_literal_head(arg)) return HE_ARGUMENT_LITERAL_FIELD;
        SymbolId op = atom_head_symbol_id(arg);
        if (op && arg->kind == ATOM_EXPR &&
            he_return_primitive(analysis->space, op, arg->expr.len,
                                eval_space_has_equations(analysis->space, op)))
            return HE_ARGUMENT_LITERAL_FIELD;
    }
    if (value == HE_RETURN_COMPLETED && arg->kind == ATOM_EXPR && arg->expr.len &&
        he_projection_slot(env, arg->expr.elems[0]) == HE_ARGUMENT_LITERAL_FIELD) {
        for (CettaExprIndex i = 1u; i < arg->expr.len; ++i) {
            const Atom *field = arg->expr.elems[i];
            if (!he_execution_literal_head(field) &&
                he_projection_slot(env, field) != HE_ARGUMENT_LITERAL_FIELD)
                return value;
        }
        return HE_ARGUMENT_LITERAL_TUPLE;
    }
    return value;
}

/* A held argument can be read by the prepared strict intrinsic only if
 * the two readings agree. Its result has a fresh root. An uninspected
 * binding needs no assertion about the marks inside it. */
static bool he_read_structural_binding(HeReturnAnalysis *analysis,
    HeReturnEnvironment *env, const Atom *pattern, const Atom *producer) {
    if (!analysis->prepared || producer->kind != ATOM_EXPR ||
        atom_is_he_evaluated(producer))
        return false;
    SymbolId head = atom_head_symbol_id(producer);
    bool split = head == g_builtin_syms.decons_atom && producer->expr.len == 2u;
    if ((!split && !(head == g_builtin_syms.cons_atom && producer->expr.len == 3u)) ||
        !cetta_prepared_pure_intrinsic_scope_supported(head, producer->expr.len - 1u) ||
        eval_space_has_equations(analysis->space, head))
        return false;
    if (pattern->kind == ATOM_VAR) {
        if (he_return_lookup(env, pattern->var_id) ||
            !cetta_prepared_pure_he_structural_enabled() ||
            !space_type_atoms_type_no_expression_of(analysis->space, head) ||
            space_equations_may_match_unnamed_head(analysis->space))
            return false;
        for (CettaExprIndex i = 1u; i < producer->expr.len; ++i) {
            const Atom *arg = producer->expr.elems[i];
            if (arg->kind == ATOM_VAR) {
                if (!he_return_lookup(env, arg->var_id)) return false;
            } else if (!he_inert_projection(analysis->space, arg)) return false;
        }
        HeMacroArgument modes[HE_MACRO_MAX_ARITY];
        bool raw = false;
        if (!he_macro_signature(analysis->space, (Atom *)producer, modes, &raw) ||
            !raw || he_dtt_types_unfinished())
            return false;
        return he_return_bind(env, pattern, HE_RETURN_UNKNOWN);
    }
    if (!split || pattern->kind != ATOM_EXPR || pattern->expr.len != 2u)
        return false;
    const Atom *first = pattern->expr.elems[0], *rest = pattern->expr.elems[1];
    if (first->kind != ATOM_VAR || rest->kind != ATOM_VAR ||
        var_id_eq(first->var_id, rest->var_id) || he_return_lookup(env, first->var_id) ||
        he_return_lookup(env, rest->var_id))
        return false;
    HeReturnProvenance shape = he_projection_slot(env, producer->expr.elems[1]);
    if (shape == HE_RETURN_NONE || shape == HE_ARGUMENT_LITERAL_FIELD)
        return false;
    if (shape == HE_ARGUMENT_INERT_TREE || shape == HE_ARGUMENT_LITERAL_VIEW) {
        HeMacroArgument modes[HE_MACRO_MAX_ARITY];
        bool raw = false;
        if (!he_macro_signature(analysis->space, (Atom *)producer, modes, &raw) ||
            modes[0] != HE_MACRO_ARGUMENT_EXPRESSION_VALUE || !raw ||
            he_dtt_types_unfinished())
            return false;
    }
    /* StructuralRead.resume. Mark the new tail as collected until a
     * consumer independently admits re-evaluating it as a value. */
    HeReturnProvenance element = shape == HE_ARGUMENT_INERT_TREE
        ? HE_ARGUMENT_INERT_TREE
        : analysis->literal_rows ? HE_ARGUMENT_LITERAL_FIELD : HE_RETURN_SCALAR;
    if (!he_return_bind(env, first, element) || !he_return_bind(env, rest, HE_RETURN_COLLECTED))
        return false;
    env->items[env->length - 1u].structure = (uint8_t)(
        analysis->literal_rows && shape != HE_ARGUMENT_INERT_TREE
            ? HE_ARGUMENT_LITERAL_VIEW : shape);
    return true;
}

/* One evaluation step of a primitive over scalars written as atoms (a
 * literal, or a variable that holds a scalar): HE executes it once, and its
 * value is the scalar it computes. */
static bool he_return_grounded_step(HeReturnAnalysis *analysis,
                                    const Atom *call,
                                    const HeReturnEnvironment *env) {
    SymbolId head = atom_head_symbol_id(call);
    if (head == SYMBOL_ID_NONE ||
        !he_return_primitive(analysis->space, head, call->expr.len,
                             eval_space_has_equations(analysis->space, head)))
        return false;
    for (CettaExprIndex i = 1u; i < call->expr.len; i++) {
        const Atom *operand = call->expr.elems[i];
        if (operand->kind == ATOM_EXPR ||
            (operand->kind == ATOM_VAR &&
             !he_return_is_scalar_value(he_return_variable(env, operand->var_id))))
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
        space_query_effect_for_head(analysis->space, head, eval_admitted_rule_forms(), &defined) !=
            CETTA_GSLT_QUERY_EFFECT_PURE ||
        !defined)
        return HE_MINIMAL_FOLD_DYNAMIC;
    SpaceEquationCursor cursor;
    if (!space_equation_cursor_init(analysis->space, head, &cursor))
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
    if (!value || depth >= HE_EXECUTION_WALK_MAX_DEPTH)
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
    if (!body || !he_return_within_limits(analysis, depth))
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
                       symbol_id_is_builtin_for(call_head, eval_current_language_id()) ||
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
    SymbolId head = atom_symbol_current_id(call->expr.elems[0]);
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

/* An application whose head a run binds, no call naming the function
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
    if (!he_return_is_scalar_value(he_return_variable(env, body->expr.elems[0]->var_id)) ||
        space_equations_may_match_unnamed_head(analysis->space))
        return HE_RETURN_UNKNOWN;
    for (CettaExprIndex i = 1u; i < body->expr.len; i++) {
        HeReturnProvenance field =
            he_return_body(analysis, body->expr.elems[i], env, depth + 1u);
        if (field == HE_RETURN_NONE ||
            (field & ~(unsigned)(HE_RETURN_VALUE | HE_RETURN_UNIT_TUPLE)))
            return HE_RETURN_UNKNOWN;
    }
    return HE_RETURN_COMPLETED;
}

static bool he_return_same_functions(const PpnSymbols *left,
                                     const PpnSymbols *right) {
    return left && right ? ppn_symbols_agree(left, right) : left == right;
}

static HeReturnProvenance he_return_call_read(HeReturnAnalysis *analysis,
    SymbolId head, const HeReturnProvenance *arguments,
    const PpnSymbols *functions, CettaExprLen arity, uint32_t depth);

/* Check a finite-return invariant for a recursive call family. Recursive
 * uses assume one candidate, while every equation must preserve it. No
 * assumption authorizes a mixed raw/completed return.  FUNCTIONS are those
 * the call names, NULL for none: each equation is then read as the prepared
 * machine compiles it for them (cetta_prepared_pure_equation_instance).
 * A call is read once, however many paths lead to it. */
static HeReturnProvenance he_return_call(HeReturnAnalysis *analysis, SymbolId head,
    const HeReturnProvenance *arguments, const PpnSymbols *functions,
    CettaExprLen arity, uint32_t depth) {
    for (HeReturnAssumption *at = analysis->assumptions; at; at = at->parent) {
        if (at->head != head || at->arity != arity) continue;
        bool same = he_return_same_functions(at->functions, functions);
        for (CettaExprIndex i = 0u; same && i < arity; i++)
            same = at->arguments[i] == arguments[i];
        if (same) {
            at->consulted = ++analysis->clock;
            return at->expected;
        }
    }
    const HeReturnReading *known = he_return_reading_find(
        &analysis->readings, head, arguments, functions, arity);
    if (known) {
        if (known->needs)
            known->needs->consulted = ++analysis->clock;
        return known->result;
    }
    size_t began = ++analysis->clock;
    HeReturnProvenance result = he_return_call_read(
        analysis, head, arguments, functions, arity, depth);
    HeReturnAssumption *needs = analysis->assumptions;
    while (needs && needs->consulted < began)
        needs = needs->parent;
    he_return_reading_keep(&analysis->readings, head, arguments, functions,
                           arity, result, needs);
    return result;
}

static HeReturnProvenance he_return_call_read(HeReturnAnalysis *analysis,
    SymbolId head, const HeReturnProvenance *arguments,
    const PpnSymbols *functions, CettaExprLen arity, uint32_t depth) {
    if (analysis->reads) {
        space_theory_reads_note(analysis->reads, head);
        /* A dependent range can consult other declarations and metatypes. */
        if (space_head_declares_type(analysis->space, head))
            analysis->reads->broad = true;
    }
    /* A declared range can make an authored RHS data (not interpreted code).
     * That caller-demand boundary retains its canonical source owner, except
     * for a value-class signature (Number, String, Bool, %Undefined%), whose
     * RHS is code as an untyped head's.  HE evaluates its answer again at a
     * class range: a value of that class answers itself, and any other
     * answer is HE's type error, which takes no further evaluation.  So such
     * a head's answers are scalars where its bodies' are. */
    bool checks_range = false;
    bool structural_range = false;
    bool declared = space_head_declares_type(analysis->space, head);
    if (declared && !analysis->prepared && eval_he_dtt_active())
        return HE_RETURN_UNKNOWN;
    if (declared && !cetta_prepared_pure_value_signature(analysis->space, head, arity,
                                             &checks_range,
                                             &structural_range)) {
        /* A range written as one parameter's type variable: HE evaluates the
         * answer again at that argument's type.  On a scalar argument, where
         * no symbol is declared at a metatype's name, that type is a class,
         * a symbol's declared type or %Undefined%, none of which leaves the
         * answer as data, so the answers are scalars where the bodies' are,
         * as at a class range. */
        CettaExprLen parameter = 0u;
        if (!cetta_prepared_pure_parameter_range(analysis->space, head, arity,
                                                 &parameter) ||
            parameter >= arity || !he_return_is_scalar_arg(arguments[parameter]) ||
            !space_scalar_types_name_no_metatype(analysis->space))
            return HE_RETURN_UNKNOWN;
        checks_range = true;
    }
    const HeReturnProvenance candidates[] = {
        HE_RETURN_SCALAR,
        HE_RETURN_LITERAL_ROW | HE_RETURN_UNIT_TUPLE,
        HE_RETURN_SCALAR | HE_RETURN_UNIT_TUPLE,
        HE_RETURN_SCALAR | HE_RETURN_UNIT_TUPLE | HE_RETURN_COMPLETED,
        HE_RETURN_SCALAR | HE_RETURN_UNIT_TUPLE | HE_RETURN_RAW,
        HE_RETURN_SCALAR | HE_RETURN_UNIT_TUPLE | HE_RETURN_COLLECTED,
        HE_RETURN_SCALAR | HE_RETURN_UNIT_TUPLE | HE_RETURN_STUCK,
        HE_RETURN_SCALAR | HE_RETURN_UNIT_TUPLE | HE_RETURN_VARIABLE,
        HE_RETURN_SCALAR | HE_RETURN_UNIT_TUPLE | HE_RETURN_VARIABLE | HE_RETURN_COMPLETED,
        HE_RETURN_SCALAR | HE_RETURN_UNIT_TUPLE | HE_RETURN_VARIABLE | HE_RETURN_RAW,
        HE_RETURN_SCALAR | HE_RETURN_UNIT_TUPLE | HE_RETURN_VARIABLE | HE_RETURN_COLLECTED};
    for (size_t trial = 0u; trial < sizeof(candidates) / sizeof(candidates[0]); trial++) {
        if ((candidates[trial] & HE_RETURN_LITERAL_ROW) && !analysis->literal_rows)
            continue;
        if ((candidates[trial] & HE_RETURN_STUCK) && !analysis->marks_roots)
            continue;
        HeReturnAssumption assumption = {
            .parent = analysis->assumptions, .head = head, .arity = arity,
            .arguments = arguments, .functions = functions,
            .expected = candidates[trial],
            .roomy = analysis->steps <= HE_RETURN_MAX_STEPS / 2u &&
                depth <= HE_RETURN_MAX_DEPTH / 2u};
        size_t readings = analysis->readings.length;
        analysis->assumptions = &assumption;
        HeReturnProvenance result = HE_RETURN_NONE;
        bool total = false;
        SpaceEquationCursor cursor;
        if (!space_rule_cursor_init(
                analysis->space, head, eval_admitted_rule_forms(), &cursor)) {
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
            bool general = true, valid = true, applies = true;
            for (CettaExprIndex i = 0u; valid && applies && i < arity; i++) {
                const Atom *parameter = lhs->expr.elems[i + 1u];
                applies = !he_return_never_matches(parameter, arguments[i]);
                general &= parameter->kind == ATOM_VAR;
                for (CettaExprIndex j = 0u; general && j < i; j++)
                    general = !var_id_eq(parameter->var_id,
                                         lhs->expr.elems[j + 1u]->var_id);
                valid = he_return_bind(&env, parameter, arguments[i]);
            }
            if (!applies) {
                he_return_env_free(&env);
                continue;
            }
            total |= general;
            if (!analysis->prepared && !declared) {
                Atom *test = he_return_payload(occurrence.rhs);
                if (test) {
                    if (analysis->reads) {
                        space_theory_reads_note(analysis->reads, g_builtin_syms.function);
                        space_theory_reads_note(analysis->reads, g_builtin_syms.return_text);
                    }
                    occurrence.rhs = test;
                }
            }
            if (functions)
                occurrence.rhs = cetta_prepared_pure_equation_instance(
                    he_return_syntax_arena(analysis), lhs, occurrence.rhs,
                    functions);
            HeReturnProvenance branch = valid && occurrence.rhs
                ? he_return_rhs(analysis, occurrence.rhs, &env, depth + 1u)
                : HE_RETURN_UNKNOWN;
            he_return_env_free(&env);
            result = he_return_join(result, branch);
            if (result == HE_RETURN_UNKNOWN) break;
        }
        analysis->assumptions = assumption.parent;
        he_return_readings_end(&analysis->readings, readings, &assumption);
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
            (result & (HE_RETURN_RAW | HE_RETURN_COLLECTED | HE_RETURN_LITERAL_ROW |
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
                if ((candidates[later] & HE_RETURN_LITERAL_ROW) && !analysis->literal_rows)
                    continue;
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

/* The prepared intrinsic reads each operand as a truth value and
 * declines before delivering anything if one cannot be read. An
 * override or another argument policy needs the ordinary evaluator. */
static bool he_prepared_boolean_head(Space *space, SymbolId head, CettaExprLen length) {
    if (head == SYMBOL_ID_NONE || !length ||
        cetta_predicate_domain(head, length - 1u) != CETTA_PREDICATE_BOOLEAN)
        return false;
    CettaGsltPreparedPureIntrinsicInstruction instruction;
    if (!cetta_prepared_pure_intrinsic_program(head, length - 1u, &instruction) ||
        instruction != CETTA_GSLT_PREPARED_PURE_INTRINSIC_BOOLEAN_DISPATCH ||
        space_equations_may_match_known_head(space, head) ||
        space_declares_subtypes(space) ||
        !space_type_atoms_type_no_expression_of(space, head) ||
        space_type_atoms_only_declare(space, head))
        return false;
    Atom *const *types = NULL;
    if (space_session_grounded_symbol_types(head, &types) != 1u) return false;
    const Atom *type = types[0];
    if (!is_function_type(type) || type->expr.len != length + 1u) return false;
    SymbolId boolean = he_literal_type_ids()->boolean;
    for (CettaExprIndex i = 1u; i < type->expr.len; ++i)
        if (!atom_is_symbol_id(type->expr.elems[i], boolean)) return false;
    return true;
}

/* A word on one number whose value is a truth value, by the type that HE gives it, where
 * the program has no definition and no type of its own for it. */
static bool he_prepared_number_test(Space *space, SymbolId head, CettaExprLen length) {
    Atom *const *types = NULL;
    return length == 2u &&
        (head == g_builtin_syms.isnan_math || head == g_builtin_syms.isinf_math) &&
        !space_equations_may_match_known_head(space, head) && !space_declares_subtypes(space) &&
        space_type_atoms_type_no_expression_of(space, head) &&
        !space_type_atoms_only_declare(space, head) &&
        space_session_grounded_symbol_types(head, &types) == 1u && is_function_type(types[0]) &&
        types[0]->expr.len == 3u && he_execution_type_name(types[0]->expr.elems[1], "Number") &&
        he_execution_type_name(types[0]->expr.elems[2], "Bool");
}

/* Follow a delivered test through a unique linear definition. When
 * a helper hands back a parameter, resume at that operand in the
 * caller's environment. Keep the written scopes distinct even when
 * every helper uses the same variable spelling. */
static bool he_follows_comparison(Space *space, const Atom *key, size_t *steps,
                                  const HeReturnEnvironment *env) {
    enum { MAX_CALLS = 32 };
    struct Origin { const Atom *formals, *call; } path[MAX_CALLS];
    unsigned pending = 0u;
    /* ComparisonDelivery.follow. A cycle or incomplete lookup declines. */
    for (unsigned i = 0u; i < MAX_CALLS && ++*steps <= HE_RETURN_MAX_STEPS; ++i) {
        if (atom_is_he_evaluated(key)) return false;
        if (key->kind == ATOM_VAR) {
            if (!env) return false;
            if (!pending) {
                const HeReturnVariable *slot = he_return_lookup(env, key->var_id);
                return slot && slot->comparison;
            }
            struct Origin origin = path[--pending];
            if (!origin.formals) return false;
            CettaExprIndex j = 1u;
            while (j < origin.formals->expr.len &&
                   !var_id_eq(origin.formals->expr.elems[j]->var_id, key->var_id)) ++j;
            if (j == origin.formals->expr.len) return false;
            key = origin.call->expr.elems[j];
            continue;
        }
        if (key->kind == ATOM_GROUNDED) return env && key->ground.gkind == GV_BOOL;
        SymbolId head = atom_head_symbol_id(key);
        if (head == SYMBOL_ID_NONE) return false;
        if (he_execution_condition_head(head))
            return key->expr.len == 3u && !eval_space_has_equations(space, head);
        if (env && (he_prepared_boolean_head(space, head, key->expr.len) ||
                    he_prepared_number_test(space, head, key->expr.len)))
            return true;
        if (symbol_id_is_builtin_for(head, eval_current_language_id()) || is_grounded_op(head) ||
            !space_type_atoms_type_no_expression_of(space, head) ||
            (space_head_declares_type(space, head) &&
             !cetta_prepared_pure_he_predicate(space, head, key->expr.len - 1u)))
            return false;
        Atom *eq = space_single_linear_equation(space, head);
        if (!eq) return false;
        Atom *lhs = eq->expr.elems[1];
        if (lhs->kind != ATOM_EXPR || lhs->expr.len != key->expr.len)
            return false;
        for (CettaExprIndex j = 1u; j < lhs->expr.len; j++)
            if (lhs->expr.elems[j]->kind != ATOM_VAR)
                return false;
        struct Origin *origin = &path[pending++];
        *origin = (struct Origin){lhs, key};
        key = eq->expr.elems[2];
        /* A direct comparison can still be followed across a binder.
         * The binder may shadow a formal, so stop tracking its slots. */
        if (atom_head_symbol_id(key) == g_builtin_syms.function &&
            key->expr.len == 2u && !atom_is_he_evaluated(key)) {
            origin->formals = NULL;
            key = he_immediate_return(key);
            if (!key) return false;
        }
        while (++*steps <= HE_RETURN_MAX_STEPS && !atom_is_he_evaluated(key) &&
               ((atom_head_symbol_id(key) == g_builtin_syms.let && key->expr.len == 4u) ||
                (atom_head_symbol_id(key) == g_builtin_syms.let_star && key->expr.len == 3u))) {
            origin->formals = NULL;
            key = key->expr.elems[key->expr.len - 1u];
        }
    }
    return false;
}

static bool he_prepared_comparison(HeReturnAnalysis *analysis,
    const HeReturnEnvironment *env, const Atom *key) {
    return analysis->prepared && key &&
        he_follows_comparison(analysis->space, key, &analysis->steps, env);
}

static HeReturnProvenance he_return_entry(HeReturnAnalysis *analysis,
    SymbolId head, const HeReturnProvenance *arguments,
    const PpnSymbols *functions, CettaExprLen arity, uint32_t depth);

static HeReturnProvenance he_return_body(HeReturnAnalysis *analysis,
    const Atom *body, HeReturnEnvironment *env, uint32_t depth) {
    if (!body || !he_return_within_limits(analysis, depth))
        return HE_RETURN_UNKNOWN;
    if (analysis->reads && body->kind != ATOM_VAR && body->kind != ATOM_GROUNDED)
        space_theory_reads_note(analysis->reads, body->kind == ATOM_SYMBOL
            ? atom_symbol_current_id(body) : atom_head_symbol_id(body));
    /* The current compiled backends do not carry this input demand marker
     * through every source/slot realization. Preserve its canonical entry. */
    if (atom_is_he_evaluated(body)) return HE_RETURN_UNKNOWN;
    if (body->kind == ATOM_SYMBOL && atom_symbol_current_id(body) == g_builtin_syms.not_reducible)
        return HE_RETURN_UNKNOWN;
    /* Empty evaluated has no value: HE drops the alternative, and an
     * application with an Empty argument or field with it. */
    if (body->kind == ATOM_SYMBOL && atom_symbol_current_id(body) == g_builtin_syms.empty)
        return HE_RETURN_NONE;
    if (body->kind == ATOM_VAR) {
        /* Evaluating a projected tail as code completes the same data
         * when the entry certified every suffix head. A consumer that
         * holds the operand still reads the original unmarked binding. */
        HeReturnProvenance bound = he_return_variable(env, body->var_id);
        HeReturnProvenance shape = he_projection_slot(env, body);
        if (analysis->literal_rows && shape == HE_ARGUMENT_LITERAL_TUPLE)
            return HE_RETURN_LITERAL_ROW;
        if (bound == HE_RETURN_COLLECTED &&
            (shape == HE_ARGUMENT_INERT_TREE ||
             (analysis->literal_rows && shape == HE_ARGUMENT_LITERAL_VIEW)))
            return HE_RETURN_COMPLETED;
        return (bound & (HE_RETURN_RAW | HE_RETURN_COLLECTED))
            ? HE_RETURN_UNKNOWN : bound;
    }
    if (body->kind != ATOM_EXPR || !body->expr.len) {
        if (analysis->literal_rows && body->kind == ATOM_EXPR)
            return HE_RETURN_UNIT_TUPLE;
        if (body->kind == ATOM_SYMBOL && eval_space_has_equations(analysis->space, atom_symbol_current_id(body))) {
            SpaceEquationCursor cursor;
            if (!space_rule_cursor_init(
                    analysis->space, atom_symbol_current_id(body), eval_admitted_rule_forms(), &cursor))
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
    /* Whether a match has an answer is a truth value, whatever it gives. */
    CettaPreparedPureExpressionView asked;
    if (analysis->prepared &&
        cetta_prepared_pure_question(body, (CettaPreparedPureAskWords){0}, &asked) &&
        asked.ask == CETTA_PREPARED_PURE_ASK_ANY &&
        prepared_pure_question_plain(analysis->space, body, &asked))
        return HE_RETURN_SCALAR;
    if (head == g_builtin_syms.new_state || head == g_builtin_syms.new_space ||
        head == g_builtin_syms.change_state_bang || head == g_builtin_syms.add_atom ||
        head == g_builtin_syms.remove_atom)
        return HE_RETURN_SCALAR;
    bool sequence = head == g_builtin_syms.let_star && length == 3u &&
        body->expr.elems[1]->kind == ATOM_EXPR &&
        (analysis->prepared || !analysis->marks_roots);
    if (sequence || (head == g_builtin_syms.let && length == 4u)) {
        Atom *pairs = body->expr.elems[1];
        Atom *scope = body->expr.elems[length - 1u];
        size_t mark = env->length;
        HeReturnProvenance result = HE_RETURN_UNKNOWN;
        for (CettaExprIndex i = 0u; i < (sequence ? pairs->expr.len : 1u); ++i) {
            Atom *pattern = pairs, *producer = body->expr.elems[2];
            if (sequence) {
                const Atom *pair = pairs->expr.elems[i];
                if (pair->kind != ATOM_EXPR || pair->expr.len != 2u)
                    goto leave_let;
                pattern = pair->expr.elems[0];
                producer = pair->expr.elems[1];
            }
            size_t before = env->length;
            if (!analysis->prepared && !analysis->marks_roots &&
                he_literal_split(analysis->space, pattern, producer)) {
                if (analysis->reads)
                    analysis->reads->broad = true;
                if (!he_return_bind(env, pattern->expr.elems[0], HE_RETURN_SCALAR) ||
                    !he_return_bind(env, pattern->expr.elems[1], HE_RETURN_COLLECTED))
                    goto leave_let;
                continue;
            }
            if (!sequence && !he_literal_cons(analysis, env, producer) &&
                he_read_structural_binding(analysis, env, pattern, producer))
                continue;
            env->length = before;
            HeReturnProvenance value = he_return_body(analysis, producer, env, depth + 1u);
            if (value == HE_RETURN_NONE || value == HE_RETURN_UNKNOWN) {
                result = value;
                goto leave_let;
            }
            /* The prepared sequence uses fresh scalar slots only. A
             * repeated pattern is a constraint, not an assignment. */
            bool fresh = analysis->prepared && pattern->kind == ATOM_VAR &&
                !he_return_lookup(env, pattern->var_id);
            if (sequence && analysis->prepared &&
                (!fresh || !he_return_is_scalar_value(value)))
                goto leave_let;
            /* The machine compiles what follows with the function in the
             * variable's place. */
            if (analysis->prepared && cetta_prepared_pure_let_names_function(
                    analysis->space, pattern, producer)) {
                Arena *syntax = he_return_syntax_arena(analysis);
                scope = cetta_prepared_pure_let_instance(
                    syntax, pattern, producer, scope);
                if (sequence)
                    pairs = cetta_prepared_pure_let_instance(
                        syntax, pattern, producer, pairs);
                if (!scope || !pairs)
                    goto leave_let;
            }
            bool comparison = fresh && value == HE_RETURN_SCALAR &&
                he_prepared_comparison(analysis, env, producer);
            bool literal_field = analysis->literal_rows && fresh &&
                value == HE_RETURN_SCALAR &&
                (he_projection_slot(env, producer) == HE_ARGUMENT_LITERAL_FIELD ||
                 he_literal_operand(analysis, env, producer, value) ==
                     HE_ARGUMENT_LITERAL_FIELD);
            if (!he_return_bind(env, pattern, value))
                goto leave_let;
            if (comparison)
                env->items[before].comparison = true;
            if (literal_field && env->items[before].structure == 0u)
                env->items[before].structure = (uint8_t)HE_ARGUMENT_LITERAL_FIELD;
        }
        result = he_return_body(analysis, scope, env, depth + 1u);
    leave_let:
        env->length = mark;
        return result;
    }
    if (head == g_builtin_syms.if_text && (length == 3u || length == 4u)) {
        bool truth;
        /* Preserve the ordinary condition checks. A comparison reached
         * through a helper or binding still needs scalar return marks
         * and the machine's dynamic truth check. */
        bool established = petta_semantics_truth_value(body->expr.elems[1], &truth) ||
            (he_execution_condition_head(atom_head_symbol_id(body->expr.elems[1])) &&
             expr_nargs(body->expr.elems[1]) == 2u);
        if (!established && !he_prepared_comparison(analysis, env, body->expr.elems[1]))
            return HE_RETURN_UNKNOWN;
        HeReturnProvenance condition = he_return_body(analysis, body->expr.elems[1], env, depth + 1u);
        if ((!established && condition != HE_RETURN_SCALAR) ||
            (condition & (HE_RETURN_UNKNOWN | HE_RETURN_RAW | HE_RETURN_VARIABLE)))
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
        return (child & ~(unsigned)(HE_RETURN_VALUE | HE_RETURN_UNIT_TUPLE))
            ? HE_RETURN_UNKNOWN : HE_RETURN_COLLECTED;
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
    if (!has_equations && analysis->prepared && head == g_builtin_syms.get_metatype &&
        length == 2u && cetta_prepared_pure_he_structural_enabled())
        return HE_RETURN_SCALAR;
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
    if (head == g_builtin_syms.cons_atom && he_literal_cons(analysis, env, body))
        return HE_RETURN_LITERAL_ROW;
    bool primitive = he_return_primitive(analysis->space, head, length, has_equations) ||
        (analysis->prepared && !has_equations &&
         he_prepared_boolean_head(analysis->space, head, length));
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
        const Atom *argument = body->expr.elems[i + 1u];
        /* Introduce tuple evidence from invocation operands only, then
         * transport it through untyped value parameters. A literal inside
         * a transient program is not an entry operand: specializing it
         * could repeatedly compile an uncacheable enclosing expression. */
        HeReturnProvenance shape = HE_RETURN_NONE;
        if (has_equations && !primitive && analysis->prepared) {
            shape = he_projection_slot(env, argument);
            if (!depth && argument->kind == ATOM_EXPR && !atom_is_he_evaluated(argument)) {
                shape = he_entry_shape(analysis, argument);
                if (analysis->literal_rows && shape == HE_ARGUMENT_LITERAL_TUPLE &&
                    argument->expr.len)
                    shape = HE_ARGUMENT_LITERAL_VIEW;
            }
        }
        arguments[i] = shape && !space_head_declares_type(analysis->space, head)
            ? shape : he_return_body(analysis, argument, env, depth + 1u);
        if (analysis->literal_rows && has_equations && !primitive &&
            !space_head_declares_type(analysis->space, head))
            arguments[i] = he_literal_operand(analysis, env, argument, arguments[i]);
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
    else if (has_equations) {
        PpnSymbols functions;
        bool named = analysis->prepared && cetta_prepared_pure_function_arguments(
            analysis->space, head, body->expr.elems + 1u, arity, &functions);
        result = he_return_entry(analysis, head, arguments,
                                 named ? &functions : NULL, arity, depth + 1u);
    }
    else if (he_return_native_answers_as_is(analysis, body, arguments, arity))
        result = (HeReturnProvenance)(HE_RETURN_RAW | HE_RETURN_SCALAR);
    else if ((head != SYMBOL_ID_NONE && !is_grounded_op(head) &&
               !symbol_id_is_builtin_for(head, eval_current_language_id()) &&
               (!space_head_declares_type(
                    analysis->space, head) ||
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

/* Whether he_return_body fails for `term` by what the term itself holds,
 * whatever its calls answer: a completed value where it reads one, or a term
 * past its bounds. The positions and the bounds are he_return_body's, but a
 * let's body counts as read even where its producer has no answer. It stops
 * at a completed value, however large that is. */
static bool he_return_declines_source(Space *space, const Atom *term,
                                      uint32_t depth, size_t *steps) {
    if (!term || depth >= 256u || ++*steps > 32768u || atom_is_he_evaluated(term))
        return true;
    if (term->kind != ATOM_EXPR || !term->expr.len)
        return false;
    SymbolId head = atom_head_symbol_id(term);
    Atom *const *fields = term->expr.elems;
    CettaExprLen length = term->expr.len;
    CettaExprIndex first = 1u;
    if (head == g_builtin_syms.new_state || head == g_builtin_syms.new_space ||
        head == g_builtin_syms.change_state_bang || head == g_builtin_syms.add_atom ||
        head == g_builtin_syms.remove_atom || head == g_builtin_syms.empty_form)
        return false;
    if (head == g_builtin_syms.let && length == 4u) {
        first = he_literal_split(space, fields[1], fields[2]) ? 3u : 2u;
    } else if (head == g_builtin_syms.match && length == 4u) {
        first = 3u;
    } else if (head == g_builtin_syms.superpose && length == 2u &&
               fields[1]->kind == ATOM_EXPR) {
        length = fields[1]->expr.len;
        fields = fields[1]->expr.elems;
        first = 0u;
    } else if (length == 3u && fields[1]->kind == ATOM_EXPR &&
               head == g_builtin_syms.let_star) {
        for (CettaExprIndex i = 0u; i < fields[1]->expr.len; i++) {
            const Atom *pair = fields[1]->expr.elems[i];
            if (pair->kind != ATOM_EXPR || pair->expr.len != 2u ||
                (!he_literal_split(space, pair->expr.elems[0], pair->expr.elems[1]) &&
                 he_return_declines_source(space, pair->expr.elems[1], depth + 1u, steps)))
                return true;
        }
        first = 2u;
    } else if (length == 3u && fields[2]->kind == ATOM_EXPR &&
               head == g_builtin_syms.case_text) {
        for (CettaExprIndex i = 0u; i < fields[2]->expr.len; i++) {
            const Atom *branch = fields[2]->expr.elems[i];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u ||
                he_return_declines_source(space, branch->expr.elems[1], depth + 1u, steps))
                return true;
        }
        length = 2u;
    }
    for (CettaExprIndex i = first; i < length; i++)
        if (he_return_declines_source(space, fields[i], depth + 1u, steps))
            return true;
    return false;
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
    /* A %Undefined% answer is checked at E (HE-fixed #1154); Rust HE main,
     * which he-compat keeps, leaves it unchecked. */
    bool undefined_checked;
    /* With no expected type: E is a type variable, which a declared range
     * binds, rather than a type a later value fixes, which any declared
     * range might differ from. */
    bool open_expected;
    /* The reader checks each row a match answers with before its instance
     * is evaluated, and leaves a row that would evaluate further to the
     * canonical evaluator (the open tier's value_reducible): a value from a
     * row is then cast as HE evaluates it. */
    bool rows_checked;
    /* get-state alone supplies a fresh (StateMonad $t) demand. */
    bool state_reference;
} HeCastAnalysis;

/* Set while the open tier asks whether it may compute an operation in
 * place (he_open_operation_plain): its readings have rows_checked. */
static _Thread_local bool g_he_cast_rows_checked;

static HeExpectedCast he_cast_join(HeExpectedCast left, HeExpectedCast right) {
    if (left == HE_CAST_NEUTRAL) return right;
    if (right == HE_CAST_NEUTRAL) return left;
    return left == right ? left : HE_CAST_DECLINE;
}

/* The one function type of `arity` parameters that the operator `op` has,
 * as the evaluator types it (a native's included): 1 with *arrow set, 0
 * where it has no type, -1 otherwise. */
static int he_cast_head_arrow(HeCastAnalysis *analysis, Atom *op,
                              CettaExprLen arity, Atom **arrow) {
    Atom **types = NULL;
    uint32_t count = eval_get_atom_types_profiled(
        analysis->space, analysis->arena, op, &types);
    if (he_dtt_types_unfinished()) {
        free(types);
        return -1;
    }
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
            *arrow = type;
            found = 1;
        }
    }
    free(types);
    return found != 0 ? found : (declared ? -1 : 0);
}

/* The range of that function type (he_cast_head_arrow). */
static int he_cast_head_range(HeCastAnalysis *analysis, Atom *op,
                              CettaExprLen arity, Atom **range) {
    Atom *arrow = NULL;
    int found = he_cast_head_arrow(analysis, op, arity, &arrow);
    if (found > 0)
        *range = arrow->expr.elems[arrow->expr.len - 1u];
    return found;
}

static HeExpectedCast he_cast_head(HeCastAnalysis *analysis, SymbolId head,
                                   CettaExprLen arity, uint32_t depth);

/* What the typing of a head's calls reads of the program: whether a type is
 * declared for it, whether it has equations, and whether no row declares an
 * expression it heads whole.  Kept per program revision and execution
 * authority (he_execution_authority_generation). */
typedef struct {
    SpaceTheoryToken program;
    uint64_t authority;
    SymbolId head;
    bool declares_type;
    bool has_equations;
    bool no_expression_rows;
    /* Some declared type of the head is a function type: a call of it is
     * an application, where a head with none heads a tuple. */
    bool function_typed;
    /* Some declared type of the head is a type other than a function type
     * and %Undefined%: beside a function type, the head's call also has a
     * tuple typing (he_head_types_mixed). */
    bool value_typed;
    /* The head has several function types: a call one of them refuses has
     * that error typing beside the others' (types.rs check_arg_types). */
    bool several_functions;
} HeHeadFacts;

static _Thread_local HeHeadFacts g_he_head_facts[256];

static HeHeadFacts he_head_facts(Space *space, SymbolId head) {
    uint64_t authority = he_execution_authority_generation();
    HeHeadFacts *slot = &g_he_head_facts[
        ((uint64_t)head * UINT64_C(0x9E3779B97F4A7C15)) >> 56];
    if (authority && slot->authority == authority && slot->head == head &&
        slot->program.space == space &&
        space_theory_token_is_current(slot->program))
        return *slot;
    HeHeadFacts facts = {.program = space_theory_token(space),
        .authority = authority, .head = head,
        .declares_type = space_head_declares_type(space, head),
        .has_equations = eval_space_has_equations(space, head),
        .no_expression_rows = space_type_atoms_type_no_expression_of(space, head)};
    /* The head's types as a call reads them, a grounded operation's own
     * included, which the space need not declare. */
    {
        Arena scratch;
        arena_init_detached(&scratch);
        Atom **types = NULL;
        uint32_t count;
        if (!he_read_head_types(space, &scratch, head, &types, &count)) {
            arena_free(&scratch);
            return facts;
        }
        for (uint32_t i = 0u; i < count; i++) {
            if (!types[i])
                continue;
            if (is_function_type(types[i])) {
                facts.several_functions = facts.function_typed;
                facts.function_typed = true;
            } else if (!atom_is_symbol_id(types[i], g_builtin_syms.undefined_type))
                facts.value_typed = true;
        }
        free(types);
        arena_free(&scratch);
    }
    *slot = facts;
    return facts;
}

/* Whether a call of `head` can have typings beside its application's: a
 * head with function types that also has a value type (a tuple typing) or
 * rows typing its calls whole. */
static bool he_head_typings_beside(Space *space, SymbolId head) {
    HeHeadFacts facts = he_head_facts(space, head);
    return facts.function_typed &&
        (facts.value_typed || !facts.no_expression_rows);
}

static bool he_head_value_typed(Space *space, SymbolId head) {
    return he_head_facts(space, head).value_typed;
}

static bool he_head_function_typed(Space *space, SymbolId head) {
    return he_head_facts(space, head).function_typed;
}

/* Whether a call of `head` can have error typings beside its others: a head
 * with several function types, of which some may refuse the call. */
static bool he_head_errors_beside(Space *space, SymbolId head) {
    return he_head_facts(space, head).several_functions;
}

/* Where a form hands its selected branch back to be evaluated at the type
 * its caller expects (if, case, switch, superpose, match, unify, let, let*),
 * the branch is read where it is evaluated at E, whether the form is where
 * E is expected (`direct`) or is an untyped head's body evaluated there; in
 * Rust HE main, which he-compat keeps, only if's branches are. */
static HeExpectedCast he_cast_reading(HeCastAnalysis *analysis,
                                      const Atom *term, uint32_t depth,
                                      bool direct);
static HeExpectedCast he_expected_cast_at(Space *space, Atom *call,
                                          Atom *expected, bool open_expected);

static HeExpectedCast he_cast_alternatives(HeCastAnalysis *analysis,
    const Atom *alternatives, bool branches, uint32_t depth) {
    if (!alternatives || alternatives->kind != ATOM_EXPR)
        return HE_CAST_DECLINE;
    HeExpectedCast result = HE_CAST_NEUTRAL;
    for (CettaExprIndex i = 0u; result != HE_CAST_DECLINE &&
            i < alternatives->expr.len; i++) {
        const Atom *alternative = alternatives->expr.elems[i];
        if (branches) {
            if (alternative->kind != ATOM_EXPR || alternative->expr.len != 2u)
                return HE_CAST_DECLINE;
            alternative = alternative->expr.elems[1];
        }
        result = he_cast_join(result,
            he_cast_reading(analysis, alternative, depth + 1u, true));
    }
    return result;
}

static bool he_cast_var_occurs(const Atom *atom, VarId id, uint32_t depth) {
    if (!atom || depth >= 64u)
        return depth >= 64u;
    if (atom->kind == ATOM_VAR)
        return var_id_eq(atom->var_id, id);
    if (atom->kind != ATOM_EXPR)
        return false;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        if (he_cast_var_occurs(atom->expr.elems[i], id, depth + 1u))
            return true;
    return false;
}

/* Whether `branch` holds a variable that `pattern` binds. */
static bool he_cast_binds_into(const Atom *pattern, const Atom *branch,
                               uint32_t depth) {
    if (!branch || depth >= 64u)
        return depth >= 64u;
    if (branch->kind == ATOM_VAR)
        return he_cast_var_occurs(pattern, branch->var_id, 0u);
    if (branch->kind != ATOM_EXPR)
        return false;
    for (CettaExprIndex i = 0u; i < branch->expr.len; i++)
        if (he_cast_binds_into(pattern, branch->expr.elems[i], depth + 1u))
            return true;
    return false;
}

static bool he_cast_let_star(SymbolId head) {
    return head != SYMBOL_ID_NONE && head == g_builtin_syms.let_star;
}

static HeExpectedCast he_cast_reading(HeCastAnalysis *analysis,
                                      const Atom *body, uint32_t depth,
                                      bool direct) {
    if (!body || depth >= 64u || ++analysis->steps > 4096u)
        return HE_CAST_DECLINE;
    if (body->kind != ATOM_EXPR || body->expr.len == 0u) {
        /* Empty is no answer: nothing of it is cast. */
        if (body->kind == ATOM_SYMBOL && atom_symbol_current_id(body) == g_builtin_syms.empty)
            return HE_CAST_NEUTRAL;
        /* A symbol with equations is a call HE evaluates. */
        if (body->kind == ATOM_SYMBOL &&
            eval_space_has_equations(analysis->space, atom_symbol_current_id(body)))
            return HE_CAST_DECLINE;
        return HE_CAST_AT_EXPECTED;
    }
    SymbolId head = atom_head_symbol_id(body);
    if (head == SYMBOL_ID_NONE)
        return HE_CAST_DECLINE;
    CettaExprLen arity = body->expr.len - 1u;
    Atom *const *parts = body->expr.elems;
    if (head == g_builtin_syms.if_text && arity == 3u)
        return he_cast_join(
            he_cast_reading(analysis, parts[2], depth + 1u, true),
            he_cast_reading(analysis, parts[3], depth + 1u, true));
    bool hands_back =
        ((head == g_builtin_syms.case_text || head == g_builtin_syms.switch_text) &&
         arity == 2u) ||
        (head == g_builtin_syms.superpose && arity == 1u) ||
        (head == g_builtin_syms.match && arity == 3u) ||
        (head == g_builtin_syms.unify && arity == 4u) ||
        (head == g_builtin_syms.let && arity == 3u) ||
        (head == g_builtin_syms.chain && arity == 3u) ||
        (arity == 2u && he_cast_let_star(head));
    if (hands_back) {
        if (!analysis->undefined_checked)
            return HE_CAST_NONE;
        if (head == g_builtin_syms.case_text || head == g_builtin_syms.switch_text)
            return he_cast_alternatives(analysis, parts[2], true, depth);
        if (head == g_builtin_syms.superpose)
            return he_cast_alternatives(analysis, parts[1], false, depth);
        /* A variable its pattern binds holds an atom as matched, which HE
         * evaluates where the branch is, at E: a typed call there meets E
         * by its own check, not by a cast of what it reduces to.  E is
         * closed where it is given and where another argument's value will
         * fix it (an equality's peer), open only where any type is met.
         * unify binds from either of its operands. */
        bool closed = analysis->expected || !analysis->open_expected;
        if (closed &&
            ((head == g_builtin_syms.match && !analysis->rows_checked &&
              he_cast_binds_into(parts[2], parts[3], 0u)) ||
             (head == g_builtin_syms.unify &&
              (he_cast_binds_into(parts[1], parts[3], 0u) ||
               he_cast_binds_into(parts[2], parts[3], 0u)))))
            return HE_CAST_DECLINE;
        if (head == g_builtin_syms.unify)
            return he_cast_join(
                he_cast_reading(analysis, parts[3], depth + 1u, true),
                he_cast_reading(analysis, parts[4], depth + 1u, true));
        return he_cast_reading(analysis, parts[arity], depth + 1u, true);
    }
    /* A program's function no type declares (the indexed check first: the
     * type query below is the expensive one). */
    HeHeadFacts facts = he_head_facts(analysis->space, head);
    bool untyped_function = !is_grounded_op(head) &&
        !symbol_id_is_builtin_for(head, eval_current_language_id()) &&
        !facts.declares_type && facts.has_equations;
    /* Its call is read through its equations at E: the outermost reading
     * by the memo kept per head and E, one within a reading under that
     * reading's assumptions, which a recursive call meets. */
    if (untyped_function)
        return direct && depth == 0u
            ? he_expected_cast_at(analysis->space, (Atom *)body,
                                  analysis->expected, analysis->open_expected)
            : he_cast_head(analysis, head, arity, depth + 1u);
    /* What a function body returns is evaluated in place of the call that it
     * answers, at E; its returns are not read here. */
    if (head == g_builtin_syms.function && !direct)
        return HE_CAST_DECLINE;
    /* The native contracts produce a state of their argument type.
     * Its parameter is unconstrained on entry to get-state. */
    if (analysis->state_reference &&
        (he_native_new_state_admitted(analysis->space, analysis->arena, body) ||
         he_native_state_write_admitted(analysis->space, analysis->arena, body)))
        return HE_CAST_NEUTRAL;
    Atom *range = NULL;
    int declared = he_cast_head_range(analysis, body->expr.elems[0], arity,
                                      &range);
    if (declared < 0)
        return HE_CAST_DECLINE;
    if (declared > 0) {
        /* A %Undefined% range says nothing about the answer: HE-fixed #1154
         * evaluates a function's body at E; Rust HE main, which he-compat
         * keeps, leaves the answer unchecked. */
        if (atom_is_symbol_id(range, g_builtin_syms.undefined_type))
            return !analysis->undefined_checked ? HE_CAST_NONE
                : !facts.has_equations ? HE_CAST_AT_EXPECTED
                : he_cast_head(analysis, head, arity, depth + 1u);
        if (atom_is_symbol_id(range, g_builtin_syms.atom))
            return HE_CAST_NONE;
        /* HE matches an Expression range with E before it reads the range
         * as %Undefined%: only at E = Expression is the answer left as it
         * is, and any other E rejects the call. */
        if (atom_is_symbol_id(range, g_builtin_syms.expression))
            return atom_is_symbol_id(analysis->expected,
                                     g_builtin_syms.expression)
                ? HE_CAST_NONE : HE_CAST_DECLINE;
        return !atom_has_vars(range) &&
                (analysis->expected ? atom_eq(range, analysis->expected)
                                    : analysis->open_expected)
            ? HE_CAST_NEUTRAL : HE_CAST_DECLINE;
    }
    if (eval_space_has_equations(analysis->space, head))
        return direct
            ? he_expected_cast_at(analysis->space, (Atom *)body,
                                  analysis->expected, analysis->open_expected)
            : he_cast_head(analysis, head, arity, depth + 1u);
    /* Leave whole-expression rows to the canonical typing service. */
    if (!facts.no_expression_rows)
        return HE_CAST_DECLINE;
    return HE_CAST_AT_EXPECTED;
}

/* An untyped head's body, read at E. */
static HeExpectedCast he_cast_body(HeCastAnalysis *analysis, const Atom *body,
                                   uint32_t depth) {
    return he_cast_reading(analysis, body, depth, false);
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
    if (!space_rule_cursor_init(
            analysis->space, head, eval_admitted_rule_forms(), &cursor)) {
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

/* A direct state or a closed alias for one. The alias must be an
 * ordinary untyped nullary call with exactly one equation and a state
 * literal as its entire body. It binds nothing and has no effects.
 * Look up the current equation each time, so adding a branch revokes
 * this shortcut immediately. */
static Atom *he_known_state_reference(Space *space, Atom *ref) {
    if (ref->kind == ATOM_EXPR && ref->expr.len == 1u) {
        SymbolId head = atom_head_symbol_id(ref);
        if (head == SYMBOL_ID_NONE || atom_is_he_evaluated(ref) ||
            symbol_id_is_builtin_for(head, eval_current_language_id()) || is_grounded_op(head) ||
            ((eval_admitted_rule_forms() & CETTA_RULE_SYNTAX_DIRECTIONAL) &&
             space_directional_rules_may_match_known_head(space, head)))
            return NULL;
        HeHeadFacts facts = he_head_facts(space, head);
        if (facts.declares_type || !facts.no_expression_rows)
            return NULL;
        Atom *eq = space_single_linear_equation(space, head);
        if (!eq || !atom_eq(eq->expr.elems[1], ref))
            return NULL;
        ref = eq->expr.elems[2];
    }
    return ref->kind == ATOM_GROUNDED && ref->ground.gkind == GV_STATE ? ref : NULL;
}

static bool he_written_argument_typed(Space *space, Atom *argument);

/* A native read retains the stored syntax. Evaluate a computed reference
 * at the declared formal, except when every result of an untyped producer
 * already meets it. Such producers keep their shared execution route. */
static Atom *he_state_reference_formal(Space *s, Arena *a, Atom *call,
                                       Atom *expected) {
    Atom *ref = expr_arg(call, 0u);
    if (ref->kind != ATOM_EXPR || eval_current_language_id() != CETTA_LANGUAGE_HE ||
        atom_head_symbol_id(call) != g_builtin_syms.get_state ||
        he_known_state_reference(s, ref))
        return NULL;
    Atom *signature = NULL;
    if (he_head_arity_signatures(s, g_builtin_syms.get_state, 1u,
                                 &signature) != 1u || !signature)
        return NULL;
    Atom *formal = cetta_instantiate_frame_syntax(a, signature->expr.elems[1]);
    SymbolId head = atom_head_symbol_id(ref);
    /* A read checks the reference at the first-applicable instance selected
     * by its argument and caller demand, matching HE's typed application fold.
     * Preserve wildcard StateMonad parameters (Atom / %Undefined%) and
     * concrete matches across overloaded references instead of dropping them
     * to a fresh variable or clobbering them with the caller's demand. */
    if (formal && formal->kind == ATOM_EXPR && formal->expr.len == 2u &&
        he_execution_type_name(formal->expr.elems[0], "StateMonad") &&
        formal->expr.elems[1]->kind == ATOM_VAR &&
        he_written_argument_typed(s, ref)) {
        Atom *state_monad = formal->expr.elems[0];
        bool open_exp = !expected || expected->kind == ATOM_VAR ||
            he_type_is_wildcard(expected);
        Atom *selected = NULL;
        bool searched = false;
        for (;;) {
            Atom **choices = NULL;
            bool more = false;
            uint32_t count = eval_he_read_type_answers(
                s, a, ref, false, &choices, searched ? NULL : &more, NULL);
            for (uint32_t i = 0u; i < count && !selected; i++) {
                Atom *choice = choices[i];
                if (!choice)
                    continue;
                if (he_type_is_wildcard(choice) || choice->kind == ATOM_VAR) {
                    selected = open_exp
                        ? formal
                        : atom_expr2(a, state_monad, expected);
                    break;
                }
                if (choice->kind != ATOM_EXPR || choice->expr.len != 2u ||
                    !atom_eq(choice->expr.elems[0], state_monad))
                    continue;
                Atom *param = choice->expr.elems[1];
                if (open_exp) {
                    selected = !atom_has_vars(choice) ? choice : formal;
                    break;
                }
                if (he_type_is_wildcard(param)) {
                    selected = choice;
                    break;
                }
                Atom *candidate = atom_has_vars(choice)
                    ? cetta_instantiate_frame_syntax(a, choice)
                    : choice;
                if (!candidate)
                    continue;
                Atom *cand_param = candidate->expr.elems[1];
                Bindings trial;
                bindings_init(&trial);
                bool fits = eval_type_refine(cand_param, expected, &trial, a);
                if (!fits) {
                    bindings_free(&trial);
                    bindings_init(&trial);
                    Atom *act = cand_param;
                    Atom *exp_t = expected;
                    if (space_he_convert_types(s, a, &act, &exp_t, NULL))
                        fits = eval_type_refine(act, exp_t, &trial, a);
                }
                if (fits) {
                    selected = atom_has_vars(candidate)
                        ? bindings_apply_if_vars(&trial, a, candidate)
                        : candidate;
                }
                bindings_free(&trial);
            }
            free(choices);
            if (selected || searched || !more)
                break;
            searched = true;
        }
        if (selected)
            return selected;
    }
    if (head != SYMBOL_ID_NONE && !is_grounded_op(head) &&
        !symbol_id_is_builtin_for(head, eval_current_language_id()) &&
        formal && formal->kind == ATOM_EXPR && formal->expr.len == 2u &&
        he_execution_type_name(formal->expr.elems[0], "StateMonad") &&
        formal->expr.elems[1]->kind == ATOM_VAR) {
        HeHeadFacts facts = he_head_facts(s, head);
        HeCastAnalysis analysis = {.space = s, .arena = a, .expected = formal,
            .undefined_checked = true, .state_reference = true};
        if (facts.has_equations && !facts.declares_type && facts.no_expression_rows &&
            he_cast_head(&analysis, head, ref->expr.len - 1u, 0u) == HE_CAST_NEUTRAL)
            return NULL;
    }
    return formal;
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
    /* Whether the reading checks a %Undefined% answer (HE-fixed #1154),
     * which the session's profile decides. */
    bool undefined_checked;
    /* With no expected type, whether E is open (HeCastAnalysis). */
    bool open_expected;
    bool rows_checked;
    uint64_t authority;
    HeExpectedCast mode;
} HeCastMemo;

static _Thread_local HeCastMemo g_he_cast_memo[8];

/* How the answers of `call`, an untyped head's call the evaluator expects at
 * `expected`, meet that type: the static reading above, kept per program,
 * head and expected type.  With no expected type, at an open E or at any E
 * (HeCastAnalysis.open_expected). */
static HeExpectedCast he_expected_cast_at(Space *space, Atom *call,
                                          Atom *expected, bool open_expected) {
    if (!space || !call || call->kind != ATOM_EXPR || !call->expr.len ||
        (expected && atom_has_vars(expected)))
        return HE_CAST_DECLINE;
    SymbolId head = atom_head_symbol_id(call);
    if (head == SYMBOL_ID_NONE)
        return HE_CAST_DECLINE;
    CettaExprLen arity = call->expr.len - 1u;
    size_t slot = ((size_t)head * 31u + arity) & 7u;
    HeCastMemo *memo = &g_he_cast_memo[slot];
    bool undefined_checked = !active_profile_uses_rust_he_compat_semantics() ||
        eval_he_dtt_active();
    open_expected = !expected && open_expected;
    bool rows_checked = g_he_cast_rows_checked;
    uint64_t authority = he_execution_authority_generation();
    if (memo->ready && authority && memo->authority == authority &&
        memo->space == space && memo->head == head &&
        memo->arity == arity && memo->undefined_checked == undefined_checked &&
        memo->open_expected == open_expected &&
        memo->rows_checked == rows_checked &&
        (expected ? memo->expected && atom_eq(memo->expected, expected)
                  : !memo->expected) &&
        space_theory_token_is_current(memo->program))
        return memo->mode;
    Arena scratch;
    arena_init_detached(&scratch);
    HeCastAnalysis analysis = {.space = space, .arena = &scratch,
                               .expected = expected,
                               .undefined_checked = undefined_checked,
                               .open_expected = open_expected,
                               .rows_checked = rows_checked};
    HeExpectedCast mode = eval_space_has_equations(space, head)
        ? he_cast_head(&analysis, head, arity, 0u) : HE_CAST_DECLINE;
    arena_free(&scratch);
    if (memo->arena_ready)
        arena_free(&memo->expected_arena);
    arena_init(&memo->expected_arena);
    memo->arena_ready = true;
    memo->expected = expected
        ? atom_deep_copy(&memo->expected_arena, expected) : NULL;
    memo->space = space;
    memo->program = space_theory_token(space);
    memo->head = head;
    memo->arity = arity;
    memo->authority = authority;
    memo->undefined_checked = undefined_checked;
    memo->open_expected = open_expected;
    memo->rows_checked = rows_checked;
    memo->mode = mode;
    memo->ready = !expected || memo->expected != NULL;
    return mode;
}

/* The marks a call's answers take, by the provenance the return classifier
 * gives it, or HE_PREPARED_MARKS_DECLINED where they are not decided. */
static HePreparedMarks he_prepared_marks_of(HeReturnProvenance provenance) {
    bool completed = (provenance & HE_RETURN_COMPLETED) != 0u;
    bool stuck = (provenance & HE_RETURN_STUCK) != 0u;
    bool literal_row = (provenance & HE_RETURN_LITERAL_ROW) != 0u;
    /* A prepared call reports one marking for all its answers; a collected
     * tuple's items need their own marks, which its finish cannot give. */
    bool decided = provenance != HE_RETURN_UNKNOWN &&
        !(provenance & HE_RETURN_COLLECTED) &&
        !((completed || stuck || literal_row) &&
          ((provenance & HE_RETURN_VARIABLE) ||
           active_profile_uses_rust_he_compat_semantics()));
    if (!decided)
        return HE_PREPARED_MARKS_DECLINED;
    return completed ? HE_PREPARED_MARKS_COMPLETED
        : stuck ? HE_PREPARED_MARKS_ROOT : HE_PREPARED_MARKS_NONE;
}

/* The marks of a call over values, by its head, the functions it names, and
 * its arguments' marks and projection evidence.
 * The classifier reads nothing else of such a call: the rest is the
 * space's program (its equations and declarations) and HE's authority, so
 * a call of the same head over arguments of the same marks is decided as
 * the last one was while both are unchanged.  A decision that is pushed out
 * costs that reading again. */
#define HE_MARKS_DECISIONS 2048u
#define HE_MARKS_DECISION_ARITY 8u

_Static_assert((HE_RETURN_SCALAR | HE_RETURN_VARIABLE | HE_RETURN_COMPLETED |
                HE_RETURN_RAW | HE_RETURN_UNKNOWN | HE_RETURN_COLLECTED |
                HE_RETURN_STUCK | HE_ARGUMENT_LITERAL_TUPLE | HE_ARGUMENT_INERT_TREE |
                HE_ARGUMENT_LITERAL_FIELD | HE_ARGUMENT_LITERAL_VIEW |
                HE_RETURN_LITERAL_ROW | HE_RETURN_UNIT_TUPLE) <= UINT16_MAX,
               "the decision key holds every argument class");

typedef struct {
    SymbolId head;
    CettaExprLen arity;
    uint16_t arguments[HE_MARKS_DECISION_ARITY];
    SymbolId functions[HE_MARKS_DECISION_ARITY];
    HeReturnProvenance result;
    unsigned mode;
    SpaceTheoryToken token;
    uint64_t authority;
} HeMarksDecision;

static SymbolId he_marks_decision_function(const PpnSymbols *functions,
                                           CettaExprIndex index) {
    return functions ? functions->id[index] : SYMBOL_ID_NONE;
}

static HeMarksDecision *he_marks_decision_slot(
    SymbolId head, const HeReturnProvenance *arguments,
    const PpnSymbols *functions, CettaExprLen arity, unsigned mode) {
    HeMarksDecision *decisions = he_admission_cache(
        &g_he_admission_caches.marks_decisions,
        sizeof(HeMarksDecision) * HE_MARKS_DECISIONS);
    uint64_t key = (uint64_t)head * (HE_MARKS_DECISION_ARITY + 1u) + arity;
    key = key * 64u + mode;
    for (CettaExprIndex i = 0u; i < arity; i++)
        key = (key * 65537u + (uint16_t)arguments[i]) * 131u +
            he_marks_decision_function(functions, i);
    return &decisions[(uint32_t)((key * 0x9E3779B97F4A7C15ull) >> 40) %
                      HE_MARKS_DECISIONS];
}

/* A root reading depends on the consumer's convention about unmatched
 * calls and marks. Recursive assumptions, macro variables and an outer
 * caller collecting named dependencies stay local to their analysis.
 * Only provenance crosses calls. The importer's theory token follows
 * imported equations and declarations as well as local ones. Keep
 * overlays on their own observation, since their base can be projected. */
static HeReturnProvenance he_return_entry(HeReturnAnalysis *analysis,
    SymbolId head, const HeReturnProvenance *arguments,
    const PpnSymbols *functions, CettaExprLen arity, uint32_t depth) {
    Space *space = analysis->space;
    if (arity > HE_MARKS_DECISION_ARITY || analysis->assumptions ||
        analysis->reads || analysis->metavariable_len || analysis->expansion_depth ||
        space->overlay_base)
        return he_return_call(analysis, head, arguments, functions, arity, depth);
    unsigned mode = analysis->prepared | (analysis->declines_unmatched << 1) |
        (analysis->marks_roots << 2) | (analysis->projects_inputs << 3) |
        ((functions != NULL) << 4) | (analysis->literal_rows << 5);
    uint64_t authority = he_execution_authority_generation();
    HeMarksDecision *slot =
        he_marks_decision_slot(head, arguments, functions, arity, mode);
    bool same = authority && slot->authority == authority && slot->head == head &&
        slot->arity == arity && slot->mode == mode &&
        space_theory_token_matches_live_space(slot->token, space);
    for (CettaExprIndex i = 0u; same && i < arity; i++)
        same = slot->arguments[i] == (uint16_t)arguments[i] &&
            slot->functions[i] == he_marks_decision_function(functions, i);
    if (same)
        return slot->result;

    SpaceTheoryToken observed = space_theory_token(space);
    HeReturnProvenance result = he_return_call(
        analysis, head, arguments, functions, arity, depth);
    /* A whole call that is not decided, or not within the budget, stays so
     * while its program stands, and it is asked at each of its runs. Within
     * a larger reading the depth or the steps left can be what was missing. */
    if (analysis->steps > HE_RETURN_MAX_STEPS)
        result = HE_RETURN_UNKNOWN;
    if (!authority || (result == HE_RETURN_UNKNOWN && depth) ||
        !space_theory_token_is_current(observed) ||
        authority != he_execution_authority_generation())
        return result;
    *slot = (HeMarksDecision){.head = head, .arity = arity, .result = result,
        .mode = mode, .token = observed, .authority = authority};
    for (CettaExprIndex i = 0u; i < arity; i++) {
        slot->arguments[i] = (uint16_t)arguments[i];
        slot->functions[i] = he_marks_decision_function(functions, i);
    }
    return result;
}

static HeExpectedCast he_expected_cast(Space *space, Atom *call,
                                       Atom *expected) {
    return expected ? he_expected_cast_at(space, call, expected, false)
                    : HE_CAST_DECLINE;
}

/* How the answers of `operand`, an argument the machine evaluates for an
 * operation that expects it at E, meet E, as the canonical evaluator
 * evaluates an argument there (he_cast_reading at E). */
static HeExpectedCast he_operand_reading(HeCastAnalysis *analysis,
                                         const Atom *operand, uint32_t depth) {
    return he_cast_reading(analysis, operand, depth, true);
}

static HeExpectedCast he_operand_reading_at(Space *space, Arena *arena,
    Atom *operand, Atom *expected, bool open_expected) {
    HeCastAnalysis analysis = {.space = space, .arena = arena,
        .expected = expected,
        .undefined_checked = !active_profile_uses_rust_he_compat_semantics() ||
            eval_he_dtt_active(),
        .open_expected = !expected && open_expected,
        .rows_checked = g_he_cast_rows_checked};
    return he_operand_reading(&analysis, operand, 0u);
}

/* The typed intrinsics whose arguments the shared machine evaluates
 * (he_execution_primitive_signature): arithmetic (-> Number Number Number),
 * order (-> Number Number Bool), and equality (-> $t $t Bool). */
typedef enum {
    HE_INTRINSIC_UNTYPED,
    HE_INTRINSIC_NUMBERS,
    HE_INTRINSIC_EQUALITY,
} HeIntrinsicTyping;

static HeIntrinsicTyping he_intrinsic_typing(SymbolId head) {
    if (head == g_builtin_syms.op_eq)
        return HE_INTRINSIC_EQUALITY;
    return head == g_builtin_syms.op_plus || head == g_builtin_syms.op_minus ||
        head == g_builtin_syms.op_mul || head == g_builtin_syms.op_div ||
        head == g_builtin_syms.op_mod || head == g_builtin_syms.op_lt ||
        head == g_builtin_syms.op_gt || head == g_builtin_syms.op_le ||
        head == g_builtin_syms.op_ge
        ? HE_INTRINSIC_NUMBERS : HE_INTRINSIC_UNTYPED;
}

static bool he_typed_intrinsic(SymbolId head) {
    return he_intrinsic_typing(head) != HE_INTRINSIC_UNTYPED;
}

static Atom *he_literal_type_atom(Arena *arena, SymbolId id) {
    return id != SYMBOL_ID_NONE ? atom_symbol_id(arena, id) : NULL;
}

/* The one type HE's check reads for `value`, an argument the call holds as
 * written: NULL where it binds nothing (a variable, %Undefined%); false
 * where it has several, which this reading leaves to the canonical
 * evaluator. */
static bool he_value_static_type(Space *space, Arena *arena, Atom *value,
                                 Atom **type) {
    *type = NULL;
    const HeLiteralTypeIds *ids = he_literal_type_ids();
    if (!value || value->kind == ATOM_VAR)
        return true;
    if (value->kind == ATOM_GROUNDED) {
        switch (value->ground.gkind) {
        case GV_INT: case GV_FLOAT: case GV_BIGINT: case GV_RATIONAL:
            *type = he_literal_type_atom(arena, ids->number);
            return *type != NULL;
        case GV_STRING:
            *type = he_literal_type_atom(arena, ids->string);
            return *type != NULL;
        default:
            break;
        }
    } else if (is_true_atom(value) || is_false_atom(value)) {
        *type = he_literal_type_atom(arena, ids->boolean);
        return *type != NULL;
    } else {
        /* A symbol's types are its declarations; an expression's are also
         * the rows declaring it whole, (: (foo 1) T). */
        SymbolId head = value->kind == ATOM_SYMBOL
            ? atom_symbol_current_id(value) : atom_head_symbol_id(value);
        if (head != SYMBOL_ID_NONE) {
            HeHeadFacts facts = he_head_facts(space, head);
            if (!facts.declares_type &&
                (value->kind == ATOM_SYMBOL || facts.no_expression_rows))
                return true;
        }
    }
    Atom **types = NULL;
    bool more = false;
    uint32_t count = he_read_value_types(space, arena, value, &types, &more);
    bool one = count == 1u && !more && types[0];
    if (one && !atom_is_symbol_id(types[0], g_builtin_syms.undefined_type) &&
        types[0]->kind != ATOM_VAR)
        *type = types[0];
    free(types);
    return one || (count == 0u && !more);
}

/* The compatibility profile follows Rust main's unchecked tuple route.
 * All other HE profiles check delivered expressions independently of marks. */
static bool he_compat_uncast_tuple(Space *space, const Atom *value) {
    if (!value || value->kind != ATOM_EXPR || he_check_tuple_values())
        return false;
    SymbolId head = atom_head_symbol_id(value);
    if (head == SYMBOL_ID_NONE)
        return true;
    return !he_head_facts(space, head).function_typed;
}

/* The type HE's cast of `value` at a type variable binds it to: its first
 * type (type_cast_outcomes returns on the first that matches); NULL for a
 * variable, a compatibility tuple, or %Undefined%. */
static void he_value_cast_type(Space *space, Arena *arena, Atom *value,
                               Atom **type) {
    *type = NULL;
    if (!value || value->kind == ATOM_VAR || he_compat_uncast_tuple(space, value))
        return;
    if (value->kind == ATOM_SYMBOL && !is_true_atom(value) &&
        !is_false_atom(value) &&
        !he_head_facts(space, atom_symbol_current_id(value)).declares_type)
        return;
    if (he_value_static_type(space, arena, value, type) && *type)
        return;
    Atom **types = NULL;
    bool more = false;
    uint32_t count = he_read_value_types(space, arena, value, &types, &more);
    Atom *first = count ? types[0]
        : more ? space_atom_first_type(space, arena, value) : NULL;
    if (first && first->kind != ATOM_VAR &&
        !atom_is_symbol_id(first, g_builtin_syms.undefined_type))
        *type = first;
    free(types);
}

static bool he_operand_static_type_at(Space *space, Arena *arena,
                                      Atom *operand, Atom **type,
                                      uint32_t depth);

/* Whether the written arguments of `operand`, an application of a head
 * typed by `arrow`, pass HE's check of them as far as their kinds and their
 * own applications settle it.  HE types a call's written arguments before
 * any of them runs, and the type of a written application is its range
 * only where its own written arguments fit; one that does not fit is the
 * call's answer, its innermost BadArgType.  A position HE does not check
 * holds anything: one whose formal is Atom or %Undefined%, or a metatype
 * the argument's own kind meets.  In he-dtt a let is typed by its bound
 * value (#1148), which this reading leaves to the canonical call.  False
 * where an argument may not fit. */
static bool he_operand_arguments_fit(Space *space, Arena *arena,
                                     Atom *operand, Atom *arrow,
                                     uint32_t depth) {
    CettaExprLen arity = operand->expr.len - 1u;
    Atom *inline_actual[8] = {NULL};
    if (arity > 8u)
        return false;
    for (CettaExprIndex i = 1u; i <= arity; i++) {
        Atom *formal = arrow->expr.elems[i];
        Atom *argument = operand->expr.elems[i];
        if (atom_is_symbol_id(formal, g_builtin_syms.undefined_type) ||
            atom_is_symbol_id(formal, g_builtin_syms.atom))
            continue;
        if (atom_is_meta_type(formal)) {
            if (!atom_meta_type_accepts(arena, formal, argument))
                return false;
            continue;
        }
        if (argument->kind == ATOM_VAR)
            continue;
        Atom *actual = NULL;
        bool known = argument->kind == ATOM_EXPR
            ? he_operand_static_type_at(space, arena, argument, &actual,
                                        depth + 1u)
            : he_value_static_type(space, arena, argument, &actual);
        if (!known)
            return false;
        if (!actual)
            continue;
        if (formal->kind == ATOM_VAR) {
            /* A type variable takes the first type it meets. */
            for (CettaExprIndex j = 1u; j < i; j++)
                if (inline_actual[j - 1u] &&
                    atom_eq(arrow->expr.elems[j], formal) &&
                    !atom_eq(inline_actual[j - 1u], actual))
                    return false;
            inline_actual[i - 1u] = actual;
            continue;
        }
        if (atom_has_vars(formal) || !atom_eq(actual, formal))
            return false;
    }
    return true;
}

/* The type HE's check reads for `operand`, an argument the machine
 * evaluates: its head's declared range, once its own written arguments
 * pass that check (he_operand_arguments_fit).  NULL where that binds
 * nothing (an untyped head, whose arguments HE does not check; if, let,
 * match, case, switch and superpose, whose ranges are a variable or
 * %Undefined%; a %Undefined% or Atom range); false where the range is no
 * single closed type this reading checks, or an argument may not fit. */
static bool he_operand_static_type_at(Space *space, Arena *arena,
                                      Atom *operand, Atom **type,
                                      uint32_t depth) {
    *type = NULL;
    SymbolId head = atom_head_symbol_id(operand);
    if (head == SYMBOL_ID_NONE || depth >= 16u)
        return false;
    /* Rows declaring such a call whole, (: (f 1) T), are read by HE's
     * check before the call's own application: left to the canonical call. */
    HeHeadFacts facts = he_head_facts(space, head);
    if (!facts.no_expression_rows)
        return false;
    if (!facts.declares_type)
        return true;
    if (eval_he_dtt_active() &&
        (head == g_builtin_syms.let || head == g_builtin_syms.let_star))
        return false;
    HeCastAnalysis analysis = {.space = space, .arena = arena};
    Atom *arrow = NULL;
    int declared = he_cast_head_arrow(&analysis, operand->expr.elems[0],
                                      operand->expr.len - 1u, &arrow);
    if (declared <= 0)
        return declared == 0;
    if (!he_operand_arguments_fit(space, arena, operand, arrow, depth))
        return false;
    if (head == g_builtin_syms.if_text || head == g_builtin_syms.let ||
        head == g_builtin_syms.match || head == g_builtin_syms.case_text ||
        head == g_builtin_syms.switch_text || head == g_builtin_syms.superpose)
        return true;
    Atom *range = arrow->expr.elems[arrow->expr.len - 1u];
    if (atom_is_symbol_id(range, g_builtin_syms.undefined_type) ||
        atom_is_symbol_id(range, g_builtin_syms.atom))
        return true;
    if (atom_has_vars(range) || atom_is_meta_type(range))
        return false;
    *type = range;
    return true;
}

static bool he_operand_static_type(Space *space, Arena *arena, Atom *operand,
                                   Atom **type) {
    return he_operand_static_type_at(space, arena, operand, type, 0u);
}

/* HE's typed call over the shared machine (interpreter.rs
 * interpret_expression, check_alternatives, interpret_args): the call is
 * checked by its arguments' types as written, then each argument is
 * evaluated at its formal and its answers cast there, in order, an error
 * being the call's answer.  Where the machine evaluates some arguments of
 * a strict application, this answers, before any of them runs, the formal
 * each is cast at once it returns (petta_machine_cast_argument): a type, a
 * peer argument's slot (a variable) whose value's type is the formal, or
 * NULL; and *defer where HE's check of the written arguments refuses the
 * call or an argument's answers would not meet its formal as a cast at it
 * (he_operand_reading), which leaves the call, as written, to the canonical
 * evaluator.  False for a call this reading does not type. */
static bool he_argument_formals_read(Space *space, Arena *arena,
    Atom *const *call, CettaExprLen length, Atom *const *ready,
    const uint8_t *computed, Atom **formals, uint8_t *batches, bool *defer,
    bool select_peers);

static bool he_machine_argument_formals(void *context, Space *space,
    Arena *arena, Atom *const *call, CettaExprLen length,
    Atom *const *ready, const uint8_t *computed, Atom **formals,
    uint8_t *batches, bool *defer) {
    (void)context;
    return he_argument_formals_read(space, arena, call, length, ready,
        computed, formals, batches, defer, true);
}

static inline bool he_numeric_literal(const Atom *atom) {
    return atom->kind == ATOM_GROUNDED &&
        (atom->ground.gkind == GV_INT || atom->ground.gkind == GV_FLOAT ||
         atom->ground.gkind == GV_BIGINT || atom->ground.gkind == GV_RATIONAL);
}

/* The open tier applies operations to delivered values. It cannot blame a
 * bad computed argument at the value, or correlate an equality's typings
 * across alternatives. Arithmetic produces only numbers on success. A
 * control also has this property if all result positions are literal numbers.
 * Admission still checks the operands, the control and the written call. */
static bool he_open_numeric_result(Space *space, const Atom *term) {
    SymbolId head = atom_head_symbol_id(term);
    if (term->expr.len == 3u && (head == g_builtin_syms.op_plus ||
        head == g_builtin_syms.op_minus || head == g_builtin_syms.op_mul ||
        head == g_builtin_syms.op_div || head == g_builtin_syms.op_mod))
        return he_head_facts(space, head).no_expression_rows;
    if (term->expr.len != 4u || !he_numeric_literal(term->expr.elems[3]))
        return false;
    if (head != g_builtin_syms.match && head != g_builtin_syms.let &&
        !(head == g_builtin_syms.if_text && he_numeric_literal(term->expr.elems[2])))
        return false;
    return he_head_facts(space, head).no_expression_rows;
}

static bool he_open_operation_plain(void *context, Space *space, Atom *expr) {
    (void)context;
    if (!space || !expr || expr->kind != ATOM_EXPR || expr->expr.len != 3u ||
        expr->expr.elems[0]->kind != ATOM_SYMBOL ||
        !he_typed_intrinsic(atom_symbol_current_id(expr->expr.elems[0])))
        return false;
    uint8_t computed[3] = {0u, 0u, 0u};
    Atom *formals[3] = {NULL, NULL, NULL};
    uint8_t batches[3] = {0u, 0u, 0u};
    bool equality = atom_symbol_current_id(expr->expr.elems[0]) == g_builtin_syms.op_eq;
    bool boolean_peer = false;
    for (CettaExprIndex i = 1u; i < 3u; i++) {
        const Atom *argument = expr->expr.elems[i];
        computed[i] = argument->kind == ATOM_EXPR && argument->expr.len != 0u;
        if (computed[i] && !he_open_numeric_result(space, argument)) {
            /* A Boolean literal fixes both formals of equality. Follow
             * the other operand to a comparison. The normal written
             * check below still decides the call, and a stuck operand
             * or class conflict retains the host's diagnostic. */
            const Atom *peer = expr->expr.elems[3u - i];
            size_t steps = 0u;
            if (!equality || peer->kind != ATOM_GROUNDED ||
                peer->ground.gkind != GV_BOOL || atom_is_he_evaluated(peer) ||
                !he_follows_comparison(space, argument, &steps, NULL))
                return false;
            boolean_peer = true;
        }
    }
    if (!computed[1] && !computed[2]) {
        /* No evaluation intervenes between the written check and the
         * operation on these values. The host checks the same operands. */
        return true;
    }
    if (equality && !boolean_peer) {
        for (CettaExprIndex i = 1u; i < 3u; i++)
            if (!computed[i] && !he_numeric_literal(expr->expr.elems[i]))
                return false;
    }
    Arena scratch;
    arena_init_detached(&scratch);
    bool defer = false;
    bool outer = g_he_cast_rows_checked;
    g_he_cast_rows_checked = true;
    bool read = he_argument_formals_read(space, &scratch, expr->expr.elems, 3u,
        expr->expr.elems, computed, formals, batches, &defer, false);
    g_he_cast_rows_checked = outer;
    arena_free(&scratch);
    return read && !defer;
}

/* The range a call of `head` with `arity` arguments declares, where it
 * declares one function type of that arity whose range the check reads (a
 * type other than a variable, %Undefined% and Atom); NULL otherwise.  Kept
 * per program revision and authority, the range copied into the slot. */
typedef struct {
    SpaceTheoryToken program;
    uint64_t authority;
    SymbolId head;
    CettaExprLen arity;
    Atom *range;
    Arena arena;
    bool arena_ready;
} HeRangeMemo;

static _Thread_local HeRangeMemo g_he_range_memo[32];

static Atom *he_call_declared_range(Space *space, Atom *call) {
    SymbolId head = atom_head_symbol_id(call);
    if (head == SYMBOL_ID_NONE)
        return NULL;
    CettaExprLen arity = call->expr.len - 1u;
    uint64_t authority = he_execution_authority_generation();
    HeRangeMemo *slot =
        &g_he_range_memo[((size_t)head * 31u + arity) & 31u];
    if (authority && slot->authority == authority && slot->head == head &&
        slot->arity == arity && slot->program.space == space &&
        space_theory_token_is_current(slot->program))
        return slot->range;

    Arena scratch;
    arena_init_detached(&scratch);
    HeCastAnalysis analysis = {.space = space, .arena = &scratch};
    Atom *range = NULL;
    int found = he_cast_head_range(&analysis, call->expr.elems[0], arity,
                                   &range);
    if (found <= 0 || !range || range->kind == ATOM_VAR ||
        atom_is_symbol_id(range, g_builtin_syms.undefined_type) ||
        atom_is_symbol_id(range, g_builtin_syms.atom))
        range = NULL;
    if (slot->arena_ready)
        arena_free(&slot->arena);
    arena_init(&slot->arena);
    slot->arena_ready = true;
    slot->range = range ? he_kept_type(&slot->arena, range) : NULL;
    arena_free(&scratch);
    if (range && !slot->range) {
        slot->authority = 0u;
        eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
        return NULL;
    }
    slot->program = space_theory_token(space);
    slot->authority = authority;
    slot->head = head;
    slot->arity = arity;
    return slot->range;
}

/* How many function types `head` declares at `arity`, with the one in
 * *single when there is one.  Kept per program revision and authority,
 * the signature copied into the slot; *single is the slot's, valid until
 * the next call. */
typedef struct {
    SpaceTheoryToken program;
    uint64_t authority;
    SymbolId head;
    CettaExprLen arity;
    uint32_t signatures;
    Atom *single;
    /* Of the one signature: the argument places (bit i for place i, the
     * first 31) whose formal may refuse a written argument (not Atom, not
     * %Undefined%, not a variable no other formal shares), and those whose
     * formal is SpaceType. */
    uint32_t written_mask;
    uint32_t space_mask;
    /* The class of each of the first eight formals (HeFormalClass), read
     * per call without comparing symbols; complete where the arity is at
     * most eight. */
    uint8_t classes[8];
    bool classes_complete;
    Arena arena;
    bool arena_ready;
} HeAritySignatures;

/* What a written argument must be to fit a formal without inference. */
typedef enum {
    HE_FORMAL_SKIP,       /* Atom, %Undefined%, a variable no formal shares */
    HE_FORMAL_NUMBER,
    HE_FORMAL_STRING,
    HE_FORMAL_BOOL,
    HE_FORMAL_SPACE,      /* SpaceType */
    HE_FORMAL_EXPRESSION,
    HE_FORMAL_SYMBOL,
    HE_FORMAL_GROUNDED,
    HE_FORMAL_VARIABLE,
    HE_FORMAL_OTHER,
} HeFormalClass;

static bool he_atom_has_var_id(const Atom *atom, VarId id);
static _Thread_local HeAritySignatures g_he_arity_signatures[256];
/* The masks of the signature the last lookup returned (HeAritySignatures). */
static _Thread_local uint32_t g_he_arity_last_written_mask;
static _Thread_local const HeAritySignatures *g_he_arity_last_slot;
static _Thread_local uint32_t g_he_arity_last_space_mask;
static uint32_t he_arity_last_space_mask(void) {
    return g_he_arity_last_space_mask;
}

static uint32_t he_head_arity_signatures(Space *space, SymbolId head,
                                         CettaExprLen arity, Atom **single) {
    *single = NULL;
    if (head == SYMBOL_ID_NONE)
        return 0u;
    uint64_t authority = he_execution_authority_generation();
    HeAritySignatures *slot = &g_he_arity_signatures[
        ((uint64_t)head * UINT64_C(0x9E3779B97F4A7C15) +
         (uint64_t)arity * UINT64_C(0xBF58476D1CE4E5B9)) >> 56];
    if (!(authority && slot->authority == authority && slot->head == head &&
          slot->arity == arity && slot->program.space == space &&
          space_theory_token_is_current(slot->program))) {
        Arena scratch;
        arena_init_detached(&scratch);
        Atom **types = NULL;
        uint32_t count;
        if (!he_read_head_types(space, &scratch, head, &types, &count)) {
            arena_free(&scratch);
            goto incomplete;
        }
        uint32_t signatures = 0u;
        Atom *found = NULL;
        for (uint32_t i = 0u; i < count; i++) {
            if (types[i] && is_function_type(types[i]) &&
                get_function_arg_count(types[i]) == arity) {
                signatures++;
                found = types[i];
            }
        }
        free(types);
        if (slot->arena_ready)
            arena_free(&slot->arena);
        slot->authority = 0u;
        arena_init(&slot->arena);
        slot->arena_ready = true;
        slot->single = signatures == 1u
            ? he_kept_type(&slot->arena, found) : NULL;
        arena_free(&scratch);
        if (signatures == 1u && !slot->single) goto incomplete;
        slot->written_mask = 0u;
        slot->space_mask = 0u;
        SymbolId space_type = atom_symbol_literal_id("SpaceType");
        for (CettaExprIndex i = 1u; slot->single && i < arity + 1u && i < 32u;
             i++) {
            Atom *formal = slot->single->expr.elems[i];
            if (atom_is_symbol_id(formal, space_type))
                slot->space_mask |= UINT32_C(1) << i;
            if (atom_is_symbol_id(formal, g_builtin_syms.atom) ||
                atom_is_symbol_id(formal, g_builtin_syms.undefined_type))
                continue;
            bool shared = false;
            if (formal->kind == ATOM_VAR)
                for (CettaExprIndex j = 1u; !shared && j < arity + 1u; j++)
                    shared = j != i && he_atom_has_var_id(
                        slot->single->expr.elems[j], formal->var_id);
            if (formal->kind != ATOM_VAR || shared)
                slot->written_mask |= UINT32_C(1) << i;
        }
        /* Places past the bitmap are always read. */
        if (slot->single && arity >= 32u)
            slot->written_mask = UINT32_MAX;
        slot->classes_complete = slot->single && arity <= 8u;
        const HeLiteralTypeIds *literal = he_literal_type_ids();
        for (CettaExprIndex i = 1u; slot->single && i <= arity && i <= 8u;
             i++) {
            Atom *formal = slot->single->expr.elems[i];
            HeFormalClass cls = HE_FORMAL_OTHER;
            SymbolId id = formal->kind == ATOM_SYMBOL
                ? atom_symbol_current_id(formal) : SYMBOL_ID_NONE;
            if (!(slot->written_mask & (UINT32_C(1) << i)))
                cls = HE_FORMAL_SKIP;
            else if (id == SYMBOL_ID_NONE)
                cls = HE_FORMAL_OTHER;
            else if (id == literal->number)
                cls = HE_FORMAL_NUMBER;
            else if (id == literal->string)
                cls = HE_FORMAL_STRING;
            else if (id == literal->boolean)
                cls = HE_FORMAL_BOOL;
            else if (id == space_type)
                cls = HE_FORMAL_SPACE;
            else if (id == g_builtin_syms.expression)
                cls = HE_FORMAL_EXPRESSION;
            else if (id == g_builtin_syms.symbol)
                cls = HE_FORMAL_SYMBOL;
            else if (id == g_builtin_syms.grounded)
                cls = HE_FORMAL_GROUNDED;
            else if (id == g_builtin_syms.variable)
                cls = HE_FORMAL_VARIABLE;
            slot->classes[i - 1u] = (uint8_t)cls;
        }
        if (cetta_native_memory_failed && cetta_native_memory_failed()) goto incomplete;
        slot->signatures = signatures;
        slot->program = space_theory_token(space);
        slot->authority = authority;
        slot->head = head;
        slot->arity = arity;
    }
    *single = slot->single;
    g_he_arity_last_written_mask = slot->written_mask;
    g_he_arity_last_space_mask = slot->space_mask;
    g_he_arity_last_slot = slot;
    return slot->signatures;
incomplete:
    /* A refused lookup cannot certify absence or publish a partial plan. */
    g_he_arity_last_written_mask = 0u;
    g_he_arity_last_space_mask = 0u;
    g_he_arity_last_slot = NULL;
    eval_mark_incomplete(CETTA_EVAL_INCOMPLETE_CAPACITY);
    return 0u;
}

static bool he_atom_has_var_id(const Atom *atom, VarId id) {
    if (!atom)
        return false;
    if (atom->kind == ATOM_VAR)
        return var_id_eq(atom->var_id, id);
    if (atom->kind != ATOM_EXPR)
        return false;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
        if (he_atom_has_var_id(atom->expr.elems[i], id))
            return true;
    return false;
}

/* A native library head can have user-declared alternatives. Check
 * them before calling the native, retaining the refusals only if none
 * applies. Select the same overloads as both dispatch drivers. */
static bool he_library_signatures_refused(Space *space, Arena *arena,
    Atom *call, Atom *expected, int fuel, const Bindings *env,
    OutcomeSet *os, Atom *single) {
    SymbolId head = atom_head_symbol_id(call);
    /* The ordinary dispatcher already combines a tuple branch and
     * rejected signatures. Only native projections and state creation
     * implement that branch here instead of running the library body. */
    if (head != g_builtin_syms.car_atom && head != g_builtin_syms.cdr_atom &&
        head != g_builtin_syms.new_state && he_head_value_typed(space, head))
        return false;
    bool many = !single || (he_head_errors_beside(space, head) &&
                            !he_grounded_operation(head));
    Atom **types = NULL;
    uint32_t count = many
        ? eval_get_atom_types_profiled(space, arena, call->expr.elems[0], &types)
        : 1u;
    ApplicabilityErrors errors;
    applicability_errors_init(&errors);
    bool applies = false;
    for (uint32_t i = 0u; i < count && !applies; i++) {
        Atom *type = many ? types[i] : single;
        if (!is_function_type(type))
            continue;
        if (get_function_arg_count(type) != expr_nargs(call)) {
            if (builtin_other_arity(head, expr_nargs(call), type))
                continue;
            applicability_errors_push(&errors, atom_error(arena, call,
                atom_symbol(arena, "IncorrectNumberOfArguments")));
            continue;
        }
        Atom *fresh = cetta_instantiate_frame_syntax(arena, type);
        ApplicabilityTypes contracts;
        applicability_types_init(&contracts);
        applies = check_function_applicable(call, fresh,
            expected ? expected : atom_undefined_type(arena), space, arena, fuel,
            false, &errors, &contracts, NULL);
        applicability_types_free(&contracts);
    }
    free(types);
    for (uint32_t i = 0u; !applies && i < errors.len; i++)
        ai_publish_error(arena, os, ai_type_diagnostic(arena, errors.items[i]), env);
    bool refused = !applies && errors.len;
    applicability_errors_free(&errors);
    return refused;
}

static bool he_call_range_refuses(Space *space, Arena *arena, Atom *call,
                                  Atom *expected, int fuel,
                                  const Bindings *env, OutcomeSet *os) {
    if (!space || !call || call->kind != ATOM_EXPR || call->expr.len == 0u ||
        !expected || expected->kind == ATOM_VAR ||
        atom_is_symbol_id(expected, g_builtin_syms.undefined_type) ||
        atom_is_symbol_id(expected, g_builtin_syms.atom))
        return false;
    SymbolId head = atom_head_symbol_id(call);
    Atom *range = he_call_declared_range(space, call);
    Atom *signature = NULL;
    if (range && atom_has_vars(range)) {
        /* A range with variables is what the arguments make of them
         * (change-state!'s (StateMonad $t)): only the full check, which
         * reads the arguments first, decides it. */
        if (he_head_arity_signatures(space, head, call->expr.len - 1u,
                                     &signature) != 1u || !signature)
            return false;
    } else if (range) {
        if (atom_eq(range, expected))
            return false;
        BindingsBuilder builder;
        Bindings empty;
        bindings_init(&empty);
        if (!bindings_builder_init(&builder, &empty))
            return false;
        bool meets = he_type_refine_builder(range, expected, &builder, arena);
        bindings_builder_free(&builder);
        if (meets)
            return false;
        if (he_head_arity_signatures(space, head, call->expr.len - 1u,
                                     &signature) != 1u || !signature)
            return false;
    } else {
        /* A range that is a variable the domain binds is the type the
         * arguments give it (get-state's (-> (StateMonad $t) $t)); one the
         * domain does not bind meets every type. */
        if (head == SYMBOL_ID_NONE ||
            he_head_arity_signatures(space, head, call->expr.len - 1u,
                                     &signature) != 1u || !signature)
            return false;
        Atom *declared = signature->expr.elems[signature->expr.len - 1u];
        bool bound = false;
        for (CettaExprIndex i = 1u; declared->kind == ATOM_VAR && !bound &&
             i + 1u < signature->expr.len; i++)
            bound = he_atom_has_var_id(signature->expr.elems[i],
                                       declared->var_id);
        if (!bound)
            return false;
    }
    return he_library_signatures_refused(space, arena, call, expected,
                                          fuel, env, os, signature);
}

/* Whether a written argument has a typing HE reads before its call runs
 * (types.rs get_atom_types): a grounded value, a declared symbol, or an
 * expression whose head is typed or which a row types whole.  A variable, an
 * undeclared symbol and a tuple of an undeclared head have none
 * (%Undefined%), which every formal admits. */
static bool he_written_argument_typed(Space *space, Atom *argument) {
    switch (argument->kind) {
    case ATOM_VAR:
        return false;
    case ATOM_SYMBOL:
        return he_head_facts(space,
            atom_symbol_current_id(argument)).declares_type;
    case ATOM_EXPR: {
        if (argument->expr.len == 0u)
            return false;
        SymbolId head = atom_head_symbol_id(argument);
        if (head == SYMBOL_ID_NONE)
            return true;
        HeHeadFacts facts = he_head_facts(space, head);
        return facts.function_typed || facts.value_typed ||
            !facts.no_expression_rows;
    }
    default:
        return true;
    }
}

/* Whether `formal`'s variable `var` occurs in another formal of `signature`
 * than the one at `index`: the arguments there then decide it together. */
static bool he_formal_variable_shared(Atom *signature, CettaExprIndex index,
                                      Atom *formal) {
    for (CettaExprIndex j = 1u; j + 1u < signature->expr.len; j++) {
        if (j == index)
            continue;
        Atom *other = signature->expr.elems[j];
        if (formal->kind == ATOM_VAR
                ? he_atom_has_var_id(other, formal->var_id)
                : atom_has_vars(other))
            return true;
    }
    return false;
}

/* Whether the written check of a call with `signature` may refuse its
 * argument at `index` (interpreter.rs check_if_function_type_is_applicable):
 * a typed argument at a formal it need not fit.  A variable formal no other
 * formal shares fits every argument, as do Atom and %Undefined%; a meta-type
 * fits an argument of that kind; a literal fits its own literal type. */
static bool he_written_argument_may_refuse(Space *space, Atom *signature,
                                           CettaExprIndex index,
                                           Atom *argument) {
    Atom *formal = signature->expr.elems[index];
    if (argument->kind == ATOM_VAR ||
        atom_is_symbol_id(formal, g_builtin_syms.undefined_type) ||
        atom_is_symbol_id(formal, g_builtin_syms.atom))
        return false;
    if (formal->kind == ATOM_VAR)
        return he_formal_variable_shared(signature, index, formal) &&
            he_written_argument_typed(space, argument);
    if (atom_is_symbol_id(formal, g_builtin_syms.expression))
        return argument->kind != ATOM_EXPR;
    if (atom_is_symbol_id(formal, g_builtin_syms.symbol))
        return argument->kind != ATOM_SYMBOL;
    if (atom_is_symbol_id(formal, g_builtin_syms.grounded))
        return argument->kind != ATOM_GROUNDED;
    if (atom_is_symbol_id(formal, g_builtin_syms.variable))
        return true;
    if (argument->kind == ATOM_GROUNDED && he_value_checked_formal(formal))
        return !he_value_fits_literal_formal(argument, formal);
    /* A grounded value at a formal its type meets, where no other formal
     * shares the formal's variables. */
    if (argument->kind == ATOM_GROUNDED &&
        (!atom_has_vars(formal) ||
         !he_formal_variable_shared(signature, index, formal))) {
        Arena scratch;
        arena_init_detached(&scratch);
        Atom *type = get_grounded_type(&scratch, argument);
        bool fits;
        if (atom_has_vars(formal)) {
            Bindings unifier;
            bindings_init(&unifier);
            fits = type && match_atoms(formal, type, &unifier, &scratch);
            bindings_free(&unifier);
        } else {
            fits = type && atom_eq(type, formal);
        }
        arena_free(&scratch);
        if (fits)
            return false;
    }
    return he_written_argument_typed(space, argument);
}

/* A written argument's type as HE's check reads it, where it is read
 * without inference: HE_WRITTEN_UNDEFINED where it has none (a variable, an
 * undeclared symbol, a tuple of an undeclared head), HE_WRITTEN_TYPE with
 * the type of a literal or a space, or the range of its head's one
 * signature where that signature's own check is so decided; otherwise
 * HE_WRITTEN_UNKNOWN, which the full check decides. */
typedef enum {
    HE_WRITTEN_UNKNOWN,
    HE_WRITTEN_UNDEFINED,
    HE_WRITTEN_TYPE,
} HeWrittenType;

typedef struct {
    VarId vars[8];
    Atom *types[8];
    uint32_t len;
    StateCellSnapshot snapshots[4];
    uint32_t held;
} HeWrittenUnifier;

/* The canonical atoms of the literal types and SpaceType, kept per symbol
 * table. */
typedef struct {
    const SymbolTable *table;
    uint64_t instance;
    Atom *number, *string, *boolean, *space;
} HeWrittenTypeAtoms;

static const HeWrittenTypeAtoms *he_written_type_atoms(void) {
    static _Thread_local HeWrittenTypeAtoms atoms = {0};
    if (!g_symbols)
        return &atoms;
    uint64_t instance = symbol_table_instance_id(g_symbols);
    if (atoms.table != g_symbols || atoms.instance != instance) {
        const HeLiteralTypeIds *ids = he_literal_type_ids();
        atoms.table = g_symbols;
        atoms.instance = instance;
        atoms.number = atom_symbol_canonical(ids->number);
        atoms.string = atom_symbol_canonical(ids->string);
        atoms.boolean = atom_symbol_canonical(ids->boolean);
        atoms.space = atom_symbol_canonical(atom_symbol_literal_id("SpaceType"));
    }
    return &atoms;
}

static Atom *he_written_grounded_type(Atom *value) {
    const HeWrittenTypeAtoms *atoms = he_written_type_atoms();
    switch (value->ground.gkind) {
    case GV_INT: case GV_FLOAT: case GV_BIGINT: case GV_RATIONAL:
        return atoms->number;
    case GV_STRING:
        return atoms->string;
    case GV_BOOL:
        return atoms->boolean;
    case GV_SPACE:
        return eval_current_language_id() == CETTA_LANGUAGE_HE &&
                !eval_current_profile_enables_cetta_extensions()
            ? atoms->space : NULL;
    default:
        return NULL;
    }
}

/* One-way match of a formal against a ground type, %Undefined% meeting
 * anything (match_types); false where the table is full. */
static bool he_written_match(HeWrittenUnifier *unifier, Atom *formal,
                             Atom *type) {
    if (atom_is_symbol_id(type, g_builtin_syms.undefined_type) ||
        atom_is_symbol_id(formal, g_builtin_syms.undefined_type))
        return true;
    if (formal->kind == ATOM_VAR) {
        for (uint32_t i = 0u; i < unifier->len; i++)
            if (var_id_eq(unifier->vars[i], formal->var_id))
                return atom_is_symbol_id(unifier->types[i],
                                         g_builtin_syms.undefined_type) ||
                    atom_eq(unifier->types[i], type);
        if (unifier->len == 8u)
            return false;
        unifier->vars[unifier->len] = formal->var_id;
        unifier->types[unifier->len++] = type;
        return true;
    }
    if (formal->kind == ATOM_EXPR) {
        if (type->kind != ATOM_EXPR || type->expr.len != formal->expr.len)
            return false;
        for (CettaExprIndex i = 0u; i < formal->expr.len; i++)
            if (!he_written_match(unifier, formal->expr.elems[i],
                                  type->expr.elems[i]))
                return false;
        return true;
    }
    return atom_eq(formal, type);
}

static bool he_written_call_fits(Space *space, Atom *call, Atom *signature,
                                 uint32_t mask, uint32_t depth);

static HeWrittenType he_written_type(Space *space, Atom *argument,
                                     uint32_t depth, Atom **type) {
    *type = NULL;
    switch (argument->kind) {
    case ATOM_VAR:
        return HE_WRITTEN_UNDEFINED;
    case ATOM_GROUNDED:
        *type = he_written_grounded_type(argument);
        return *type ? HE_WRITTEN_TYPE : HE_WRITTEN_UNKNOWN;
    case ATOM_SYMBOL: {
        /* A token HE's reader replaces by its value is that value. */
        Atom *bound = registry_lookup_atom(argument);
        if (bound && bound->kind == ATOM_GROUNDED) {
            *type = he_written_grounded_type(bound);
            return *type ? HE_WRITTEN_TYPE : HE_WRITTEN_UNKNOWN;
        }
        if (bound)
            return HE_WRITTEN_UNKNOWN;
        return he_head_facts(space, atom_symbol_current_id(argument))
                .declares_type ? HE_WRITTEN_UNKNOWN : HE_WRITTEN_UNDEFINED;
    }
    case ATOM_EXPR: {
        if (argument->expr.len == 0u)
            return HE_WRITTEN_UNDEFINED;
        SymbolId head = atom_head_symbol_id(argument);
        if (head == SYMBOL_ID_NONE)
            return HE_WRITTEN_UNKNOWN;
        HeHeadFacts facts = he_head_facts(space, head);
        if (facts.value_typed || !facts.no_expression_rows)
            return HE_WRITTEN_UNKNOWN;
        if (!facts.function_typed)
            return HE_WRITTEN_UNDEFINED;
        Atom *signature = NULL;
        if ((facts.several_functions &&
             !symbol_id_is_builtin_for(head, eval_current_language_id())) ||
            he_head_arity_signatures(space, head, argument->expr.len - 1u,
                                     &signature) != 1u || !signature)
            return HE_WRITTEN_UNKNOWN;
        uint32_t mask = g_he_arity_last_written_mask;
        Atom *range = signature->expr.elems[signature->expr.len - 1u];
        if (atom_has_vars(range) ||
            !he_written_call_fits(space, argument, signature, mask, depth + 1u))
            return HE_WRITTEN_UNKNOWN;
        *type = range;
        return HE_WRITTEN_TYPE;
    }
    default:
        return HE_WRITTEN_UNKNOWN;
    }
}

/* Whether HE's check of a call with `signature` admits its written
 * arguments, decided without inference (he_written_type): false where that
 * is not so decided, which the full check then decides. */
static bool he_written_call_fits(Space *space, Atom *call, Atom *signature,
                                 uint32_t mask, uint32_t depth) {
    if (depth > 4u || call->expr.len != signature->expr.len - 1u)
        return false;
    HeWrittenUnifier unifier = {.len = 0u, .held = 0u};
    bool fits = true;
    for (CettaExprIndex i = 1u; fits && i < call->expr.len; i++) {
        if (i < 32u && !(mask & (UINT32_C(1) << i)))
            continue;
        Atom *argument = call->expr.elems[i];
        Atom *formal = signature->expr.elems[i];
        if (atom_is_symbol_id(formal, g_builtin_syms.atom) ||
            atom_is_symbol_id(formal, g_builtin_syms.undefined_type))
            continue;
        if (atom_is_symbol_id(formal, g_builtin_syms.expression)) {
            fits = argument->kind == ATOM_EXPR;
            continue;
        }
        if (atom_is_symbol_id(formal, g_builtin_syms.symbol)) {
            fits = argument->kind == ATOM_SYMBOL;
            continue;
        }
        if (atom_is_symbol_id(formal, g_builtin_syms.grounded)) {
            fits = argument->kind == ATOM_GROUNDED;
            continue;
        }
        if (atom_is_symbol_id(formal, g_builtin_syms.variable)) {
            fits = argument->kind == ATOM_VAR;
            continue;
        }
        /* A state is (StateMonad τ), τ its value's type. */
        if (argument->kind == ATOM_GROUNDED &&
            argument->ground.gkind == GV_STATE && formal->kind == ATOM_EXPR &&
            formal->expr.len == 2u &&
            atom_is_symbol(formal->expr.elems[0], "StateMonad")) {
            StateCell *cell = (StateCell *)argument->ground.ptr;
            Atom *content = NULL;
            if (unifier.held < 4u &&
                state_cell_snapshot_acquire(cell,
                                            &unifier.snapshots[unifier.held])) {
                content = unifier.snapshots[unifier.held++].content_type;
            } else {
                fits = false;
                continue;
            }
            fits = !content || he_written_match(&unifier,
                formal->expr.elems[1], content);
            continue;
        }
        /* A literal at a literal formal fits by its kind. */
        if (argument->kind == ATOM_GROUNDED && he_value_checked_formal(formal)) {
            fits = he_value_fits_literal_formal(argument, formal);
            continue;
        }
        Atom *type = NULL;
        HeWrittenType kind = he_written_type(space, argument, depth, &type);
        fits = kind == HE_WRITTEN_UNDEFINED ||
            (kind == HE_WRITTEN_TYPE &&
             he_written_match(&unifier, formal, type));
    }
    for (uint32_t i = 0u; i < unifier.held; i++)
        state_cell_snapshot_release(&unifier.snapshots[i]);
    return fits;
}

/* Whether HE's check of a library operation's call refuses its written
 * arguments, which it reads before the operation runs and before any of
 * them is evaluated (check_if_function_type_is_applicable): where an
 * argument may be refused, the full check publishes the call's errors,
 * arguments before range. */
static bool he_call_arguments_refused(Space *space, Arena *arena, Atom *call,
                                      Atom *expected, int fuel,
                                      const Bindings *env, OutcomeSet *os) {
    SymbolId head = atom_head_symbol_id(call);
    if (head == SYMBOL_ID_NONE || call->expr.len < 2u ||
        !symbol_id_is_builtin_for(head, eval_current_language_id()))
        return false;
    Atom *signature = NULL;
    uint32_t count = he_head_arity_signatures(space, head, expr_nargs(call), &signature);
    if (count > 1u)
        return he_library_signatures_refused(space, arena, call, expected,
                                              fuel, env, os, NULL);
    if (!signature)
        return false;
    /* Only an argument at a formal that may refuse it is read. */
    uint32_t mask = g_he_arity_last_written_mask;
    const HeAritySignatures *plan = g_he_arity_last_slot;
    /* Each argument plainly of its formal's class (a variable; a literal of
     * the literal type; a space; an atom of the meta-type) fits: nothing
     * the check reads can refuse the call. */
    if (plan && plan->classes_complete) {
        bool plain = true;
        for (CettaExprIndex i = 1u; plain && i < call->expr.len; i++) {
            Atom *argument = call->expr.elems[i];
            if (argument->kind == ATOM_VAR)
                continue;
            switch ((HeFormalClass)plan->classes[i - 1u]) {
            case HE_FORMAL_SKIP:
                break;
            case HE_FORMAL_NUMBER:
                plain = argument->kind == ATOM_GROUNDED &&
                    (argument->ground.gkind == GV_INT ||
                     argument->ground.gkind == GV_FLOAT ||
                     argument->ground.gkind == GV_BIGINT ||
                     argument->ground.gkind == GV_RATIONAL);
                break;
            case HE_FORMAL_STRING:
                plain = argument->kind == ATOM_GROUNDED &&
                    argument->ground.gkind == GV_STRING;
                break;
            case HE_FORMAL_BOOL:
                plain = (argument->kind == ATOM_GROUNDED &&
                         argument->ground.gkind == GV_BOOL) ||
                    is_true_atom(argument) || is_false_atom(argument);
                break;
            case HE_FORMAL_SPACE:
                plain = argument->kind == ATOM_GROUNDED &&
                    argument->ground.gkind == GV_SPACE;
                break;
            case HE_FORMAL_EXPRESSION:
                plain = argument->kind == ATOM_EXPR;
                break;
            case HE_FORMAL_SYMBOL:
                plain = argument->kind == ATOM_SYMBOL;
                break;
            case HE_FORMAL_GROUNDED:
                plain = argument->kind == ATOM_GROUNDED;
                break;
            default:
                plain = false;
                break;
            }
        }
        if (plain)
            return false;
    }
    bool candidate = false;
    for (CettaExprIndex i = 1u; !candidate && i < call->expr.len; i++)
        candidate = (i >= 32u || (mask & (UINT32_C(1) << i))) &&
            call->expr.elems[i]->kind != ATOM_VAR;
    if (!candidate)
        return false;
    /* Arguments whose types are read without inference and fit: the check
     * admits the call (he-dtt's dependent signatures take the full check). */
    if (!eval_he_dtt_active() &&
        he_written_call_fits(space, call, signature, mask, 0u))
        return false;
    /* Grounded values at formals that share variables are decided
     * together: their types meet their formals under one binding. */
    bool may_refuse = false, joint = false;
    for (CettaExprIndex i = 1u; !may_refuse && i < call->expr.len; i++) {
        Atom *argument = call->expr.elems[i];
        Atom *formal = signature->expr.elems[i];
        if (argument->kind == ATOM_GROUNDED && atom_has_vars(formal) &&
            he_formal_variable_shared(signature, i, formal)) {
            joint = true;
            continue;
        }
        may_refuse = he_written_argument_may_refuse(space, signature, i,
                                                    argument);
    }
    if (!may_refuse && joint) {
        Arena scratch;
        arena_init_detached(&scratch);
        Bindings unifier;
        bindings_init(&unifier);
        for (CettaExprIndex i = 1u; !may_refuse && i < call->expr.len; i++) {
            Atom *argument = call->expr.elems[i];
            Atom *formal = signature->expr.elems[i];
            if (argument->kind != ATOM_GROUNDED || !atom_has_vars(formal))
                continue;
            Atom *type = get_grounded_type(&scratch, argument);
            may_refuse = !type ||
                atom_is_symbol_id(type, g_builtin_syms.undefined_type) ||
                !match_atoms(formal, type, &unifier, &scratch);
        }
        bindings_free(&unifier);
        arena_free(&scratch);
    }
    return may_refuse && he_library_signatures_refused(space, arena, call,
        expected, fuel, env, os, signature);
}

/* Inspect only retained images. No pointer into one escapes the test. */
static bool he_state_accepts_literal(Atom *reference, Atom *literal) {
    StateCellSnapshot snapshot;
    if (!reference || !state_cell_snapshot_acquire(reference->ground.ptr, &snapshot))
        return false;
    bool fits = he_value_checked_formal(snapshot.content_type) &&
        he_value_fits_literal_formal(literal, snapshot.content_type);
    state_cell_snapshot_release(&snapshot);
    return fits;
}

/* State contents can also be stored syntax. Only a numeric value in
 * a Number cell proves a numeric read. */
static bool he_state_number(Atom *reference) {
    StateCellSnapshot snapshot;
    if (!reference || !state_cell_snapshot_acquire(reference->ground.ptr, &snapshot))
        return false;
    bool fits = snapshot.content_type &&
        atom_is_symbol_id(snapshot.content_type, he_literal_type_ids()->number) &&
        snapshot.value && he_numeric_literal(snapshot.value);
    state_cell_snapshot_release(&snapshot);
    return fits;
}

static bool he_number_operand(Space *s, Atom *operand) {
    if (he_numeric_literal(operand))
        return true;
    if (operand->kind != ATOM_EXPR || operand->expr.len != 2u)
        return false;
    SymbolId head = atom_head_symbol_id(operand);
    return ((head == g_builtin_syms.get_state &&
             he_state_number(he_known_state_reference(s, expr_arg(operand, 0u)))) ||
            (head == g_builtin_syms.size_atom &&
             expr_arg(operand, 0u)->kind == ATOM_EXPR)) &&
        he_head_facts(s, head).no_expression_rows;
}

/* A projection with range %Undefined% passes the written Number
 * check. Its element is still evaluated at Number by he_library_answer.
 * Do not use this proof for the actual type of an equality peer. */
static bool he_number_formal_fits(Space *s, Atom *arg) {
    if (he_number_operand(s, arg))
        return true;
    if (!expr_head_is_id(arg, g_builtin_syms.car_atom) || arg->expr.len != 2u ||
        expr_arg(arg, 0u)->kind != ATOM_EXPR || !(cetta_he_prelude_shapes(s) & HE_LIBRARY_CAR))
        return false;
    HeHeadFacts facts = he_head_facts(s, g_builtin_syms.car_atom);
    return !facts.several_functions && !facts.value_typed && facts.no_expression_rows;
}

static bool he_numeric_order(SymbolId head) {
    return head == g_builtin_syms.op_lt || head == g_builtin_syms.op_gt ||
        head == g_builtin_syms.op_le || head == g_builtin_syms.op_ge;
}

/* In a list emptiness test one side fixes no type and the numeric
 * head of the other is data. Leave a possibly ill-typed application
 * to the full written check even if its peer is empty. */
static bool he_equality_arguments_fit(Space *s, Atom *condition) {
    if (!expr_head_is_id(condition, g_builtin_syms.op_eq) ||
        condition->expr.len != 3u)
        return false;
    Atom *x = expr_arg(condition, 0u), *y = expr_arg(condition, 1u);
    if ((x->kind == ATOM_EXPR && !x->expr.len) ||
        (y->kind == ATOM_EXPR && !y->expr.len)) {
        Atom *other = x->kind == ATOM_EXPR && !x->expr.len ? y : x;
        return other->kind != ATOM_EXPR || !other->expr.len ||
            he_numeric_literal(other->expr.elems[0]);
    }
    return he_number_operand(s, x) && he_number_operand(s, y);
}

/* Both state arguments must agree before the host may take over.
 * A grounded numeric operation checks its operands and produces a
 * number or a failure, which the direct adapter also propagates. */
static bool he_ready_state_write(Space *s, Atom *call) {
    Atom *ref = he_known_state_reference(s, expr_arg(call, 0u));
    Atom *rhs = expr_arg(call, 1u);
    if (!ref)
        return false;
    if (rhs->kind != ATOM_EXPR)
        return rhs->kind == ATOM_GROUNDED && he_state_accepts_literal(ref, rhs);
    if (rhs->expr.len != 3u || !he_state_number(ref))
        return false;
    SymbolId head = atom_head_symbol_id(rhs);
    return he_intrinsic_typing(head) == HE_INTRINSIC_NUMBERS &&
        !he_numeric_order(head) && he_head_facts(s, head).no_expression_rows &&
        he_number_operand(s, expr_arg(rhs, 0u)) &&
        he_number_operand(s, expr_arg(rhs, 1u));
}

/* HE_GROUNDED_TYPES supplies grounded signatures even in a space with
 * additional type rows (get_annotated_types). At an open demand a space
 * value followed by Atom arguments is ready: a payload expression is
 * data and cannot require a second pass for computed space arguments. */
static inline bool he_library_call_fits(Space *space, SymbolId head,
    CettaExprLen arity, Atom *call, Atom *expected) {
    bool open = !expected || atom_is_symbol_id(expected, g_builtin_syms.undefined_type);
    if (!arity)
        return open;
    Atom **parts = call->expr.elems;
    Atom *first = parts[1];
    if (open && first->kind == ATOM_GROUNDED && first->ground.gkind == GV_SPACE &&
        ((arity == 2u && (head == g_builtin_syms.add_atom ||
                          head == g_builtin_syms.remove_atom ||
                          head == g_builtin_syms.get_type_space)) ||
         (arity == 1u && head == g_builtin_syms.get_atoms) ||
         (arity == 3u && head == g_builtin_syms.match)))
        return true;
    if (arity == 1u && first->kind == ATOM_EXPR) {
        if (head == g_builtin_syms.car_atom)
            return (cetta_he_prelude_shapes(space) & HE_LIBRARY_CAR) != 0u;
        if (head == g_builtin_syms.cdr_atom &&
            (open || atom_is_symbol_id(expected, g_builtin_syms.expression)))
            return (cetta_he_prelude_shapes(space) & HE_LIBRARY_CDR) != 0u;
        if (head == g_builtin_syms.size_atom)
            return open || atom_is_symbol_id(expected, he_literal_type_ids()->number);
    }
    if (head == g_builtin_syms.get_state && arity == 1u) {
        Atom *ref = he_known_state_reference(space, first);
        return ref && (open ||
            (atom_is_symbol_id(expected, he_literal_type_ids()->number) &&
             he_state_number(ref)));
    }
    if (open && head == g_builtin_syms.change_state_bang && arity == 2u)
        return he_ready_state_write(space, call);
    if (head == g_builtin_syms.op_eq && arity == 2u &&
        (open || atom_is_symbol_id(expected, he_literal_type_ids()->boolean)))
        return he_equality_arguments_fit(space, call);
    if (arity == 2u && he_intrinsic_typing(head) == HE_INTRINSIC_NUMBERS &&
        he_number_formal_fits(space, first) && he_number_formal_fits(space, parts[2])) {
        bool order = he_numeric_order(head);
        return open || atom_is_symbol_id(expected, order
            ? he_literal_type_ids()->boolean : he_literal_type_ids()->number);
    }
    if (!open)
        return false;
    if (head == g_builtin_syms.bind_bang && arity == 2u)
        return first->kind == ATOM_SYMBOL;
    if (head == g_builtin_syms.once && arity == 1u)
        return (cetta_he_prelude_shapes(space) & HE_LIBRARY_ONCE) != 0u;
    if (head == g_builtin_syms.let && arity == 3u)
        return (cetta_he_prelude_shapes(space) & HE_LIBRARY_LET) != 0u;
    if (head == g_builtin_syms.foldl_atom_in_space && arity == 6u &&
        first->kind == ATOM_EXPR && parts[3]->kind == ATOM_VAR &&
        parts[4]->kind == ATOM_VAR &&
        expr_head_is_id(parts[6], g_builtin_syms.context_space) && !expr_nargs(parts[6])) {
        unsigned both = HE_LIBRARY_FOLD | HE_LIBRARY_CONTEXT;
        return (cetta_he_prelude_shapes(space) & both) == both;
    }
    /* Only builtins have a written-argument or space pass here. */
    return !symbol_id_is_builtin_for(head, eval_current_language_id());
}

/* HE's check of a library operation's call before it runs: its written
 * arguments, then its range at the type it is evaluated at. */
static bool he_call_refuses(Space *space, Arena *arena, Atom *call,
                            Atom *expected, int fuel, const Bindings *env,
                            OutcomeSet *os) {
    if (!space || !call || call->kind != ATOM_EXPR || call->expr.len == 0u)
        return false;
    bool refused = he_call_arguments_refused(space, arena, call, expected,
        fuel, env, os) || he_call_range_refuses(space, arena, call, expected,
                                                fuel, env, os);
    /* A value type of the head also permits a tuple branch. A declaration
     * for the whole call informs the enclosing check, but cannot make the
     * operation itself applicable. */
    return refused && !he_head_value_typed(space, atom_head_symbol_id(call));
}

/* Heads whose bodies are being walked (he_term_reaches_rows). */
typedef struct {
    SymbolId heads[64];
    uint32_t len;
} HeRowReach;

typedef struct {
    SpaceTheoryToken program;
    uint64_t authority;
    SymbolId head;
    bool reaches;
} HeRowReachMemo;

static _Thread_local HeRowReachMemo g_he_row_reach_memo[64];

static bool he_term_reaches_rows_in(Space *space, const Atom *term,
                                    HeRowReach *reach, uint32_t depth);

/* Whether a call of `head` may evaluate a space's rows (he_term_reaches_rows):
 * any of its equations' bodies may.  A head being walked counts as not
 * reaching where it recurs; the outermost decision is kept per program. */
static bool he_head_reaches_rows(Space *space, SymbolId head,
                                 HeRowReach *reach, uint32_t depth) {
    for (uint32_t i = 0u; i < reach->len; i++)
        if (reach->heads[i] == head)
            return false;
    uint64_t authority = he_execution_authority_generation();
    HeRowReachMemo *slot =
        &g_he_row_reach_memo[((size_t)head * 2654435761u) & 63u];
    if (authority && slot->authority == authority && slot->head == head &&
        slot->program.space == space &&
        space_theory_token_is_current(slot->program))
        return slot->reaches;
    if (reach->len == 64u || depth >= 64u)
        return true;
    reach->heads[reach->len++] = head;
    bool reaches = false;
    SpaceEquationCursor cursor;
    if (!space_rule_cursor_init(space, head, eval_admitted_rule_forms(),
                                &cursor)) {
        reaches = true;
    } else {
        for (;;) {
            SpaceEquationOccurrenceId id;
            SpaceEquationCursorStep step =
                space_equation_cursor_next(&cursor, &id);
            if (step == SPACE_EQUATION_CURSOR_END)
                break;
            SpaceEquationOccurrence occurrence;
            if (step != SPACE_EQUATION_CURSOR_ITEM ||
                !space_rule_occurrence_resolve(id, eval_admitted_rule_forms(),
                                               &occurrence) ||
                he_term_reaches_rows_in(space, occurrence.rhs, reach,
                                        depth + 1u)) {
                reaches = true;
                break;
            }
        }
    }
    reach->len--;
    if (reach->len == 0u)
        *slot = (HeRowReachMemo){.program = space_theory_token(space),
            .authority = authority, .head = head, .reaches = reaches};
    return reaches;
}

static bool he_term_reaches_rows_in(Space *space, const Atom *term,
                                    HeRowReach *reach, uint32_t depth) {
    if (!term || term->kind != ATOM_EXPR || term->expr.len == 0u)
        return false;
    if (depth >= 64u)
        return true;
    SymbolId head = atom_head_symbol_id(term);
    if (head == g_builtin_syms.match && term->expr.len == 4u &&
        he_cast_binds_into(term->expr.elems[2], term->expr.elems[3], 0u))
        return true;
    if (head != SYMBOL_ID_NONE && !is_grounded_op(head) &&
        !symbol_id_is_builtin_for(head, eval_current_language_id()) &&
        he_head_facts(space, head).has_equations &&
        he_head_reaches_rows(space, head, reach, depth + 1u))
        return true;
    for (CettaExprIndex i = head != SYMBOL_ID_NONE ? 1u : 0u;
         i < term->expr.len; i++)
        if (he_term_reaches_rows_in(space, term->expr.elems[i], reach,
                                    depth + 1u))
            return true;
    return false;
}

/* Whether evaluating `term` may evaluate a space's rows, which may hold
 * code with effects (CettaOpenEquationRuntime.he_term_reaches_rows): it
 * reaches, directly or through the equations of a head it calls, a match
 * whose template holds a variable its pattern binds.  A run without
 * effects that the open tier would give the host such a term is withdrawn
 * before the host evaluates it, so evaluating the run again repeats
 * nothing. */
static bool he_open_term_reaches_rows(void *context, Space *space,
                                      Atom *term) {
    (void)context;
    HeRowReach reach = {.len = 0u};
    return space && he_term_reaches_rows_in(space, term, &reach, 0u);
}

/* A value whose typing is not settled by its kind. A computed tuple
 * may have lost the mark HE gave it as written. Check its head even
 * when unmarked, keeping both symbol and whole-expression typings. */
bool eval_he_value_typed(Space *space, Atom *value) {
    if (!space || !value || is_true_atom(value) || is_false_atom(value))
        return false;
    if (value->kind == ATOM_SYMBOL)
        return he_head_facts(space, atom_symbol_current_id(value)).declares_type;
    if (value->kind != ATOM_EXPR || !value->expr.len)
        return false;
    SymbolId head = atom_head_symbol_id(value);
    if (head == SYMBOL_ID_NONE)
        return true;
    HeHeadFacts facts = he_head_facts(space, head);
    return facts.declares_type || !facts.no_expression_rows;
}

/* The formal shared by == cannot refuse either operand when the other
 * is untyped. Grounded classes are already compared by the machines. */
bool eval_he_equality_needs_check(Space *space, Atom *left, Atom *right) {
    if (!left || !right || left->kind == ATOM_VAR || right->kind == ATOM_VAR ||
        (left->kind == ATOM_EXPR && !left->expr.len) ||
        (right->kind == ATOM_EXPR && !right->expr.len))
        return false;
    /* A state's outer tag says nothing about the parameter of StateMonad.
     * Symbol booleans can arrive beside native ones at the same boundary. */
    if ((left->kind == ATOM_GROUNDED && left->ground.gkind == GV_STATE) ||
        (right->kind == ATOM_GROUNDED && right->ground.gkind == GV_STATE))
        return true;
    if ((left->kind == ATOM_SYMBOL && (is_true_atom(left) || is_false_atom(left))) ||
        (right->kind == ATOM_SYMBOL && (is_true_atom(right) || is_false_atom(right))))
        return true;
    bool a = left->kind == ATOM_GROUNDED || is_true_atom(left) || is_false_atom(left);
    bool b = right->kind == ATOM_GROUNDED || is_true_atom(right) || is_false_atom(right);
    return !(a && b) && (a || eval_he_value_typed(space, left)) &&
        (b || eval_he_value_typed(space, right));
}

static bool he_argument_formals_read(Space *space, Arena *arena,
    Atom *const *call, CettaExprLen length, Atom *const *ready,
    const uint8_t *computed, Atom **formals, uint8_t *batches, bool *defer,
    bool select_peers) {
    *defer = false;
    if (!space || !call || length < 2u || !call[0] ||
        call[0]->kind != ATOM_SYMBOL)
        return false;
    SymbolId head = atom_symbol_current_id(call[0]);
    CettaExprLen arity = length - 1u;
    Atom *signature = he_dispatch_signature(space, head, arity);
    if (signature) {
        /* A typed call the classification made strict (he_dispatch_host_mode):
         * its written arguments fit, and its evaluated ones are cast at their
         * literal formals where the profile casts them. */
        bool casts = he_host_casts_literal_formals();
        for (CettaExprIndex i = 1u; i <= arity; i++) {
            Atom *formal = signature->expr.elems[i];
            formals[i] = casts && computed[i] && he_value_checked_formal(formal)
                ? formal : NULL;
            batches[i] = formals[i] && he_term_may_branch(space, arena, call[i], 0u);
        }
        return true;
    }
    HeIntrinsicTyping typing = he_intrinsic_typing(head);
    if (typing == HE_INTRINSIC_UNTYPED || arity != 2u)
        return false;
    for (CettaExprIndex i = 1u; i <= arity; i++) {
        formals[i] = NULL;
        /* An error the call holds returns as it is (eager argument faults). */
        if (!computed[i] && atom_is_error(ready[i]))
            return true;
    }
    Atom *types[3] = {NULL, NULL, NULL};
    for (CettaExprIndex i = 1u; i <= arity; i++) {
        /* A number meets arithmetic's Number as it is. */
        if (typing == HE_INTRINSIC_NUMBERS && !computed[i] &&
            ready[i]->kind == ATOM_GROUNDED &&
            (ready[i]->ground.gkind == GV_INT ||
             ready[i]->ground.gkind == GV_FLOAT ||
             ready[i]->ground.gkind == GV_BIGINT ||
             ready[i]->ground.gkind == GV_RATIONAL))
            continue;
        bool typed = computed[i]
            ? he_operand_static_type(space, arena, call[i], &types[i])
            : he_value_static_type(space, arena, ready[i], &types[i]);
        if (!typed) {
            *defer = true;
            return true;
        }
    }
    /* The check of the written arguments: arithmetic and order take Number;
     * equality's $t takes the first argument's type, which the other's must
     * equal. */
    Atom *formal = typing == HE_INTRINSIC_NUMBERS
        ? he_literal_type_atom(arena, he_literal_type_ids()->number)
        : (types[1] ? types[1] : types[2]);
    if (typing == HE_INTRINSIC_NUMBERS && !formal) {
        *defer = true;
        return true;
    }
    for (CettaExprIndex i = 1u; i <= arity; i++) {
        if (types[i] && formal && !atom_eq(types[i], formal)) {
            *defer = true;
            return true;
        }
    }
    /* Each evaluated argument's answers at its formal.  An equality the
     * written arguments fix no type for takes its type from its first
     * evaluated argument's value: that argument's answers meet an open
     * type, and the second argument's must meet whatever type that is. */
    for (CettaExprIndex i = 1u; i <= arity; i++) {
        if (!computed[i])
            continue;
        bool peer = !formal && i == 2u && computed[1];
        /* An equality's type taken from its first argument's value varies
         * with that value: where the first argument may give several, the
         * second's casts fail for some of them only, and HE selects the
         * call's answers together, dropping such an error where another of
         * them passes.  That selection is the canonical call's. */
        if (select_peers && peer && he_term_may_branch(space, arena, call[1], 0u)) {
            *defer = true;
            return true;
        }
        HeExpectedCast reading = he_operand_reading_at(space, arena,
            call[i], formal, !formal && !peer);
        if (reading != HE_CAST_AT_EXPECTED && reading != HE_CAST_NEUTRAL) {
            *defer = true;
            return true;
        }
        formals[i] = formal ? formal : peer ? ready[1] : NULL;
        batches[i] = formals[i] && he_term_may_branch(space, arena, call[i], 0u);
    }
    return true;
}

/* HE's cast of an evaluated argument at its formal (type_cast_outcomes):
 * nothing where the value passes, else the errors that answer the call.
 * With `peer`, `formal` is the value whose type is the formal. */
static bool he_machine_cast_argument(void *context, Space *space, Arena *arena,
    Atom *value, Atom *formal, bool peer, OutcomeSet *errors) {
    (void)context;
    if (!value || !formal || !errors)
        return false;
    if (peer) {
        he_value_cast_type(space, arena, formal, &formal);
        if (!formal)
            return true;
    }
    if (value->kind == ATOM_VAR || atom_is_error(value) ||
        he_compat_uncast_tuple(space, value) ||
        (he_value_checked_formal(formal) &&
         he_value_fits_literal_formal(value, formal)))
        return true;
    OutcomeSet cast;
    outcome_set_init(&cast);
    type_cast_outcomes(space, arena, value, formal, NULL, &cast);
    bool refused = cast.len > 0u;
    for (CettaCount c = 0u; refused && c < cast.len; c++)
        refused = atom_is_error(outcome_atom_materialize(arena, &cast.items[c]));
    Bindings empty;
    bindings_init(&empty);
    for (CettaCount c = 0u; refused && c < cast.len; c++)
        outcome_set_add(errors, outcome_atom_materialize(arena, &cast.items[c]),
                        &empty);
    outcome_set_free(&cast);
    return true;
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
    const CettaInvocation *invocation, Atom *call, bool arguments_are_values,
    const CettaPreparedPureProgram *program) {
    if (eval_current_language_id() != CETTA_LANGUAGE_HE)
        return HE_PREPARED_MARKS_NONE;
    if (!space || space->overlay_base)
        return HE_PREPARED_MARKS_DECLINED;
    if ((!call || arguments_are_values) && invocation)
        call = cetta_invocation_materialize(arena, invocation);
    if (!call) return HE_PREPARED_MARKS_DECLINED;
    HeReturnAnalysis analysis = {.space = space, .declines_unmatched = true,
                                 .marks_roots = true, .prepared = true};
    /* A multi-answer inquiry precedes compilation and has no program
     * yet. An existing program can rule out tuple work without examining
     * its operands. Neither case licenses a previous call's input facts. */
    bool projects = cetta_prepared_pure_program_projects_inputs(program);
    if (projects || (!program && cetta_prepared_pure_he_structural_enabled()))
        analysis.literal_rows = !space_equations_may_match_unnamed_head(space) &&
            !he_dtt_types_unfinished() && !active_profile_uses_rust_he_compat_semantics();
    if (projects) {
        SymbolId head = atom_head_symbol_id(call);
        analysis.projects_inputs = head != SYMBOL_ID_NONE &&
            !space_head_declares_type(space, head) &&
            space_type_atoms_type_no_expression_of(space, head) &&
            !space_equations_may_match_unnamed_head(space);
    }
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
        SymbolId entry_head = atom_symbol_current_id(call->expr.elems[0]);
        bool untyped_rows = analysis.literal_rows &&
            !space_head_declares_type(space, entry_head);
        bool valid = true;
        for (CettaExprIndex i = 0u; i < arity; i++) {
            Atom *value = call->expr.elems[i + 1u];
            if (atom_is_he_evaluated(value)) {
                arguments[i] = he_return_marked_throughout(value)
                    ? HE_RETURN_VALUE : HE_RETURN_UNKNOWN;
            } else if (value->kind != ATOM_EXPR) {
                arguments[i] = he_return_body(&analysis, value, &env, 0u);
            } else {
                arguments[i] =
                    atom_is_constructor_normal_form(space, arena, value, -1)
                    ? HE_RETURN_VALUE : HE_RETURN_RAW;
            }
            if (arguments[i] == HE_RETURN_VALUE && value->kind == ATOM_EXPR) {
                HeReturnProvenance shape = he_entry_shape(&analysis, value);
                if (shape) arguments[i] = shape;
            }
            if (untyped_rows) {
                if (he_execution_literal_head(value))
                    arguments[i] = HE_ARGUMENT_LITERAL_FIELD;
                else if (value->kind == ATOM_EXPR && !value->expr.len)
                    arguments[i] = HE_ARGUMENT_LITERAL_TUPLE;
                else if (arguments[i] == HE_ARGUMENT_LITERAL_TUPLE &&
                         !atom_is_he_evaluated(value))
                    arguments[i] = HE_ARGUMENT_LITERAL_VIEW;
            }
            valid &= arguments[i] != HE_RETURN_UNKNOWN;
        }
        HePreparedMarks marks = HE_PREPARED_MARKS_DECLINED;
        if (valid) {
            /* The call's reading has its own budget. Its inputs are exactly
             * the head, the argument classes and the functions recorded in
             * this cache. */
            SymbolId head = atom_symbol_current_id(call->expr.elems[0]);
            PpnSymbols named;
            const PpnSymbols *functions = cetta_prepared_pure_function_arguments(
                space, head, call->expr.elems + 1u, arity, &named) ? &named : NULL;
            analysis.steps = 0u;
            marks = he_prepared_marks_of(he_return_entry(
                &analysis, head, arguments, functions, arity, 0u));
        }
        if (arguments != local) free(arguments);
        he_return_env_free(&env);
        he_return_analysis_free(&analysis);
        return marks;
    }
    provenance = he_return_body(&analysis, call, &env, 0u);
    he_return_env_free(&env);
    he_return_analysis_free(&analysis);
    return he_prepared_marks_of(provenance);
}

/* HE answers an unmatched call with the call itself; a streamed relation
 * has no answer for it. A head some equation of which takes any arguments
 * of this arity (distinct variables) never leaves a call unmatched. */
static bool he_stream_head_total(Space *space, SymbolId head,
                                 CettaExprLen arity) {
    SpaceEquationCursor cursor;
    if (!space_rule_cursor_init(
            space, head, eval_admitted_rule_forms(), &cursor))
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
        is_grounded_op(symbol) || symbol_id_is_builtin_for(symbol, eval_current_language_id());
    *slot = (HeSymbolCallability){.symbol = symbol, .callable = callable,
        .token = space_theory_token(space), .authority = authority};
    return callable;
}

/* The parts of values found inert (he_stream_value_inert), by address: a
 * recursion that hands on the rest of a value then asks about each part once
 * and not once per call. What is inert follows from the program, whose change
 * takes a new number, and from the part; a part whose arena has released
 * storage since is not known. Each slot keeps the last part met there. */
#define HE_INERT_PARTS 8192u
typedef struct {
    const Atom *part;
    uint64_t epoch;
    uint32_t arena;
    uint32_t program;
} HeInertPart;
typedef struct {
    SpaceTheoryToken token;
    uint64_t authority;
    uint32_t program;
    HeInertPart parts[HE_INERT_PARTS];
} HeInertParts;

typedef struct {
    Space *space;
    const Arena *heap, *older;
    HeInertParts *known;
    AtomVisitSet seen;
    bool fault;
} HeInertWalk;

static HeInertPart *he_inert_part(const HeInertWalk *walk, const Atom *part,
                                  uint64_t *epoch) {
    if (!walk->known || part->expr.len < 2u || !(part->flags & ATOM_FLAG_TERM_STABLE))
        return NULL;
    uint32_t arena = part->arena_id;
    if (walk->heap && arena == walk->heap->identity)
        *epoch = walk->heap->reset_epoch;
    else if (walk->older && arena == walk->older->identity)
        *epoch = walk->older->reset_epoch;
    else if (!eval_type_stamp_atom_epoch(walk->space, part, &arena, epoch))
        return NULL;
    return &walk->known->parts[
        (uint32_t)(((uintptr_t)part >> 4) * 2654435761u) % HE_INERT_PARTS];
}

/* An expression whose parts before NEXT are inert. */
typedef struct {
    const Atom *value;
    HeInertPart *known;
    uint64_t epoch;
    CettaExprIndex next;
} HeInertFrame;

typedef enum { HE_INERT_NO, HE_INERT_YES, HE_INERT_BY_PARTS } HeInertSight;

/* What VALUE is at sight; FRAME, where its parts decide.  A subexpression met
 * again was inert where it was first met: the walk stops at the first part that
 * is not. */
static inline HeInertSight he_stream_value_sight(HeInertWalk *walk, const Atom *value,
                                                 HeInertFrame *frame) {
    if (!value || value->kind == ATOM_VAR)
        return HE_INERT_NO;
    if (value->kind == ATOM_GROUNDED)
        return HE_INERT_YES;
    if (value->kind == ATOM_SYMBOL)
        return he_symbol_callable(walk->space, atom_symbol_current_id(value))
            ? HE_INERT_NO : HE_INERT_YES;
    uint64_t epoch = 0u;
    HeInertPart *known = he_inert_part(walk, value, &epoch);
    if (known && known->part == value && known->arena == value->arena_id &&
        known->epoch == epoch && known->program == walk->known->program)
        return HE_INERT_YES;
    if (value->expr.len > 1u && !walk->fault &&
        !atom_visit_set_add(&walk->seen, value, &walk->fault) && !walk->fault)
        return HE_INERT_YES;
    *frame = (HeInertFrame){.value = value, .known = known, .epoch = epoch};
    return HE_INERT_BY_PARTS;
}

/* A value HE would not evaluate further: no variable, and no symbol or
 * expression head with equations, a grounded operation or a builtin.  However deep
 * it is, the walk takes no C stack; without the memory for it, it is not. */
static bool he_stream_value_inert_in(HeInertWalk *walk, const Atom *value) {
    HeInertFrame near[16], *frames = near, frame;
    size_t len = 0u, cap = sizeof(near) / sizeof(near[0]);
    HeInertSight sight = he_stream_value_sight(walk, value, &frame);
    for (;;) {
        if (sight == HE_INERT_BY_PARTS) {
            if (len == cap) {
                HeInertFrame *grown = cetta_fallible_realloc(
                    frames == near ? NULL : frames, 2u * cap * sizeof(*grown));
                if (!grown) {
                    sight = HE_INERT_NO;
                    break;
                }
                if (frames == near) memcpy(grown, near, sizeof(near));
                frames = grown;
                cap *= 2u;
            }
            frames[len++] = frame;
        } else if (sight == HE_INERT_NO) {
            break;
        }
        HeInertFrame *top = len ? &frames[len - 1u] : NULL;
        while (top && top->next == top->value->expr.len) {
            if (top->known)
                *top->known = (HeInertPart){.part = top->value, .epoch = top->epoch,
                    .arena = top->value->arena_id, .program = walk->known->program};
            top = --len ? top - 1u : NULL;
        }
        if (!top) break;
        sight = he_stream_value_sight(walk, top->value->expr.elems[top->next++], &frame);
    }
    if (frames != near) free(frames);
    return sight != HE_INERT_NO;
}

/* The thread's table, its number that of `space`'s present program. */
static HeInertParts *he_inert_parts(Space *space) {
    uint64_t authority = he_execution_authority_generation();
    if (!authority)
        return NULL;
    HeInertParts *known = he_admission_cache(
        &g_he_admission_caches.inert_parts, sizeof(HeInertParts));
    if (known->authority != authority || known->token.space != space ||
        !space_theory_token_is_current(known->token)) {
        if (++known->program == 0u) {
            memset(known->parts, 0, sizeof(known->parts));
            known->program = 1u;
        }
        known->token = space_theory_token(space);
        known->authority = authority;
    }
    return known;
}

/* `heap` is the arena the caller builds in, or NULL. */
static bool he_stream_value_inert(Space *space, const Arena *heap, const Atom *value) {
    HeInertWalk walk = {.space = space, .heap = heap};
    if (value && value->kind == ATOM_EXPR) {
        walk.older = arena_older_generation(heap);
        walk.known = he_inert_parts(space);
    }
    bool inert = he_stream_value_inert_in(&walk, value);
    atom_visit_set_free(&walk.seen);
    return inert;
}

/* Whether a rule rewrites the symbol standing alone: one whose left side is
 * the symbol or a variable. A function of that name leaves it as it is. */
static bool eval_symbol_has_own_rule(Space *space, SymbolId symbol) {
    if (!eval_space_has_equations(space, symbol))
        return false;
    SpaceEquationCursor cursor;
    if (!space_rule_cursor_init_view(space, symbol, eval_admitted_rule_forms(), true, &cursor))
        return true;
    for (;;) {
        SpaceEquationOccurrence rule = {0};
        SpaceEquationCursorStep step = space_rule_cursor_read(&cursor, &rule);
        if (step == SPACE_EQUATION_CURSOR_END)
            return false;
        if (step != SPACE_EQUATION_CURSOR_ITEM || !rule.lhs || rule.lhs->kind == ATOM_VAR ||
            (rule.lhs->kind == ATOM_SYMBOL && atom_symbol_current_id(rule.lhs) == symbol))
            return true;
    }
}

/* No part of the value is a call: no expression is headed by an operation or
 * by a symbol with equations, and no symbol has equations of its own. PeTTa
 * runs no symbol by itself. At a head a grounded atom may be a callable
 * object unless it is a number, a string or a truth value, and a variable may
 * be bound to an operation later. */
static bool eval_value_inert_in(Space *space, const Atom *value, bool head,
                                AtomVisitSet *seen, bool *fault) {
    if (!value)
        return false;
    switch (value->kind) {
    case ATOM_VAR:
        return !head;
    case ATOM_GROUNDED:
        return !head || atom_is_number(value) ||
               value->ground.gkind == GV_STRING || value->ground.gkind == GV_BOOL;
    case ATOM_SYMBOL: {
        SymbolId symbol = atom_symbol_current_id(value);
        bool petta = eval_current_language_id() == CETTA_LANGUAGE_PETTA;
        /* Publishing a named equation registers its head, as do HE
         * operations. A freshly constructed spelling with no number can
         * therefore meet only an unnamed rule. Look it up again on the
         * next visit, since an intervening definition may register it. */
        if (symbol == SYMBOL_ID_NONE && atom_symbol_is_spelled(value) &&
            eval_current_language_id() == CETTA_LANGUAGE_HE)
            return !space_equations_may_match_unnamed_head(space);
        if (!head)
            return petta || !eval_symbol_has_own_rule(space, symbol);
        return !he_symbol_callable(space, symbol) &&
               !(petta && petta_program_head_is_intrinsic(symbol));
    }
    case ATOM_EXPR:
        if (value->expr.len > 1u && !*fault &&
            !atom_visit_set_add(seen, value, fault) && !*fault)
            return true;
        for (CettaExprIndex i = 0u; i < value->expr.len; i++)
            if (!eval_value_inert_in(space, value->expr.elems[i], i == 0u,
                                     seen, fault))
                return false;
        return true;
    }
    return false;
}

bool eval_value_is_inert(Space *space, const Atom *value) {
    AtomVisitSet seen = {0};
    bool fault = false;
    bool inert = eval_value_inert_in(space, value, false, &seen, &fault);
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
    if (!he_stream_head_admitted(space, arena, atom_symbol_current_id(call->expr.elems[0]),
                                 call->expr.len - 1u))
        return false;
    for (CettaExprIndex i = 1u; i < call->expr.len; i++)
        if (!he_stream_value_inert(space, arena, call->expr.elems[i]))
            return false;
    return true;
}

static void he_admission_release(HeExecutionAdmission *admission) {
    free(admission->cases);
    free(admission->terms);
    free(admission->heads);
    atom_visit_set_free(&admission->queued);
}

/* Shared traversal for the streaming and eager closure policies.
 * The caller may still read the scalar summary after scratch release. */
static bool he_walk_head(HeExecutionAdmission *admission, SymbolId head) {
    bool admitted = he_execution_source_admitted(
        admission, atom_symbol_id(admission->arena, head));
    if (admission->stream && admission->queries && admission->structured_binder)
        admitted = false;
    if (admitted) {
        for (size_t i = 0u; i < admission->head_count; ++i)
            he_closure_decision_record(admission->space, admission->heads[i],
                admission->open_root, admission->stream, true, admission);
    } else {
        he_closure_decision_record(admission->space, head,
            admission->open_root, admission->stream, false, admission);
    }
    he_admission_release(admission);
    return admitted;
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
    return he_walk_head(&admission, head);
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
    bool live_rows;
    /* A typed call runs at the dispatch boundary: every call then goes
     * through the machine's own dispatch, never a prepared realization,
     * whose typed checks are not HE's. */
    bool typed_dispatch;
    HeReturnProvenance result_provenance;
} HeSharedExecutionPlan;

/* LiveQueryAdmission.dispatch_exact. Both walks depend on the caller's
 * program, plus tests against the current receivers. They prove different
 * things: one qualifies a head, the other decides how an actual source
 * application must deliver its results. Never exchange their decisions. */
typedef struct {
    SpaceTheoryToken program;
    uint64_t authority;
    SymbolId head;
    HeRowChecks rows;
} HeLiveGuard;

/* Only exact closed keys are represented. Even two scalar applications
 * of one head can have different delivery contracts. */
enum { HE_LIVE_ARGUMENTS = 2, HE_LIVE_ADMISSIONS = 32 };
typedef struct {
    HeLiveGuard guard;
    CettaExprLen arity;
    int64_t arguments[HE_LIVE_ARGUMENTS];
    HeSharedExecutionPlan plan;
} HeLiveApplication;

typedef struct {
    HeLiveGuard compiled[HE_LIVE_ADMISSIONS];
    HeLiveApplication applications[HE_LIVE_ADMISSIONS];
} HeLiveAdmissions;

static bool he_live_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *ref = getenv("CETTA_HE_LIVE_QUERY_REFERENCE");
        enabled = !ref || !*ref || strcmp(ref, "0") == 0;
    }
    return enabled && g_registry && !g_eval_payload_transactional;
}

static bool he_live_entry(const Atom *source, SymbolId head) {
    if (!source || source->kind != ATOM_EXPR || !source->expr.len ||
        source->expr.len - 1u > HE_LIVE_ARGUMENTS || source->expr.elems[0]->kind != ATOM_SYMBOL ||
        head == SYMBOL_ID_NONE || symbol_id_is_builtin_for(head, eval_current_language_id()) ||
        atom_is_he_evaluated(source))
        return false;
    for (CettaExprIndex i = 1u; i < source->expr.len; ++i) {
        const Atom *arg = source->expr.elems[i];
        if (arg->kind != ATOM_GROUNDED || arg->ground.gkind != GV_INT)
            return false;
    }
    return he_live_enabled();
}

static bool he_live_recheck(Space *space, SymbolId head, const HeLiveGuard *entry) {
    if (entry->head != head || !entry->authority)
        return false;
    if (!space_theory_token_matches_live_space(entry->program, space) ||
        entry->authority != he_execution_authority_generation()) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_LIVE_PROGRAM_STALE);
        return false;
    }
    for (unsigned i = 0; i < entry->rows.count; ++i) {
        HeRowCheck probe = entry->rows.checks[i];
        Atom *value = registry_lookup_id(g_registry, probe.receiver);
        Space *receiver = value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_SPACE
            ? value->ground.ptr : NULL;
        Space *data = receiver && (!probe.instance || space_instance_id(receiver) == probe.instance)
            ? payload_resolve_space_read(receiver) : NULL;
        if (data == space || !he_query_receiver_ready(space, data, false) ||
            !space_exact_head_certified(data, probe.relation)) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_LIVE_RECEIVER_DECLINE);
            return false;
        }
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_LIVE_LEG_VALIDATED);
    }
    return true;
}

static bool he_live_matches(Space *space, SymbolId head, const Atom *source,
                            HeSharedExecutionPlan *plan) {
    const HeLiveAdmissions *cache = g_he_admission_caches.live_queries;
    if (!cache)
        return false;
    const HeLiveApplication *app = &cache->applications[head % HE_LIVE_ADMISSIONS];
    if (app->guard.head != head || app->arity != source->expr.len - 1u)
        return false;
    for (CettaExprIndex i = 0; i < app->arity; ++i)
        if (app->arguments[i] != source->expr.elems[i + 1u]->ground.ival)
            return false;
    if (!he_live_recheck(space, head, &app->guard))
        return false;
    *plan = app->plan;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_LIVE_APPLICATION_REUSE);
    return true;
}

/* A partially collected footprint cannot authorize an entry. Neither
 * may any walk whose obligations include effects or a local match. */
static void he_live_record(const HeExecutionAdmission *admission, SymbolId head,
                           const Atom *source, const HeSharedExecutionPlan *plan) {
    const HeRowChecks *rows = admission->live_checks;
    if (!rows || !rows->count || admission->queries != HE_QUERY_LIVE ||
        admission->effects || admission->typed_dispatch || admission->native_resource_operations)
        return;
    HeLiveAdmissions *cache = he_admission_cache(
        &g_he_admission_caches.live_queries, sizeof(*cache));
    unsigned i = head % HE_LIVE_ADMISSIONS;
    HeLiveGuard *guard = &cache->compiled[i];
    if (source) {
        HeLiveApplication *app = &cache->applications[i];
        app->plan = *plan;
        app->arity = source->expr.len - 1u;
        for (CettaExprIndex j = 0; j < app->arity; ++j)
            app->arguments[j] = source->expr.elems[j + 1u]->ground.ival;
        guard = &app->guard;
    }
    guard->program = space_theory_token(admission->space);
    guard->authority = he_execution_authority_generation();
    guard->head = head;
    guard->rows.count = rows->count;
    memcpy(guard->rows.checks, rows->checks, rows->count * sizeof(*rows->checks));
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
            !(raises && (decided->raise_unshaped ||
                         decided->typed_operations_compute)) &&
            !decided->fresh_variables && !decided->match_bindings_escape &&
            !decided->collected_fresh &&
            !(decided->queries && decided->structured_binder);
    HeExecutionAdmission admission = {.space = space, .arena = arena,
        .open_root = false, .stream = false};
    HeRowChecks live;
    if (!raises && he_live_enabled()) {
        const HeLiveAdmissions *cache = g_he_admission_caches.live_queries;
        if (cache && he_live_recheck(space, head, &cache->compiled[head % HE_LIVE_ADMISSIONS])) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_LIVE_HEAD_REUSE);
            return true;
        }
        live.count = 0;
        admission.live_checks = &live;
    }
    bool admitted = he_walk_head(&admission, head) &&
        !admission.native_resource_operations &&
        !((admission.queries & HE_QUERY_LIVE) && (raises || admission.effects)) &&
        !(raises && (admission.raise_unshaped ||
                     admission.typed_operations_compute)) &&
        !admission.fresh_variables &&
        !admission.match_bindings_escape && !admission.collected_fresh &&
        !(admission.queries && admission.structured_binder);
    if (admitted && admission.live_checks)
        he_live_record(&admission, head, NULL, NULL);
    return admitted;
}

/* A compiled call takes its arguments as values, as the streamed one does. */
static bool he_compiled_call_admitted(Space *space, Arena *arena, Atom *call,
                                      bool raises) {
    if (!call || call->kind != ATOM_EXPR || !call->expr.len ||
        call->expr.elems[0]->kind != ATOM_SYMBOL ||
        !he_compiled_admitted(space, arena, atom_symbol_current_id(call->expr.elems[0]),
                              raises))
        return false;
    for (CettaExprIndex i = 1u; i < call->expr.len; i++)
        if (!he_stream_value_inert(space, arena, call->expr.elems[i]))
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
    CettaVarIndex index;
} HeBoundVariables;

static _Thread_local uint64_t g_he_bound_version;

static uint64_t he_bound_state(const HeBoundVariables *bound) {
    return bound->len ? bound->versions[bound->len - 1u] : 0u;
}

static void he_bound_free(HeBoundVariables *bound) {
    free(bound->items);
    free(bound->versions);
    cetta_var_index_free(&bound->index);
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
    return cetta_var_index_find_records(
        &bound->index, bound->items, sizeof(*bound->items), bound->len,
        id) != SIZE_MAX;
}

/* Asked of a pattern's atoms in turn, it finds none and adds each unique variable. */
static bool he_bound_adds(const Atom *atom, void *context) {
    HeBoundVariables *bound = context;
    if (atom->kind != ATOM_VAR || he_bound_contains(bound, atom->var_id))
        return false;
    if (bound->len == bound->cap) {
        size_t capacity = bound->cap ? bound->cap * 2u : 8u;
        VarId *items = cetta_malloc(capacity * sizeof(*items));
        uint64_t *versions = cetta_malloc(capacity * sizeof(*versions));
        if (!items || !versions) { free(items); free(versions); return false; }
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
    bound->items[bound->len++] = atom->var_id;
    if (!cetta_var_index_note_records(
            &bound->index, bound->items, sizeof(*bound->items), bound->len))
        cetta_var_index_free(&bound->index);
    return false;
}

static void he_bound_add_pattern(HeBoundVariables *bound, const Atom *pattern) {
    if (pattern)
        (void)atom_shared_any(pattern, he_bound_adds, atom_is_closed, bound);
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
    CettaNodeMemo walked;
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
    if (depth >= HE_EXECUTION_WALK_MAX_DEPTH)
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
    if (depth >= HE_EXECUTION_WALK_MAX_DEPTH) {
        flow->flags.raw_read = flow->flags.raw_literal = true;
        return;
    }
    if (!atom_has_vars(term) && term->expr.len > 1u) {
        uint32_t position = depth * 2u + (tail ? 1u : 0u);
        uintptr_t walked = 0u;
        if (cetta_node_memo_find(&flow->walked, term, position, &walked))
            return;
        cetta_node_memo_store(&flow->walked, term, position, 1u);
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
                !he_stream_value_inert(flow->space, NULL, argument))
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
    cetta_node_memo_free(&flow.walked);
    he_walk_memo_free(&flow.open_walked);
}

/* Whether `term` has a variable not bound by an enclosing binder of `term`
 * itself. The binders are a match's pattern over its template, a let's
 * pattern over its body, let*'s patterns in sequence, and a case's branch
 * pattern over its branch body. */
static bool he_free_variable_in(HeBoundVariables *bound, const Atom *term,
                                AtomPairMemory *closed) {
    if (!term || !atom_has_vars(term))
        return false;
    if (term->kind == ATOM_VAR)
        return !he_bound_contains(bound, term->var_id);
    if (term->kind != ATOM_EXPR || term->expr.len == 0u)
        return false;
    const AtomPair here = {.left = (uint64_t)(uintptr_t)term,
                           .left_context = he_bound_state(bound)};
    if (atom_pair_memory_knows(closed, here))
        return false;
    uint64_t begun = atom_pair_memory_begin(closed, term->expr.len);
    SymbolId head = atom_head_symbol_id(term);
    size_t mark = bound->len;
    bool free_found = false;
    if (head == g_builtin_syms.match && term->expr.len == 4u) {
        free_found = he_free_variable_in(bound, term->expr.elems[1], closed);
        he_bound_add_pattern(bound, term->expr.elems[2]);
        free_found = free_found || he_free_variable_in(bound, term->expr.elems[3], closed);
    } else if (head == g_builtin_syms.let && term->expr.len == 4u) {
        free_found = he_free_variable_in(bound, term->expr.elems[2], closed);
        he_bound_add_pattern(bound, term->expr.elems[1]);
        free_found = free_found || he_free_variable_in(bound, term->expr.elems[3], closed);
    } else if (head == g_builtin_syms.let_star && term->expr.len == 3u &&
               term->expr.elems[1]->kind == ATOM_EXPR) {
        Atom *pairs = term->expr.elems[1];
        for (CettaExprIndex index = 0u; !free_found && index < pairs->expr.len; index++) {
            Atom *pair = pairs->expr.elems[index];
            if (pair->kind != ATOM_EXPR || pair->expr.len != 2u) {
                free_found = true;
                break;
            }
            free_found = he_free_variable_in(bound, pair->expr.elems[1], closed);
            he_bound_add_pattern(bound, pair->expr.elems[0]);
        }
        free_found = free_found || he_free_variable_in(bound, term->expr.elems[2], closed);
    } else if (head == g_builtin_syms.case_text && term->expr.len == 3u &&
               term->expr.elems[2]->kind == ATOM_EXPR) {
        free_found = he_free_variable_in(bound, term->expr.elems[1], closed);
        Atom *branches = term->expr.elems[2];
        for (CettaExprIndex index = 0u; !free_found && index < branches->expr.len; index++) {
            Atom *branch = branches->expr.elems[index];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u) {
                free_found = true;
                break;
            }
            size_t branch_mark = bound->len;
            he_bound_add_pattern(bound, branch->expr.elems[0]);
            free_found = he_free_variable_in(bound, branch->expr.elems[1], closed);
            bound->len = branch_mark;
        }
    } else {
        for (CettaExprIndex index = 0u; !free_found && index < term->expr.len; index++)
            free_found = he_free_variable_in(bound, term->expr.elems[index], closed);
    }
    bound->len = mark;
    if (!free_found)
        atom_pair_memory_finish(closed, here, begun);
    return free_found;
}

static bool he_free_variable_under(HeBoundVariables *bound, const Atom *term) {
    AtomPairMemory closed = {0};
    bool free_found = he_free_variable_in(bound, term, &closed);
    atom_pair_memory_end(&closed);
    return free_found;
}

static bool he_execution_has_free_variable(const Atom *root) {
    HeBoundVariables bound = {0};
    bool free_found = he_free_variable_under(&bound, root);
    he_bound_free(&bound);
    return free_found;
}

/* The occurrences of the variable `id` in `term`, a shared part counted once
 * and added wherever it stands.  Past the depth bound, or where they are more
 * than a size holds, SIZE_MAX, which reads as an escape and only keeps the
 * closure canonical. */
static size_t he_variable_occurrences_in(const Atom *term, VarId id,
                                         uint32_t depth,
                                         AtomPairMemory *counted) {
    if (!term || !atom_has_vars(term))
        return 0u;
    if (depth >= HE_EXECUTION_WALK_MAX_DEPTH)
        return SIZE_MAX;
    if (term->kind == ATOM_VAR)
        return var_id_eq(term->var_id, id);
    if (term->kind != ATOM_EXPR)
        return 0u;
    const AtomPair alone = atom_pair(term, NULL);
    const AtomPairKept *kept = atom_pair_memory_recall(counted, alone);
    if (kept)
        return (size_t)kept->result;
    uint64_t begun = atom_pair_memory_begin(counted, term->expr.len);
    size_t count = 0u;
    for (CettaExprIndex index = 0u; index < term->expr.len; index++) {
        size_t part = he_variable_occurrences_in(term->expr.elems[index], id,
                                                 depth + 1u, counted);
        if (part >= SIZE_MAX - count)
            return SIZE_MAX;
        count += part;
    }
    atom_pair_memory_finish_with(counted, alone, begun, (uintptr_t)count);
    return count;
}

static size_t he_variable_occurrences(const Atom *term, VarId id) {
    AtomPairMemory counted = {0};
    size_t count = he_variable_occurrences_in(term, id, 0u, &counted);
    atom_pair_memory_end(&counted);
    return count;
}

/* A term with the occurrences of each of its variables, counted in one walk
 * when the first of them is asked for.  A long term has no such table; its
 * variables are counted one by one. */
enum { HE_COUNTED_VARIABLES = 32, HE_COUNTED_STEPS = 512 };
typedef struct {
    const Atom *term;
    enum { HE_NOT_COUNTED, HE_COUNTED, HE_TOO_LONG } state;
    uint32_t steps, len;
    struct { VarId id; uint32_t count; } variables[HE_COUNTED_VARIABLES];
} HeCountedTerm;

static bool he_count_variables(const Atom *term, HeCountedTerm *counted) {
    if (!term || !atom_has_vars(term))
        return true;
    if (++counted->steps > HE_COUNTED_STEPS)
        return false;
    if (term->kind == ATOM_VAR) {
        uint32_t place = 0u;
        while (place < counted->len &&
               !var_id_eq(counted->variables[place].id, term->var_id))
            place++;
        if (place == HE_COUNTED_VARIABLES)
            return false;
        if (place == counted->len) {
            counted->variables[place].id = term->var_id;
            counted->variables[place].count = 0u;
            counted->len++;
        }
        counted->variables[place].count++;
        return true;
    }
    if (term->kind == ATOM_EXPR)
        for (CettaExprIndex index = 0u; index < term->expr.len; index++)
            if (!he_count_variables(term->expr.elems[index], counted))
                return false;
    return true;
}

static size_t he_occurrences_counted(HeCountedTerm *counted, VarId id) {
    if (counted->state == HE_NOT_COUNTED)
        counted->state = he_count_variables(counted->term, counted)
            ? HE_COUNTED : HE_TOO_LONG;
    if (counted->state == HE_TOO_LONG)
        return he_variable_occurrences(counted->term, id);
    for (uint32_t place = 0u; place < counted->len; place++)
        if (var_id_eq(counted->variables[place].id, id))
            return counted->variables[place].count;
    return 0u;
}

typedef struct {
    const HeBoundVariables *bound;
    HeCountedTerm *match, *body;
} HePatternScope;

/* A variable outside the scope's `bound` that occurs in its body more often
 * than in its match. */
static bool he_variable_outside(const Atom *atom, void *context) {
    const HePatternScope *scope = context;
    if (atom->kind != ATOM_VAR ||
        he_bound_contains(scope->bound, atom->var_id))
        return false;
    size_t in_body = he_occurrences_counted(scope->body, atom->var_id);
    size_t in_match = he_occurrences_counted(scope->match, atom->var_id);
    return in_body == SIZE_MAX || in_match == SIZE_MAX || in_body > in_match;
}

static bool he_pattern_variable_outside(const HeBoundVariables *bound,
                                        const Atom *match, HeCountedTerm *body) {
    HeCountedTerm counted;
    counted.term = match;
    counted.state = HE_NOT_COUNTED;
    counted.steps = counted.len = 0u;
    return atom_shared_any(match->expr.elems[2], he_variable_outside,
                           atom_is_closed,
                           &(HePatternScope){bound, &counted, body});
}

/* Walks `term` with the binders in scope, as he_free_variable_under does: a
 * match's pattern variables that no binder in scope binds yet are the
 * match's own, and one of them occurring in the body past the match escapes. */
static _Thread_local HeWalkMemo *g_he_escape_memo;

static bool he_match_bindings_escape_walk(HeBoundVariables *bound,
                                          const Atom *term, HeCountedTerm *body,
                                          uint32_t depth);

/* The answer at a subterm depends on it, its depth and the binders' state
 * (the body is fixed for one question): a shared subterm is asked once. */
static bool he_match_bindings_escape_under(HeBoundVariables *bound,
                                           const Atom *term, HeCountedTerm *body,
                                           uint32_t depth) {
    if (!term || term->kind != ATOM_EXPR || !atom_has_vars(term))
        return false;
    uint64_t state = he_bound_state(bound);
    uintptr_t known = 0u;
    if (g_he_escape_memo &&
        he_walk_memo_find(g_he_escape_memo, term, depth, state, 0u, &known))
        return known == 2u;
    bool escape = he_match_bindings_escape_walk(bound, term, body, depth);
    if (g_he_escape_memo)
        (void)he_walk_memo_store(g_he_escape_memo, term, depth, state, 0u,
                                 escape ? 2u : 1u);
    return escape;
}

static bool he_match_bindings_escape_walk(HeBoundVariables *bound,
                                          const Atom *term, HeCountedTerm *body,
                                          uint32_t depth) {
    if (depth >= HE_EXECUTION_WALK_MAX_DEPTH)
        return true;
    SymbolId head = atom_head_symbol_id(term);
    size_t mark = bound->len;
    bool escape = false;
    if (head == g_builtin_syms.match && term->expr.len == 4u) {
        escape = he_match_bindings_escape_under(bound, term->expr.elems[1],
                                                body, depth + 1u) ||
            he_pattern_variable_outside(bound, term, body);
        he_bound_add_pattern(bound, term->expr.elems[2]);
        escape = escape || he_match_bindings_escape_under(
            bound, term->expr.elems[3], body, depth + 1u);
    } else if (head == g_builtin_syms.let && term->expr.len == 4u) {
        escape = he_match_bindings_escape_under(bound, term->expr.elems[2],
                                                body, depth + 1u);
        he_bound_add_pattern(bound, term->expr.elems[1]);
        escape = escape || he_match_bindings_escape_under(
            bound, term->expr.elems[3], body, depth + 1u);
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
                                                    body, depth + 1u);
            he_bound_add_pattern(bound, pair->expr.elems[0]);
        }
        escape = escape || he_match_bindings_escape_under(
            bound, term->expr.elems[2], body, depth + 1u);
    } else if (head == g_builtin_syms.case_text && term->expr.len == 3u &&
               term->expr.elems[2]->kind == ATOM_EXPR) {
        escape = he_match_bindings_escape_under(bound, term->expr.elems[1],
                                                body, depth + 1u);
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
                                                    body, depth + 1u);
            bound->len = branch_mark;
        }
    } else {
        for (CettaExprIndex index = 0u; !escape && index < term->expr.len;
             index++)
            escape = he_match_bindings_escape_under(bound, term->expr.elems[index],
                                                    body, depth + 1u);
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
    HeCountedTerm body;
    body.term = rhs;
    body.state = HE_NOT_COUNTED;
    body.steps = body.len = 0u;
    bool escape = he_match_bindings_escape_under(&bound, rhs, &body, 0u);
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
                                CettaNodeMemo *memo) {
    if (!term || term->kind != ATOM_EXPR)
        return false;
    if (depth >= HE_EXECUTION_WALK_MAX_DEPTH ||
        eval_is_reify_head(atom_head_symbol_id(term)))
        return true;
    uintptr_t known = 0u;
    if (cetta_node_memo_find(memo, term, depth, &known))
        return known != 0u;
    bool collects = false;
    for (CettaExprIndex index = 0u; !collects && index < term->expr.len;
         index++)
        collects = he_term_collects_in(term->expr.elems[index], depth + 1u,
                                       memo);
    cetta_node_memo_store(memo, term, depth, collects);
    return collects;
}

static bool he_term_collects(const Atom *term, uint32_t depth) {
    CettaNodeMemo memo = {0};
    bool collects = he_term_collects_in(term, depth, &memo);
    cetta_node_memo_free(&memo);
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
    bool truth_case;
    const Atom *row_pattern;
    HeExecutionAdmission *admission;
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

/* A variable the pattern would bind after it was read unbound. */
static bool he_binding_order_too_late(const Atom *atom, void *context) {
    HeBindingOrder *order = context;
    if (atom->kind != ATOM_VAR ||
        he_bound_contains(&order->bound, atom->var_id))
        return false;
    if (he_bound_contains(&order->unbound_reads, atom->var_id))
        return true;
    he_bound_add_pattern(&order->bound, atom);
    return false;
}

static bool he_binding_order_bind(HeBindingOrder *order, const Atom *pattern) {
    return !pattern || !atom_shared_any(pattern, he_binding_order_too_late,
                                        atom_is_closed, order);
}

static bool he_binding_order_free_in(HeBoundVariables *bound, const Atom *term,
                                     AtomPairMemory *closed) {
    if (!term || !atom_has_vars(term))
        return false;
    if (term->kind == ATOM_VAR)
        return !he_bound_contains(bound, term->var_id);
    if (term->kind != ATOM_EXPR || term->expr.len == 0u)
        return false;
    SymbolId head = atom_head_symbol_id(term);
    if (head == g_builtin_syms.quote)
        return false;
    const AtomPair here = {.left = (uint64_t)(uintptr_t)term,
                           .left_context = he_bound_state(bound)};
    if (atom_pair_memory_knows(closed, here))
        return false;
    uint64_t begun = atom_pair_memory_begin(closed, term->expr.len);
    size_t mark = bound->len;
    bool free_found = false;
    if (head == g_builtin_syms.match && term->expr.len == 4u) {
        free_found = he_binding_order_free_in(bound, term->expr.elems[1], closed);
        he_bound_add_pattern(bound, term->expr.elems[2]);
        free_found = free_found ||
            he_binding_order_free_in(bound, term->expr.elems[3], closed);
    } else if ((head == g_builtin_syms.let || head == g_builtin_syms.chain) &&
               term->expr.len == 4u) {
        bool chain = head == g_builtin_syms.chain;
        free_found = he_binding_order_free_in(
            bound, term->expr.elems[chain ? 1u : 2u], closed);
        he_bound_add_pattern(bound, term->expr.elems[chain ? 2u : 1u]);
        free_found = free_found ||
            he_binding_order_free_in(bound, term->expr.elems[3], closed);
    } else if (head == g_builtin_syms.let_star && term->expr.len == 3u &&
               term->expr.elems[1]->kind == ATOM_EXPR) {
        Atom *pairs = term->expr.elems[1];
        for (CettaExprIndex index = 0u; !free_found && index < pairs->expr.len;
             index++) {
            Atom *pair = pairs->expr.elems[index];
            if (pair->kind != ATOM_EXPR || pair->expr.len != 2u) {
                free_found = he_binding_order_free_in(bound, pair, closed);
                continue;
            }
            free_found = he_binding_order_free_in(bound, pair->expr.elems[1],
                                                  closed);
            he_bound_add_pattern(bound, pair->expr.elems[0]);
        }
        free_found = free_found ||
            he_binding_order_free_in(bound, term->expr.elems[2], closed);
    } else if (head == g_builtin_syms.case_text && term->expr.len == 3u &&
               term->expr.elems[2]->kind == ATOM_EXPR) {
        free_found = he_binding_order_free_in(bound, term->expr.elems[1], closed);
        Atom *branches = term->expr.elems[2];
        for (CettaExprIndex index = 0u; !free_found && index < branches->expr.len;
             index++) {
            Atom *branch = branches->expr.elems[index];
            if (branch->kind != ATOM_EXPR || branch->expr.len != 2u) {
                free_found = he_binding_order_free_in(bound, branch, closed);
                continue;
            }
            size_t branch_mark = bound->len;
            he_bound_add_pattern(bound, branch->expr.elems[0]);
            free_found = he_binding_order_free_in(bound, branch->expr.elems[1],
                                                  closed);
            bound->len = branch_mark;
        }
    } else {
        for (CettaExprIndex index = 0u; !free_found && index < term->expr.len;
             index++)
            free_found = he_binding_order_free_in(bound, term->expr.elems[index],
                                                  closed);
    }
    bound->len = mark;
    if (!free_found)
        atom_pair_memory_finish(closed, here, begun);
    return free_found;
}

/* Whether `term` reads a variable that is unbound at this point, respecting
 * inner lexical binders (match, let, chain, let*, case) and quote. A pattern
 * other than a variable, unified with such a value, can bind inside it. */
static bool he_binding_order_reads_unbound(HeBindingOrder *order,
                                           const Atom *term) {
    if (!term || !atom_has_vars(term))
        return false;
    AtomPairMemory closed = {0};
    bool free_found = he_binding_order_free_in(&order->bound, term, &closed);
    atom_pair_memory_end(&closed);
    return free_found;
}

static bool he_inert_constructor_head(Space *space, SymbolId head) {
    return head != SYMBOL_ID_NONE &&
        head != g_builtin_syms.error &&
        !symbol_id_is_builtin_for(head, CETTA_LANGUAGE_HE) &&
        !is_grounded_op(head) &&
        !eval_space_has_equations(space, head) &&
        !space_equations_may_match_unnamed_head(space) &&
        !space_head_declares_type(space, head) &&
        space_type_atoms_type_no_expression_of(space, head);
}

static bool he_atom_uses_pattern_var(const Atom *atom, void *context) {
    const Atom *pattern = context;
    if (atom->kind != ATOM_VAR)
        return false;
    for (CettaExprIndex i = 1u; i < pattern->expr.len; i++)
        if (var_id_eq(pattern->expr.elems[i]->var_id, atom->var_id))
            return true;
    return false;
}

/* Whether every non-Empty, non-Error output of `value` is guaranteed to be a
 * non-variable expression with inert constructor head `head` and length `len`
 * (or a non-variable stuck control call that fails to match `head`). */
static bool he_value_has_inert_ctor_shape(Space *space, const Atom *value,
                                          SymbolId head, CettaExprLen len,
                                          uint32_t depth) {
    if (!value || value->kind != ATOM_EXPR || value->expr.len == 0u ||
        depth > 64u)
        return false;
    SymbolId vhead = atom_head_symbol_id(value);
    if (vhead == head && value->expr.len == len)
        return true;
    if (vhead == g_builtin_syms.match && value->expr.len == 4u)
        return he_value_has_inert_ctor_shape(space, value->expr.elems[3],
                                             head, len, depth + 1u);
    if ((vhead == g_builtin_syms.let || vhead == g_builtin_syms.chain) &&
        value->expr.len == 4u)
        return he_value_has_inert_ctor_shape(space, value->expr.elems[3],
                                             head, len, depth + 1u);
    if (vhead == g_builtin_syms.let_star && value->expr.len == 3u)
        return he_value_has_inert_ctor_shape(space, value->expr.elems[2],
                                             head, len, depth + 1u);
    if (vhead == g_builtin_syms.if_text &&
        (value->expr.len == 3u || value->expr.len == 4u))
        return he_value_has_inert_ctor_shape(space, value->expr.elems[2],
                                             head, len, depth + 1u) &&
            (value->expr.len == 3u ||
             he_value_has_inert_ctor_shape(space, value->expr.elems[3],
                                           head, len, depth + 1u));
    if (vhead == g_builtin_syms.case_text && value->expr.len == 3u &&
        value->expr.elems[2]->kind == ATOM_EXPR &&
        value->expr.elems[2]->expr.len > 0u) {
        const Atom *branches = value->expr.elems[2];
        for (CettaExprIndex i = 0u; i < branches->expr.len; i++) {
            const Atom *b = branches->expr.elems[i];
            if (b->kind != ATOM_EXPR || b->expr.len != 2u ||
                !he_value_has_inert_ctor_shape(space, b->expr.elems[1],
                                               head, len, depth + 1u))
                return false;
        }
        return true;
    }
    return false;
}

/* A flat linear constructor pattern `(c $v_1 ... $v_k)` with inert head `c`
 * and pairwise-distinct fresh variables disjoint from `value`, matched against
 * a value guaranteed to have root constructor `(c ...)`, only projects each
 * child into `$v_i`: it can never bind any variable inside `value`, leave any
 * pattern variable unbound, or invoke a nested Space matcher. */
static bool he_flat_linear_fresh_ctor_pattern(HeBindingOrder *order,
                                              const Atom *pattern,
                                              const Atom *value) {
    if (!pattern || pattern->kind != ATOM_EXPR || pattern->expr.len == 0u)
        return false;
    SymbolId head = atom_head_symbol_id(pattern);
    if (!he_inert_constructor_head(order->space, head))
        return false;
    for (CettaExprIndex i = 1u; i < pattern->expr.len; i++) {
        const Atom *arg = pattern->expr.elems[i];
        if (arg->kind != ATOM_VAR ||
            he_bound_contains(&order->bound, arg->var_id) ||
            he_bound_contains(&order->unbound_reads, arg->var_id))
            return false;
        for (CettaExprIndex j = 1u; j < i; j++)
            if (var_id_eq(pattern->expr.elems[j]->var_id, arg->var_id))
                return false;
    }
    if (pattern->expr.len > 1u &&
        atom_shared_any(value, he_atom_uses_pattern_var, atom_is_closed,
                        (void *)pattern))
        return false;
    return he_value_has_inert_ctor_shape(order->space, value, head,
                                         pattern->expr.len, 0u);
}

/* A value that may be open: a call, or a term with variables. */
static bool he_binding_order_may_be_open(const Atom *value) {
    return value && (value->kind == ATOM_EXPR || atom_has_vars(value));
}

/* The result of a call on inert row fields, observed only by literal
 * arms. A summary proves a property of each finite return. It neither
 * executes the call nor predicts how many answers will be delivered. */
typedef struct {
    SpaceTheoryReads reads;
    uint64_t authority;
    SymbolId head;
    CettaExprLen arity;
    HeReturnProvenance result;
} HeCaseSummary;

#define HE_CASE_SUMMARIES 256u

static bool he_case_row_key(Space *space, const Atom *pattern, const Atom *key) {
    SymbolId head = atom_head_symbol_id(key);
    if (head == SYMBOL_ID_NONE || space_equations_may_match_unnamed_head(space))
        return false;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_CASE_SUMMARY_ATTEMPT);
    /* Only the uniform value mode uses the shared entry. Other contexts
     * need their own substitution and are analyzed locally. */
    CettaExprLen arity = key->expr.len - 1u;
    bool uniform =
        !symbol_id_is_builtin_for(head, eval_current_language_id()) &&
        !is_grounded_op(head);
    for (CettaExprIndex i = 1u; uniform && i < key->expr.len; ++i) {
        Atom *arg = key->expr.elems[i];
        uniform = arg->kind == ATOM_VAR && !atom_is_he_evaluated(arg) &&
            he_atom_has_var_id(pattern, arg->var_id);
    }
    uint64_t authority = he_execution_authority_generation();
    HeCaseSummary *slot = NULL;
    if (authority && uniform) {
        HeCaseSummary *entries = he_admission_cache(
            &g_he_admission_caches.case_summaries,
            sizeof(*entries) * HE_CASE_SUMMARIES);
        slot = &entries[((uint64_t)head * 31u + arity) % HE_CASE_SUMMARIES];
        if (slot->authority == authority && slot->head == head &&
            slot->arity == arity && slot->reads.source.space == space) {
            if (space_theory_reads_current(&slot->reads, space)) {
                cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_QUERY_CLOSURE_REUSE);
                return slot->result == HE_RETURN_SCALAR;
            }
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_QUERY_CLOSURE_STALE);
        }
    }
    SpaceTheoryReads reads = {0};
    HeReturnAnalysis analysis = {.space = space, .reads = slot ? &reads : NULL};
    HeReturnEnvironment env = {0};
    HeReturnProvenance result = he_return_bind_atom(&env, pattern)
        ? he_return_body(&analysis, key, &env, 0u) : HE_RETURN_UNKNOWN;
    he_return_env_free(&env);
    he_return_analysis_free(&analysis);
    if (slot && result == HE_RETURN_SCALAR) {
        space_theory_reads_capture(&reads, space_view(space));
        *slot = (HeCaseSummary){.reads = reads, .authority = authority,
            .head = head, .arity = arity, .result = result};
    }
    bool rigid = result == HE_RETURN_SCALAR;
    cetta_runtime_stats_inc(rigid ? CETTA_RUNTIME_COUNTER_HE_CASE_SUMMARY_RIGID
                                 : CETTA_RUNTIME_COUNTER_HE_CASE_SUMMARY_UNKNOWN);
    return rigid;
}

/* Literal arms cannot bind in a scalar or in a stuck comparison. The
 * outer admission walk independently checks intrinsics, effects and the
 * actual rows before execution, including on a summary hit. */
static bool he_case_observes_truth(HeBindingOrder *order,
                                   const Atom *key, const Atom *arms) {
    if (key->kind != ATOM_EXPR || !key->expr.len)
        return false;
    for (CettaExprIndex i = 0u; i < arms->expr.len; ++i) {
        const Atom *arm = arms->expr.elems[i];
        if (arm->kind != ATOM_EXPR || arm->expr.len != 2u)
            return false;
        const Atom *test = arm->expr.elems[0];
        if (test->kind != ATOM_GROUNDED || test->ground.gkind != GV_BOOL)
            return false;
    }
    if (key->expr.len == 3u && he_execution_condition_head(atom_head_symbol_id(key)))
        return !he_binding_order_reads_unbound(order, key);
    if (!order->row_pattern || atom_is_he_evaluated(key))
        return false;
    HeExecutionAdmission *owner = order->admission;
    if (owner->case_count == owner->case_capacity) {
        size_t capacity = owner->case_capacity ? 2u * owner->case_capacity : 4u;
        if (capacity < owner->case_capacity || capacity > SIZE_MAX / sizeof(*owner->cases))
            return false;
        HeCaseDemand *grown = cetta_fallible_realloc(
            owner->cases, capacity * sizeof(*owner->cases));
        if (!grown) return false;
        owner->cases = grown;
        owner->case_capacity = capacity;
    }
    owner->cases[owner->case_count++] = (HeCaseDemand){order->row_pattern, key};
    return true;
}

static bool he_binding_order_pair(HeBindingOrder *order, const Atom *pattern,
                                  const Atom *value) {
    if (pattern && pattern->kind != ATOM_VAR &&
        he_binding_order_may_be_open(value)) {
        bool fields = he_literal_tuple_argument(order->space, value) ||
            he_literal_split(order->space, pattern, value) ||
            he_flat_linear_fresh_ctor_pattern(order, pattern, value);
        if (!fields)
            order->structured_binder = true;
    }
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
        const Atom *saved = order->row_pattern;
        ok = he_binding_order_walk(order, term->expr.elems[1]) &&
             he_binding_order_bind(order, term->expr.elems[2]);
        order->row_pattern = term->expr.elems[2];
        ok = ok && he_binding_order_walk(order, term->expr.elems[3]);
        order->row_pattern = saved;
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
        if (he_case_observes_truth(order, term->expr.elems[1], term->expr.elems[2])) {
            order->truth_case = true;
        } else if (he_binding_order_may_be_open(term->expr.elems[1])) {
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
            (is_grounded_op(head) || symbol_id_is_builtin_for(head, eval_current_language_id()) ||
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
static bool he_binding_order_holds(HeExecutionAdmission *admission,
                                   const Atom *head, const Atom *body) {
    if (!body || body->kind != ATOM_EXPR)
        return true;
    HeBindingOrder order = {.space = admission->space, .admission = admission};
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
    admission->structured_binder |= order.structured_binder;
    admission->truth_case |= order.truth_case;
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
static bool he_execution_node_computes(const Atom *term, void *space) {
    if (term->kind != ATOM_EXPR || term->expr.len == 0u)
        return false;
    const Atom *head = term->expr.elems[0];
    if (head->kind != ATOM_SYMBOL)
        return true;
    SymbolId id = atom_symbol_current_id(head);
    bool structural = id == g_builtin_syms.match || id == g_builtin_syms.comma ||
        he_execution_collection(id);
    return !structural && (eval_space_has_equations(space, id) ||
                           is_grounded_op(id) || symbol_id_is_builtin_for(id, eval_current_language_id()));
}

static bool he_execution_term_computes(Space *space, const Atom *term) {
    return atom_shared_any(term, he_execution_node_computes, NULL, space);
}

/* A call whose arguments read no equations: a refusal is its head's. */
static bool he_execution_plain_arguments(Atom *source) {
    for (CettaExprIndex index = 1u; index < source->expr.len; index++)
        if (source->expr.elems[index]->kind == ATOM_EXPR)
            return false;
    return true;
}

/* Whether a value that HE has marked as evaluated is an argument of CALL, or
 * of a call or a constructor among its arguments.  The facts of a node say
 * where a mark can be, so that no other part is looked at. */
static bool he_execution_holds_evaluated(const Atom *call, uint32_t depth) {
    for (CettaExprIndex index = 1u; index < call->expr.len; index++) {
        const Atom *argument = call->expr.elems[index];
        if (!atom_may_hold_he_mark(argument))
            continue;
        if (atom_is_he_evaluated(argument))
            return true;
        SymbolId head = atom_head_symbol_id(argument);
        if (head != SYMBOL_ID_NONE && !symbol_id_is_builtin(head) &&
            depth < 32u && he_execution_holds_evaluated(argument, depth + 1u))
            return true;
    }
    return false;
}

/* The checks that need no read window: the language, the switches, the
 * evaluation's context, and the source's head. */
static inline __attribute__((always_inline)) bool he_shared_execution_candidate(
    Space *space, Atom *source, Atom *type, int fuel, bool observe_boundaries) {
    /* This realization currently transports visible values, not the
     * experiment's raised-occurrence channel. Keep its canonical adapter. */
    if (eval_failure_values() || he_retained_execution_active()) return false;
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
        g_active_search_controller_auto || observe_boundaries ||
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
    bool structural = source_head == g_builtin_syms.match ||
        he_execution_collection(source_head);
    if (!structural && source_head != SYMBOL_ID_NONE &&
        (is_grounded_op(source_head) ||
         symbol_id_is_builtin_for(source_head, eval_current_language_id())))
        return false;
    /* A call that holds a value HE has evaluated already is refused by the
     * reading of its marks (he_return_body).  The value's mark says so
     * without a walk through the value, which the canonical route would
     * otherwise pay at each call of a loop that carries it. */
    if (!structural && he_execution_holds_evaluated(source, 0u))
        return false;
    /* Typed ordinary heads are refused by full admission before their
     * closure is visited. Do not first walk their argument/flow trees just
     * to rediscover that refusal. This is an uncached fallback selection;
     * the canonical call still observes the current declarations and body. */
    CettaExprLen source_arity = source && source->kind == ATOM_EXPR &&
            source->expr.len ? source->expr.len - 1u : 0u;
    if (!structural && he_execution_head_requires_canonical(space, source_head, source_arity,
            false, false,
            he_library_stream_aggregate(space, source) != SYMBOL_ID_NONE))
        return false;
    Atom *source_signature = he_dispatch_signature(space, source_head,
                                                   source_arity);
    if (source_signature && he_dispatch_host_mode(space, source,
            source_signature) != PETTA_MACHINE_HOST_STRICT_APPLICATION)
        return false;
    /* Such a root gains on the machine only when something in it computes;
     * a match that only builds data is the canonical frame's single query. */
    if (structural)
        return he_execution_term_computes(space, source);
    /* A closed data tuple computes only in its fields.  Each field that is a
     * call meets its own call boundary, where a closed realization is tried
     * before any program is synchronized.  A match and a collection are no
     * data: they compute themselves, judged above. */
    if (source_head != SYMBOL_ID_NONE && !atom_has_vars(source) &&
        !eval_space_has_equations(space, source_head))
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
    if (source_head != SYMBOL_ID_NONE &&
        !symbol_id_is_builtin_for(source_head, eval_current_language_id())) {
        const HeClosureDecision *known =
            he_closure_decision_find(space, source_head, open_root, false);
        if (known && !known->admitted)
            return false;
    }
    HeRowChecks live;
    if (he_live_entry(source, source_head)) {
        if (he_live_matches(space, source_head, source, plan))
            return true;
        live.count = 0;
        admission.live_checks = &live;
    }
    /* The walks below visit every part of the source, the values in it
     * included. A source that its own operands keep with the canonical owner
     * is not walked: a recursion that hands on a large value would walk it
     * at every call. */
    size_t steps = 0u;
    if (he_return_declines_source(space, source, 0u, &steps))
        return false;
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
        he_binding_order_holds(&admission, NULL, source) &&
        he_execution_source_admitted(&admission, source) &&
        !((admission.queries & HE_QUERY_LIVE) && admission.effects) &&
        !(admission.queries && admission.structured_binder) &&
        !admission.match_bindings_escape && !admission.collected_fresh;
    if (admission.queries && admission.structured_binder)
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_HE_QUERY_BINDER_DECLINE);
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
    /* The compiled head summaries cannot distinguish a declaration
     * with no symbol head from the tuple typing. Keep both derivations
     * with the ordinary evaluator. */
    admitted = admitted && space_type_rows_have_symbol_heads(space);
    HeReturnProvenance provenance = HE_RETURN_UNKNOWN;
    SymbolId too_large = SYMBOL_ID_NONE;
    if (admitted) {
        Atom *resolved = environment
            ? bindings_apply_if_vars(environment, arena, source) : source;
        HeReturnAnalysis analysis = {.space = space};
        HeReturnEnvironment scope = {0};
        provenance = he_return_body(&analysis, resolved, &scope, 0u);
        too_large = analysis.too_large;
        he_return_env_free(&scope);
        he_return_analysis_free(&analysis);
        admitted = provenance != HE_RETURN_UNKNOWN &&
            !((provenance & (HE_RETURN_COMPLETED | HE_RETURN_COLLECTED)) &&
              ((provenance & HE_RETURN_VARIABLE) ||
               active_profile_uses_rust_he_compat_semantics()));
    }
    /* An inadmissible operand cannot disqualify another call. For a
     * compound application, reuse a negative decision only if it arose
     * from an operation in the equation closure itself. */
    if (admitted) {
        for (size_t index = 0u; index < admission.head_count; index++)
            he_closure_decision_record(space, admission.heads[index],
                                       admission.open_root, false, true,
                                       &admission);
    } else if (!source_admitted && source_head != SYMBOL_ID_NONE &&
               !symbol_id_is_builtin_for(source_head, eval_current_language_id()) &&
               (admission.body_requires_canonical || he_execution_plain_arguments(source)) &&
               eval_space_has_equations(space, source_head)) {
        he_closure_decision_record(space, source_head, admission.open_root,
                                   false, false, &admission);
    } else if (too_large != SYMBOL_ID_NONE) {
        /* Every later call of this function would be read as far again. */
        he_closure_decision_record(space, too_large, admission.open_root,
                                   false, false, &admission);
    }
    he_admission_release(&admission);
    *plan = (HeSharedExecutionPlan){
        .effects = admission.effects,
        .native_resource_operations = admission.native_resource_operations,
        .native_contracts = admission.native_contracts,
        .rereads = he_raw_flow_rereads(&run_flow),
        .open_root = admission.open_root,
        .live_rows = (admission.queries & HE_QUERY_LIVE) != 0u,
        .typed_dispatch = admission.typed_dispatch,
        .result_provenance = provenance,
    };
    if (admitted && admission.live_checks)
        he_live_record(&admission, source_head, source, plan);
    return admitted;
}

/* Work objects have already captured their source and enter with no base
 * environment. Keep their established admission interface explicit. */
static bool he_shared_execution_admit(Space *space, Arena *arena,
    Atom *source, bool preserve_bindings, HeSharedExecutionPlan *plan) {
    return he_shared_execution_admit_environment(space, arena, source,
                                                preserve_bindings, NULL, plan) &&
        !plan->live_rows;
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

/* This entry can only forward existing data. The usual projection check
 * excludes calls, type declarations, open syntax and control forms. A
 * foreign call or a Transform in a field must also keep its evaluator. */
static bool he_direct_value_refused(const Atom *term, void *context) {
    if (term->kind == ATOM_SYMBOL && g_library_context->foreign_runtime &&
        cetta_foreign_is_callable_atom((Atom *)term))
        return true;
    if (term->kind == ATOM_EXPR && term->expr.len) {
        SymbolId head = atom_head_symbol_id(term);
        if (head == SYMBOL_ID_NONE || eval_transform_any_head(head, term->expr.len - 1u))
            return true;
    }
    return he_projection_refused(term, context);
}

static bool he_direct_value(Space *space, Atom *term) {
    if (!term || atom_has_vars(term) || atom_may_hold_he_mark(term) ||
        atom_has_registry_refs(term) || atom_has_thread_local_resource(term) ||
        atom_may_hold_he_return_marker(term) || atom_is_legacy_empty_or_error(term))
        return false;
    bool complete = false;
    return !atom_graph_any_checked(term, he_direct_value_refused, NULL, space,
                                    4096u, &complete) && complete;
}

static bool he_collect_direct_value(Atom *body, const Bindings *bindings, void *raw) {
    if (bindings_logically_empty(bindings))
        *(Atom **)raw = body;
    return false;
}

/* On a closed untyped call with inert arguments, dispatch reads the
 * written key. Check every possible answer before publishing any. A
 * collection can keep several completed values. Without a collector the
 * ordinary producer retains control of multiple returns and stopping. */
static Atom *he_rigid_value(Space *space, Arena *arena, Atom *call, int fuel,
                            bool collect) {
    if (!call || call->kind != ATOM_EXPR || !call->expr.len || atom_has_vars(call) ||
        atom_term_graph_built() || g_eval_payload_transactional)
        return NULL;
    enum { INLINE_RULES = 8 };
    CettaRuleDescriptor rules[INLINE_RULES];
    size_t count;
    if (!space_rule_few_candidates(space, call, eval_admitted_rule_forms(),
            rules, collect ? INLINE_RULES : 1u, &count))
        return NULL;
    Atom *name = call->expr.elems[0];
    SymbolId head = atom_symbol_current_id(name);
    if (active_profile_uses_rust_he_compat_semantics() ||
        prepared_pure_reference_enabled() ||
        !cetta_eval_episode_allows_unmetered(g_eval_completion_tracker, fuel) ||
        prime_need_receipt_observer_requested() ||
        active_search_table_mode() != CETTA_TABLE_MODE_NONE ||
        atom_is_he_evaluated(call) ||
        symbol_id_is_builtin_for(head, eval_current_language_id()) ||
        is_grounded_op(head) || registry_lookup_atom(name) ||
        (g_library_context->foreign_runtime && cetta_foreign_is_callable_atom(name)) ||
        eval_transform_any_head(head, call->expr.len - 1u) ||
        !eval_prepared_pure_head_admitted(NULL, space, head) ||
        !cetta_call_untyped(space, CETTA_LANGUAGE_HE, head, call->expr.len - 1u) ||
        !space_type_rows_have_symbol_heads(space) ||
        !space_type_atoms_type_no_expression_of(space, head))
        return NULL;
    for (CettaExprIndex i = 1u; i < call->expr.len; ++i)
        if (!he_direct_value(space, call->expr.elems[i]))
            return NULL;
    Atom *values[INLINE_RULES];
    CettaExprLen used = 0u;
    for (size_t i = 0u; i < count; ++i) {
        Atom *value = rules[i].body;
        if (atom_has_vars(rules[i].head)) {
            value = NULL;
            CettaCount matches = 0u;
            CettaTermMatchStatus status = query_rule_visit(&rules[i], call, arena,
                he_collect_direct_value, &value, &matches);
            if (status == CETTA_TERM_MATCH_MISMATCH && !matches)
                continue;
            if (status != CETTA_TERM_MATCH_OK || matches != 1u)
                return NULL;
        }
        if (!he_direct_value(space, value))
            return NULL;
        values[used++] = value;
    }
    /* A closed HE call with no matching rule returns stuck over its
     * evaluated arguments. The consumer sees one value in this case. */
    if (!used)
        values[used++] = call;
    for (CettaExprIndex i = 0u; i < used; ++i)
        values[i] = he_completed_value(arena, atom_deep_copy(arena, values[i]));
    return collect ? atom_expr(arena, values, used) : values[0];
}

static bool he_shared_execution_try(Space *space, Arena *arena, Atom *source,
    Atom *type, int fuel, const Bindings *environment, bool preserve_bindings,
    OutcomeSet *outcomes);
static inline __attribute__((always_inline)) bool he_shared_execution_try_kernel(
    Space *space, Arena *arena, Atom *source,
    Atom *type, int fuel, const Bindings *environment, bool preserve_bindings,
    OutcomeSet *outcomes, bool observe_boundaries) {
    if (!he_shared_execution_candidate(space, source, type, fuel,
                                        observe_boundaries))
        return false;
    /* The source qualification and the program observation form one read
     * window. A suspended program owner alone cannot establish currency.
     * Workers retain their canonical adapter until shared program mutation
     * and compiled episodes have a separately qualified concurrent contract. */
    CETTA_SCOPED_SPACE_DEFINITIONS(he_execution_observation, space);
    Atom *constant = NULL;
    SymbolId source_head = atom_head_symbol_id(source);
    if (source->expr.len == 2u && eval_is_reify_head(source_head)) {
        /* The tuple itself stays unmarked. Its members retain the marks
         * they would receive at the ordinary call boundary. */
        HeExecutionAdmission admission = {.space = space, .arena = arena};
        if (!atom_is_he_evaluated(source) &&
            space_type_atoms_type_no_expression_of(space, source_head) &&
            he_return_control_signature(&admission, source_head))
            constant = he_rigid_value(space, arena, source->expr.elems[1], fuel, true);
    } else {
        constant = he_rigid_value(space, arena, source, fuel, false);
    }
    if (constant) {
        Bindings empty;
        bindings_init(&empty);
        outcome_set_add_prefixed(arena, outcomes, constant, &empty,
            environment ? environment : &empty, preserve_bindings);
        return true;
    }
    HeSharedExecutionPlan plan;
    if (!he_shared_execution_admit_environment(space, arena, source, preserve_bindings,
                                               environment, &plan))
        return false;
    /* The machine performs a closure's effects itself. Where effects are
     * refused, the canonical owner refuses each at its call. */
    if (plan.effects && eval_speculative_active())
        return false;
    /* A call of a bounded run (see he_canonical_call) whose answers are taken
     * one at a time. The machine completes an effectful closure before it
     * delivers an answer, so it would perform the effects of the
     * alternatives the selection skips: the canonical owner runs it.
     * It also runs what would write into SPACE where guards are taken, as in
     * a waiting transform's turn: the read window above stays open to the end. */
    if (plan.effects && (CETTA_COORDINATION_ACTIVE() ||
                         (g_he_answer_bound.root && source == g_he_answer_bound.root)))
        return false;
    CettaCount result_start = outcomes->len;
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
        source && source->kind == ATOM_EXPR &&
        source_head != SYMBOL_ID_NONE && !symbol_id_is_builtin_for(source_head, eval_current_language_id())) {
        Bindings empty;
        bindings_init(&empty);
        const Bindings *outer = environment ? environment : &empty;
        PreparedPureProgramCache *cache = eval_execution_prepared_cache();
        CettaCallOutcome result;
        if (prepared_pure_closed_result_try(
                space, arena, source, fuel, false, false, cache,
                PREPARED_PURE_PROGRAM_OPTIONAL_VALUE, &result)) {
            if (result.kind == CETTA_CALL_VALUE)
                outcome_set_add_prefixed(arena, outcomes, result.term, &empty,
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

CETTA_PREPARED_ENTRY(bool, he_shared_execution_try,
    (Space *space, Arena *arena, Atom *source,
    Atom *type, int fuel, const Bindings *environment, bool preserve_bindings,
    OutcomeSet *outcomes),
    (space, arena, source, type, fuel, environment, preserve_bindings, outcomes))
