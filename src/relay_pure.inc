/* Revision-pinned pure execution for Relay closed calls and sequence loops.
 * Admits only deterministic, effect-free, closed data regions whose Relay
 * semantics coincide with the shared prepared-pure machine. Any unsupported
 * form, override, registry redirect, observable step, or
 * runtime decline leaves the calling branch untouched for the general VM. */
#include "prepared_pure_machine.h"
#include "prepared_pure_retry.h"
#include "generated/cetta_execution_contracts.generated.h"

enum {
    RELAY_PURE_CALL_SLOTS = 64u,
    RELAY_PURE_ITER_SLOTS = 32u,
    /* The depth from which on a walk asks what is left of the stack. */
    RELAY_PURE_ASKS_STACK = 64u,
    RELAY_PURE_MAX_PARAMS = 32u,
    RELAY_PURE_MAX_HEAD_SUBS = 8u,
    RELAY_PURE_PLAIN_ARITY = 8u,
    RELAY_PURE_CLOSED_NURSERY_BYTES = 512u * 1024u,
    RELAY_PURE_ITER_COMPACT_FLOOR = 4u * 1024u * 1024u,
};

typedef enum {
    RELAY_PURE_EMPTY = 0,
    RELAY_PURE_READY = 1,
    /* Whatever the operands hold. */
    RELAY_PURE_REFUSED = 2,
    /* The compiler refused the operands of the last try: others may do. */
    RELAY_PURE_RETRY = 3,
} RelayPureSlotState;

typedef struct {
    RelayPureSlotState state;
    SymbolId head;
    uint32_t arity;
    CettaPreparedRetry retry;
    CettaPreparedPureProgram *program;
    SymbolId *symbols;
    size_t symbol_len;
} RelayPureCallSlot;

typedef struct {
    RelayPureSlotState state;
    TmOpcode op;
    uint32_t param_count;
    VarId params[RELAY_PURE_MAX_PARAMS];
    uint32_t body_hash;
    Arena key_arena;
    bool key_arena_ready;
    Atom *body_key;
    CettaPreparedPureProgram *program;
    SymbolId *symbols;
    size_t symbol_len;
} RelayPureIterSlot;

/* The spaces that a run has asked, each once. */
typedef struct {
    Space **items;
    uint32_t len, cap;
    bool lost;
} RelayPureAsked;

struct RelayPureCache {
    /* The machine whose call is prepared or runs, for the questions in it. */
    TmMachine *machine;
    RelayPureAsked asked;
    RelayPureCallSlot calls[RELAY_PURE_CALL_SLOTS];
    uint32_t next_call_evict;
    RelayPureIterSlot iters[RELAY_PURE_ITER_SLOTS];
    uint32_t next_iter_evict;
};

static void relay_pure_call_slot_clear(RelayPureCallSlot *slot) {
    if (!slot) return;
    if (slot->program) cetta_prepared_pure_program_free(slot->program);
    free(slot->symbols);
    *slot = (RelayPureCallSlot){0};
}

static void relay_pure_iter_slot_clear(RelayPureIterSlot *slot) {
    if (!slot) return;
    if (slot->program) cetta_prepared_pure_program_free(slot->program);
    if (slot->key_arena_ready) arena_free(&slot->key_arena);
    free(slot->symbols);
    *slot = (RelayPureIterSlot){0};
}

void tm_relay_pure_drop(struct RelayPureCache *cache) {
    if (!cache) return;
    for (uint32_t i = 0u; i < RELAY_PURE_CALL_SLOTS; ++i)
        relay_pure_call_slot_clear(&cache->calls[i]);
    for (uint32_t i = 0u; i < RELAY_PURE_ITER_SLOTS; ++i)
        relay_pure_iter_slot_clear(&cache->iters[i]);
    free(cache->asked.items);
    free(cache);
}

bool cetta_relay_pure_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *ref = getenv("CETTA_PREPARED_PURE_REFERENCE");
        const char *flag = getenv("CETTA_RELAY_PURE");
        enabled = !(ref && strcmp(ref, "1") == 0) &&
                  !(flag && strcmp(flag, "0") == 0);
    }
    return enabled != 0;
}

static bool relay_pure_debug(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *flag = getenv("CETTA_RELAY_PURE_DEBUG");
        enabled = flag && strcmp(flag, "1") == 0;
    }
    return enabled != 0;
}

static CettaMatchDecisionSemanticIdentity relay_pure_match_semantics(
    const CettaLibraryContext *context) {
    return (CettaMatchDecisionSemanticIdentity){
        .language_id = (uint32_t)CETTA_LANGUAGE_RELAY,
        .profile_id = context && context->session.profile
            ? (uint32_t)context->session.profile->id : 0u,
        .match_policy_id = 1u,
        .demand_policy_id = 1u,
        .presentation_identity = 0u,
        .compiler_identity = cetta_match_decision_compiler_identity(),
    };
}

/* Built-in ABT/HOAS/contextual and control-marker symbol IDs cached once for
 * O(1) value/pattern/operand screening. */
typedef struct {
    const SymbolTable *table;
    uint64_t instance_id;
    SymbolId tags[14];
} RelayPureSyntaxTags;

static bool relay_pure_binder_entry_binds(const AbtSignatureEntry *entry) {
    if (!entry) return false;
    if (entry->kind != ABT_ENTRY_FIXED) return true;
    for (uint32_t j = 0u; j < entry->arity; ++j)
        if (entry->depths[j] != 0u) return true;
    return false;
}

static bool relay_pure_syntax_tag_id(const TmProgram *program, SymbolId id) {
    static _Thread_local RelayPureSyntaxTags cache = {0};
    uint64_t instance_id = symbol_table_instance_id(g_symbols);
    if (!instance_id || cache.table != g_symbols || cache.instance_id != instance_id) {
        const char *names[14] = {
            "Lam", "lam", "Pi", "Sigma", "ABTBind", "idx",
            "ctx", "Contextual", "Closure", "capture", "NativeHandle",
            "Empty", "Error", "NotReducible",
        };
        for (size_t i = 0u; i < 14u; ++i)
            cache.tags[i] = symbol_intern_cstr(g_symbols, names[i]);
        cache.table = g_symbols;
        cache.instance_id = instance_id;
    }
    for (size_t i = 0u; i < 14u; ++i)
        if (id == cache.tags[i]) return true;
    if (program) {
        for (size_t i = 0u; i < program->binders.len; ++i)
            if (program->binders.entries[i].head == id &&
                relay_pure_binder_entry_binds(&program->binders.entries[i]))
                return true;
    }
    return false;
}

static bool relay_pure_disallowed_value_node(const Atom *x, void *ctx) {
    if (x->kind == ATOM_GROUNDED) {
        if (x->ground.gkind == GV_INT &&
            !(x->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID))
            return false;
        return !relay_scalar(x) ||
            (x->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID) != 0u;
    }
    if (x->kind == ATOM_SYMBOL)
        return relay_pure_syntax_tag_id((const TmProgram *)ctx, atom_symbol_current_id(x));
    if (x->kind == ATOM_VAR) return true;
    if (x->kind == ATOM_EXPR) {
        if (x->structural_facts & (ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID |
                                   ATOM_STRUCTURAL_HAS_INTERNAL_TAG |
                                   ATOM_STRUCTURAL_HAS_OPEN_LIST |
                                   ATOM_STRUCTURAL_HAS_LIST_CARRIER |
                                   ATOM_STRUCTURAL_MAY_MENTION_BINDER |
                                   ATOM_STRUCTURAL_MAY_BE_CONTEXTUAL))
            return true;
    }
    return false;
}

static bool relay_pure_disallowed_pattern_node(const Atom *x, void *ctx) {
    if (x->kind == ATOM_VAR)
        return !cetta_frame_identity_is_none(x->var_id.epoch);
    return relay_pure_disallowed_value_node(x, ctx);
}

/* Closed pure values contain no variables, handles, spaces, captures, internal
 * carriers, open lists, ABT/binder syntax, contextual forms, or bare syntax
 * tags that pure cons-atom could assemble into them. Ordinary code-valued
 * expressions such as (+ 1 2) or (foo 3) remain inert data. */
static bool relay_pure_value_ok(const TmProgram *program, const Atom *atom) {
    if (!atom || atom_has_vars(atom) || atom_is_error((Atom *)atom)) return false;
    if (atom->flags & (ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                       ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE))
        return false;
    if (atom->structural_facts & (ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID |
                                  ATOM_STRUCTURAL_HAS_INTERNAL_TAG |
                                  ATOM_STRUCTURAL_HAS_OPEN_LIST |
                                  ATOM_STRUCTURAL_HAS_LIST_CARRIER |
                                  ATOM_STRUCTURAL_MAY_MENTION_BINDER |
                                  ATOM_STRUCTURAL_MAY_BE_CONTEXTUAL))
        return false;
    bool complete = false;
    return !atom_graph_any_checked(atom, relay_pure_disallowed_value_node, NULL,
                                   (void *)program, SIZE_MAX, &complete) && complete;
}

/* A call can also hand on a space, which its body asks, compares and hands on. */
static bool relay_pure_operands_ok(const TmProgram *program, const Atom *call) {
    if (!(call->flags & ATOM_FLAG_HAS_IDENTITY_GROUNDED)) return relay_pure_value_ok(program, call);
    for (CettaExprIndex i = 0u; i < call->expr.len; ++i) {
        const Atom *operand = call->expr.elems[i];
        if (!(operand->kind == ATOM_GROUNDED && operand->ground.gkind == GV_SPACE) &&
            !relay_pure_value_ok(program, operand)) return false;
    }
    return true;
}

static bool relay_pure_pattern_ok(const TmProgram *program, const Atom *pattern) {
    if (!pattern || atom_has_registry_refs(pattern)) return false;
    if (pattern->structural_facts & (ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID |
                                     ATOM_STRUCTURAL_HAS_INTERNAL_TAG |
                                     ATOM_STRUCTURAL_HAS_OPEN_LIST |
                                     ATOM_STRUCTURAL_HAS_LIST_CARRIER |
                                     ATOM_STRUCTURAL_MAY_MENTION_BINDER |
                                     ATOM_STRUCTURAL_MAY_BE_CONTEXTUAL))
        return false;
    bool complete = false;
    return !atom_graph_any_checked(pattern, relay_pure_disallowed_pattern_node, NULL,
                                   (void *)program, SIZE_MAX, &complete) && complete;
}

static bool relay_pure_opaque_value(const Atom *value) {
    if (!value) return true;
    if (value->kind == ATOM_GROUNDED) {
        return !relay_scalar(value) ||
            (value->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID) != 0u;
    }
    if (value->kind == ATOM_EXPR && value->expr.len > 0u) {
        const Atom *head = value->expr.elems[0];
        if (tm_named(head, "Closure") || tm_named(head, "Lam") ||
            tm_named(head, "NativeHandle") || tm_named(head, "capture"))
            return true;
    }
    return false;
}

/* Relay's `%` uses truncating remainder, matching grounded.c for non-PeTTa/HE. */
static bool relay_pure_register_view(
    SymbolId head, CettaExprLen arity,
    CettaGsltRegisterResultKind *result_kind,
    CettaGsltRegisterInstruction *instruction) {
    if (head == g_builtin_syms.op_mod && arity == 2u) {
        if (result_kind) *result_kind = CETTA_GSLT_REGISTER_RESULT_EXACT_INTEGER;
        if (instruction) *instruction = CETTA_GSLT_REGISTER_INSTRUCTION_INTEGER_REMAINDER;
        return true;
    }
    return false;
}

static bool relay_pure_symbol_reserved_syntax(const Atom *sym) {
    if (!sym || sym->kind != ATOM_SYMBOL) return true;
    const char *name = symbol_bytes(g_symbols, atom_symbol_current_id(sym));
    if (!name || !name[0]) return true;
    if (name[0] == '&' || name[0] == '?') return true;
    if (strncmp(name, "__cetta_", 8) == 0) return true;
    const char *colon = strchr(name, ':');
    if (colon && colon[1] != ':') return true;
    return false;
}

static bool relay_pure_whitelisted_op(SymbolId head, CettaExprLen arity) {
    if (cetta_predicate_domain(head, arity) != CETTA_PREDICATE_OTHER) return true;
    if (arity == 2u) {
        return head == g_builtin_syms.op_plus ||
               head == g_builtin_syms.op_minus ||
               head == g_builtin_syms.op_mul ||
               head == g_builtin_syms.op_div ||
               head == g_builtin_syms.op_mod ||
               head == g_builtin_syms.op_eq ||
               head == g_builtin_syms.cons_atom ||
               head == g_builtin_syms.index_atom ||
               head == g_builtin_syms.op_and ||
               head == g_builtin_syms.op_or ||
               head == g_builtin_syms.pow_math ||
               head == g_builtin_syms.log_math;
    }
    if (arity == 1u) {
        return head == g_builtin_syms.decons_atom ||
               head == g_builtin_syms.car_atom ||
               head == g_builtin_syms.cdr_atom ||
               head == g_builtin_syms.size_atom ||
               head == g_builtin_syms.abs_math ||
               head == g_builtin_syms.sqrt_math ||
               head == g_builtin_syms.trunc_math ||
               head == g_builtin_syms.ceil_math ||
               head == g_builtin_syms.floor_math ||
               head == g_builtin_syms.round_math ||
               head == g_builtin_syms.sin_math ||
               head == g_builtin_syms.cos_math ||
               head == g_builtin_syms.tan_math ||
               head == g_builtin_syms.asin_math ||
               head == g_builtin_syms.acos_math ||
               head == g_builtin_syms.atan_math ||
               head == g_builtin_syms.op_not ||
               head == g_builtin_syms.isnan_math ||
               head == g_builtin_syms.isinf_math;
    }
    return false;
}

static bool relay_pure_special_symbol(const Atom *sym) {
    if (sym && sym->kind == ATOM_SYMBOL && (atom_symbol_current_id(sym) == g_builtin_syms.space_len ||
        eval_ordered_space_operation(atom_symbol_current_id(sym), NULL) != ORDERED_SPACE_NONE)) return true;
    return tm_named(sym, "if") || tm_named(sym, "let") || tm_named(sym, "let*") ||
           tm_named(sym, "==") || tm_named(sym, "quote") || tm_named(sym, "hold") ||
           tm_named(sym, "copy_term") || tm_named(sym, "run") || tm_named(sym, "eval") ||
           tm_named(sym, "function") || tm_named(sym, "chain") || tm_named(sym, "case") ||
           tm_named(sym, "collapse") || tm_named(sym, "reify") || tm_named(sym, "reflect") ||
           tm_named(sym, "superpose") || tm_named(sym, "emit") || tm_named(sym, "serialize") ||
           tm_named(sym, "count") || tm_named(sym, "size") || tm_named(sym, "is-empty") ||
           tm_named(sym, "empty?") || tm_named(sym, "fold-space") || tm_named(sym, "delay") ||
           tm_named(sym, "force") || tm_named(sym, "amb") || tm_named(sym, "in") ||
           tm_named(sym, "new") || tm_named(sym, "empty") || tm_named(sym, "fail") ||
           tm_named(sym, "check") || tm_named(sym, "unify") || tm_named(sym, "get-type") ||
           tm_named(sym, "get-metatype") || tm_named(sym, "match") || tm_named(sym, "get-atoms") ||
           tm_named(sym, "transform") || tm_named(sym, "add-atom") || tm_named(sym, "remove-atom") ||
           tm_named(sym, "new-space") || tm_named(sym, "import!") || tm_named(sym, "import-as!") ||
           tm_named(sym, "include") || tm_named(sym, "bind!") || tm_named(sym, "map-atom") ||
           tm_named(sym, "filter-atom") || tm_named(sym, "foldl-atom") ||
           tm_named(sym, "fn") || tm_named(sym, "lam") || tm_named(sym, "Lam") ||
           tm_named(sym, "Closure") || tm_named(sym, "Pi") || tm_named(sym, "Sigma") ||
           tm_named(sym, "Ann") || tm_named(sym, "App") || tm_named(sym, "Ref") ||
           tm_named(sym, "CodeApp") || tm_named(sym, "Unquote") ||
           tm_named(sym, "J") || tm_named(sym, "IndG") || tm_named(sym, "Fst") ||
           tm_named(sym, "Snd") || tm_named(sym, "idx") || tm_named(sym, "ctx") ||
           tm_named(sym, "Contextual") || tm_named(sym, "ABTBind") || tm_named(sym, "capture") ||
           tm_named(sym, "NativeHandle") || tm_named(sym, "Error") || tm_named(sym, "Empty") ||
           tm_named(sym, "NotReducible") || tm_named(sym, "search") || tm_named(sym, "take") ||
           tm_named(sym, "preview") || tm_named(sym, "commit") || tm_named(sym, "propose");
}

/* A match, its first answer, or whether it has none. */
static bool relay_pure_question(const Atom *expression, CettaPreparedPureExpressionView *view) {
    return expression && expression->kind == ATOM_EXPR &&
           cetta_prepared_pure_question(
               expression,
               (CettaPreparedPureAskWords){
                   .once = atom_symbol_literal_id("work:once"),
                   .none = {atom_symbol_literal_id("is-empty"), atom_symbol_literal_id("empty?")}},
               view);
}

/* (empty) as Relay has it. A program can define the word again. */
static bool relay_pure_answers_nothing(const Atom *expression) {
    return expression && expression->kind == ATOM_EXPR && expression->expr.len == 1u &&
           expression->expr.elems[0]->kind == ATOM_SYMBOL &&
           atom_symbol_current_id(expression->expr.elems[0]) == g_builtin_syms.empty_form;
}

/* Whether a call of this word is an ordinary call, with whatever operands.
 * Every expression that is built asks it, so a yes is kept with the symbol. */
static bool relay_pure_plain_head(Atom *word) {
    SymbolId head = atom_symbol_current_id(word);
    if (symbol_flags(g_symbols, head) & CETTA_SYMBOL_FLAG_RELAY_PLAIN_HEAD) return true;
    if (relay_pure_symbol_reserved_syntax(word) || relay_pure_special_symbol(word) ||
        relay_syntax_word(head) || primitive(word) != SYMBOL_ID_NONE) return false;
    for (CettaExprLen arity = 0u; arity <= RELAY_PURE_PLAIN_ARITY; ++arity)
        if (relay_pure_whitelisted_op(head, arity) ||
            cetta_gslt_fold_control_program(head, arity, NULL, &g_builtin_syms) ||
            cetta_gslt_register_head_program(head, arity, NULL, NULL, &g_builtin_syms) ||
            cetta_gslt_prepared_intrinsic_program(head, arity, 0u, NULL, NULL, &g_builtin_syms))
            return false;
    symbol_table_add_flags(g_symbols, head, CETTA_SYMBOL_FLAG_RELAY_PLAIN_HEAD);
    return true;
}

static CettaPreparedPureExpressionViewState relay_pure_expression_view(
    Space *space, const Atom *expression, const CettaComputationPlan *computation,
    CettaPreparedPureExpressionView *view) {
    (void)space;
    (void)computation;
    if (!expression) return CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY;
    if (relay_pure_question(expression, view)) return CETTA_PREPARED_PURE_EXPRESSION_ASK;
    if (expression->kind == ATOM_SYMBOL) {
        if (tm_named(expression, "&self")) return CETTA_PREPARED_PURE_EXPRESSION_SELF;
        if (relay_pure_symbol_reserved_syntax(expression) ||
            relay_pure_syntax_tag_id(NULL, atom_symbol_current_id(expression)))
            return CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY;
        return CETTA_PREPARED_PURE_EXPRESSION_DEFAULT;
    }
    if (expression->kind != ATOM_EXPR || expression->expr.len == 0u)
        return CETTA_PREPARED_PURE_EXPRESSION_DEFAULT;
    Atom *head_atom = expression->expr.elems[0];
    if (!head_atom || head_atom->kind != ATOM_SYMBOL)
        return CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY;
    SymbolId head = atom_symbol_current_id(head_atom);
    CettaExprLen arity = expression->expr.len - 1u;
    if (arity <= RELAY_PURE_PLAIN_ARITY && relay_pure_plain_head(head_atom))
        return CETTA_PREPARED_PURE_EXPRESSION_DEFAULT;
    if (relay_pure_symbol_reserved_syntax(head_atom))
        return CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY;
    /* Exact admitted Relay control forms (never 2-arg if, never function/eval). */
    if ((head == g_builtin_syms.if_text && arity == 3u) ||
        (head == g_builtin_syms.let && arity == 3u) ||
        (head == g_builtin_syms.chain && arity == 3u) ||
        (head == g_builtin_syms.let_star && arity == 2u))
        return CETTA_PREPARED_PURE_EXPRESSION_DEFAULT;
    /* Exact admitted Relay register & intrinsic whitelist. */
    if (relay_pure_whitelisted_op(head, arity))
        return CETTA_PREPARED_PURE_EXPRESSION_DEFAULT;
    if (relay_pure_answers_nothing(expression))
        return CETTA_PREPARED_PURE_EXPRESSION_ZERO;
    if (head == g_builtin_syms.case_text && arity == 2u)
        return CETTA_PREPARED_PURE_EXPRESSION_SELECT;
    /* Any other Relay special form, control form, primitive, or generated
     * register/intrinsic head stays on the canonical VM. */
    if (relay_pure_special_symbol(head_atom) ||
        tm_expression_opcode(expression, true) != TM_CALL ||
        primitive(head_atom) != SYMBOL_ID_NONE ||
        relay_eliminator(head_atom, (uint32_t)(arity > UINT32_MAX ? UINT32_MAX : arity)) ||
        relay_judgment_head(head_atom, (uint32_t)(arity > UINT32_MAX ? UINT32_MAX : arity)) ||
        cetta_gslt_fold_control_program(head, arity, NULL, &g_builtin_syms) ||
        cetta_gslt_register_head_program(head, arity, NULL, NULL, &g_builtin_syms) ||
        cetta_gslt_prepared_intrinsic_program(head, arity, 0u, NULL, NULL, &g_builtin_syms))
        return CETTA_PREPARED_PURE_EXPRESSION_CANONICAL_ONLY;
    return CETTA_PREPARED_PURE_EXPRESSION_DEFAULT;
}

/* Bodies are read on the native stack, as deep as they are.  A walk stops where
 * the thread's stack ends, and the general machine evaluates the body. */
static bool relay_pure_walk_stops(uint32_t depth) {
    return depth > RELAY_PURE_ASKS_STACK &&
           (!eval_native_stack_low || eval_native_stack_low());
}

/* The names that are bound at a place, each one once. */
typedef struct {
    VarId *vars;
    uint32_t len, cap;
    CettaVarIndex index;
} RelayPureScope;

static bool relay_pure_scope_contains(const RelayPureScope *scope, VarId id) {
    return cetta_var_index_find_records(&scope->index, scope->vars, sizeof(*scope->vars),
                                        scope->len, id) != SIZE_MAX;
}

static bool relay_pure_scope_push(RelayPureScope *scope, VarId id) {
    if (relay_pure_scope_contains(scope, id)) return true;
    if (scope->len == scope->cap) {
        if (scope->cap > UINT32_MAX / 2u) return false;
        uint32_t cap = scope->cap ? scope->cap * 2u : 32u;
        VarId *grown = realloc(scope->vars, cap * sizeof(*grown));
        if (!grown) return false;
        scope->vars = grown;
        scope->cap = cap;
    }
    scope->vars[scope->len++] = id;
    return cetta_var_index_note_records(&scope->index, scope->vars, sizeof(*scope->vars),
                                        scope->len);
}

static void relay_pure_scope_free(RelayPureScope *scope) {
    free(scope->vars);
    cetta_var_index_free(&scope->index);
}

/* A let, or a chain, which is a let with its value first. The names it binds
 * may hide others: the compiler gives them places of their own. */
static bool relay_pure_let(const TmProgram *program, const TmCode *code) {
    return code->arity == 3u && code->head &&
           tm_named(code->head->source, code->binding == 2u ? "chain" : "let") &&
           code->local && code->schema && code->pattern &&
           relay_pure_pattern_ok(program, code->pattern);
}

static bool relay_pure_binder_exists(const TmProgram *program, SymbolId head) {
    for (size_t i = 0u; i < program->binders.len; ++i)
        if (program->binders.entries[i].head == head &&
            relay_pure_binder_entry_binds(&program->binders.entries[i]))
            return true;
    return false;
}

static bool relay_pure_head_has_override(const TmProgram *program, SymbolId head) {
    if (!program->overrides.length) return false;
    size_t begin, end;
    tm_equation_range(program, head, &begin, &end);
    for (size_t i = begin; i < end; ++i) {
        const TmEquation *eq = program->equations[program->by_head[i].ordinal];
        uint32_t found;
        if (eq->left && eq->left->kind == ATOM_EXPR && eq->left->expr.len >= 1u &&
            eq->left->expr.len - 1u < UINT32_MAX &&
            cetta_u64_index_find(&program->overrides,
                tm_call_key(head, (uint32_t)(eq->left->expr.len - 1u)), &found))
            return true;
    }
    return false;
}

/* Whether (empty) is the word of the language, and no equation is about it. */
static bool relay_pure_empty_is_plain(const TmProgram *program) {
    size_t begin, end;
    tm_equation_range(program, g_builtin_syms.empty_form, &begin, &end);
    return begin == end;
}

/* Walk compiled Relay TmCode to enforce lexical shadowing isolation, module
 * shared-word isolation, and strict pure-fragment admission. */
static bool relay_pure_code_ok(const TmProgram *program, const TmCode *code,
                               RelayPureScope *scope, uint32_t depth);

/* The names that a match takes from the atom that fits, and those that it
 * compares, are both known behind it. */
static bool relay_pure_scope_push_names(RelayPureScope *scope, const Atom *pattern) {
    if (pattern->kind == ATOM_VAR)
        return cetta_frame_identity_is_none(pattern->var_id.epoch) &&
               relay_pure_scope_push(scope, pattern->var_id);
    if (pattern->kind == ATOM_EXPR && atom_has_vars(pattern))
        for (CettaExprIndex i = 0u; i < pattern->expr.len; ++i)
            if (!relay_pure_scope_push_names(scope, pattern->expr.elems[i])) return false;
    return true;
}

static bool notation_head(const Atom *head);

/* A match that a question can stand for: one pattern with a word at its head, of
 * a space that a name or an operand gives.  The word means what the language
 * means by it, and no equation is about it. */
static bool relay_pure_match_ok(const TmProgram *program, const TmCode *code,
                                RelayPureScope *scope) {
    size_t begin, end;
    tm_equation_range(program, g_builtin_syms.match, &begin, &end);
    if (code->op != TM_MATCH || code->arity != 3u || begin != end || !code->head ||
        !tm_named(code->head->source, "match") || code->contextual || code->names_module ||
        relay_overridden(program, code, code->head->source))
        return false;
    const Atom *space = code->children[0]->source, *pattern = code->children[1]->source;
    const Atom *head = pattern && pattern->kind == ATOM_EXPR && pattern->expr.len > 0u
        ? pattern->expr.elems[0] : NULL;
    return space && (space->kind == ATOM_SYMBOL ||
                     (space->kind == ATOM_VAR && relay_pure_scope_contains(scope, space->var_id))) &&
           head && head->kind == ATOM_SYMBOL && !notation_head(head) &&
           !relay_pure_symbol_reserved_syntax(head) &&
           !relay_pure_syntax_tag_id(program, atom_symbol_current_id(head)) &&
           !tm_named(head, ",") && !tm_named(head, "|") &&
           relay_pure_pattern_ok(program, pattern) && relay_pure_scope_push_names(scope, pattern);
}

/* The body of a let, the last branch and the last arm go on in the same call,
 * and with the names bound so far: a long chain is not deep. */
static bool relay_pure_spine_ok(const TmProgram *program, const TmCode *code,
                                RelayPureScope *scope, uint32_t depth) {
again:
    if (!code) return false;
    if (code->contextual || code->names_module || code->authored) return false;
    switch (code->op) {
    case TM_DATA: {
        const Atom *src = code->source;
        if (!src) return false;
        if (src->kind == ATOM_VAR) {
            return cetta_frame_identity_is_none(src->var_id.epoch) &&
                   relay_pure_scope_contains(scope, src->var_id);
        }
        if (atom_is_list_form(src)) {
            return !atom_has_vars(src) && relay_pure_value_ok(program, src);
        }
        if (src->kind == ATOM_SYMBOL) {
            return tm_named(src, "&self") || (!relay_pure_symbol_reserved_syntax(src) &&
                   !relay_pure_syntax_tag_id(program, atom_symbol_current_id(src)));
        }
        return !atom_has_vars(src) && relay_pure_value_ok(program, src);
    }
    case TM_IF:
        if (code->arity == 3u && code->head && tm_named(code->head->source, "if") &&
               relay_pure_code_ok(program, code->children[0], scope, depth + 1u) &&
               relay_pure_code_ok(program, code->children[1], scope, depth + 1u)) {
            code = code->children[2];
            goto again;
        }
        return false;
    case TM_EQUAL:
        return code->arity == 2u && code->head && tm_named(code->head->source, "==") &&
               relay_pure_code_ok(program, code->children[0], scope, depth + 1u) &&
               relay_pure_code_ok(program, code->children[1], scope, depth + 1u);
    case TM_EMPTY: {
        /* Whether a match has no answer. */
        const TmCode *all = code->arity == 1u ? code->children[0] : NULL;
        size_t begin, end;
        tm_equation_range(program, g_builtin_syms.collapse, &begin, &end);
        if (begin != end || !code->head || !all || all->op != TM_COLLECT || all->arity != 1u ||
            !all->head || all->contextual || all->names_module || all->authored ||
            all->children[0]->op != TM_MATCH ||
            relay_overridden(program, code, code->head->source) ||
            relay_overridden(program, all, all->head->source)) return false;
        code = all->children[0];
        goto again;
    }
    case TM_FIRST:
        if (code->arity != 1u || !code->head || code->children[0]->op != TM_MATCH ||
            relay_overridden(program, code, code->head->source)) return false;
        code = code->children[0];
        goto again;
    case TM_MATCH:
        if (!relay_pure_match_ok(program, code, scope)) return false;
        code = code->children[2];
        goto again;
    case TM_LET: {
        if (!relay_pure_let(program, code) ||
            !relay_pure_code_ok(program, code->children[2u - code->binding], scope, depth + 1u))
            return false;
        uint32_t count = bindings_frame_schema_len(code->schema);
        for (uint32_t i = 0u; i < count; ++i) {
            VarId name = code->bound_names[i];
            if (!cetta_frame_identity_is_none(name.epoch) ||
                !relay_pure_scope_push(scope, name))
                return false;
        }
        code = code->children[2];
        goto again;
    }
    case TM_LET_STAR:
        if (code->arity != 2u || !code->head || !tm_named(code->head->source, "let*"))
            return false;
        code = code->clause_count ? code->clauses[0] : code->children[1];
        goto again;
    case TM_CASE: {
        /* Each arm is a let of its pattern over the key. The word Empty stands
         * for a key without an answer, and an arm can ask for it. */
        size_t begin, end;
        tm_equation_range(program, g_builtin_syms.case_text, &begin, &end);
        if (begin < end || code->arity != 2u || !code->head ||
            !tm_named(code->head->source, "case") ||
            !relay_pure_code_ok(program, code->children[0], scope, depth + 1u))
            return false;
        for (uint32_t i = 0u; i < code->clause_count; ++i) {
            const TmCode *arm = code->clauses[i];
            if (arm->op != TM_LET || arm->arity != 3u || arm->contextual ||
                arm->authored || !arm->local || !arm->schema || !arm->pattern ||
                !(atom_is_symbol_id(arm->pattern, g_builtin_syms.empty) ||
                  relay_pure_pattern_ok(program, arm->pattern)))
                return false;
            uint32_t saved = scope->len;
            bool ok = true;
            for (uint32_t j = 0u; ok && j < bindings_frame_schema_len(arm->schema); ++j)
                ok = cetta_frame_identity_is_none(arm->bound_names[j].epoch) &&
                     !relay_pure_scope_contains(scope, arm->bound_names[j]) &&
                     relay_pure_scope_push(scope, arm->bound_names[j]);
            if (ok && i + 1u == code->clause_count) {
                code = arm->children[2];
                goto again;
            }
            ok = ok && relay_pure_code_ok(program, arm->children[2], scope, depth + 1u);
            scope->len = saved;
            if (!ok) return false;
        }
        return true;
    }
    case TM_FAIL:
        /* (empty), where the program leaves the word as it is. */
        return code->head && relay_pure_answers_nothing(code->source) &&
               relay_pure_empty_is_plain(program);
    case TM_CALL: {
        if (!code->head) {
            const Atom *src = code->source;
            if (!src || src->kind != ATOM_SYMBOL) return false;
            if (tm_named(src, "&self")) return true;
            if (relay_pure_symbol_reserved_syntax(src) ||
                relay_pure_syntax_tag_id(program, atom_symbol_current_id(src)))
                return false;
            /* A bare symbol with a 0-ary equation evaluates as a call in Relay
             * whereas prepared_pure treats bare symbols as literals. */
            size_t begin, end;
            tm_equation_range(program, atom_symbol_current_id(src), &begin, &end);
            if (begin < end) return false;
            return true;
        }
        Atom *head_atom = code->head->source;
        if (!head_atom || head_atom->kind != ATOM_SYMBOL) return false;
        if (relay_overridden(program, code, head_atom)) return false;
        if (code->shared && primitive(head_atom) == SYMBOL_ID_NONE) {
            /* Inside a module, an unqualified word is inert data even if the
             * main program defines equations for it. */
            size_t begin, end;
            tm_equation_range(program, atom_symbol_current_id(head_atom), &begin, &end);
            if (begin < end) return false;
        }
        for (uint32_t i = 0u; i < code->arity; ++i)
            if (!relay_pure_code_ok(program, code->children[i], scope, depth + 1u))
                return false;
        return true;
    }
    default:
        return false;
    }
}

static bool relay_pure_code_ok(const TmProgram *program, const TmCode *code,
                               RelayPureScope *scope, uint32_t depth) {
    if (relay_pure_walk_stops(depth)) return false;
    const uint32_t saved = scope->len;
    bool ok = relay_pure_spine_ok(program, code, scope, depth);
    scope->len = saved;
    return ok;
}

static bool relay_pure_head_admitted(void *ctx, Space *space, SymbolId head) {
    const TmProgram *program = (const TmProgram *)ctx;
    if (!program || !space || head == SYMBOL_ID_NONE ||
        program->error || !relay_plain_theory(program))
        return false;
    Atom sym;
    atom_init_symbol(&sym, head);
    if (relay_pure_symbol_reserved_syntax(&sym) ||
        tm_declaration(program, &sym) ||
        relay_pure_binder_exists(program, head) ||
        relay_pure_head_has_override(program, head))
        return false;
    for (const TmStrategy *s = program->strategies; s; s = s->next)
        if (s->head == head) return false;
    size_t begin, end;
    tm_equation_range(program, head, &begin, &end);
    bool builtin_or_control =
        head == g_builtin_syms.if_text || head == g_builtin_syms.let ||
        head == g_builtin_syms.chain ||
        head == g_builtin_syms.let_star || head == g_builtin_syms.op_eq ||
        primitive(&sym) != SYMBOL_ID_NONE;
    if (builtin_or_control) {
        if (begin < end) return false;
        return true;
    }
    if (begin == end) {
        return !relay_pure_special_symbol(&sym) &&
               !space_equations_may_match_known_head(space, head);
    }
    if (relay_pure_special_symbol(&sym) || !relay_equation_head(&sym, 1u))
        return false;
    for (size_t i = begin; i < end; ++i) {
        const TmEquation *eq = program->equations[program->by_head[i].ordinal];
        if (!eq->local || eq->head != head || !eq->left ||
            eq->left->kind != ATOM_EXPR || eq->left->expr.len < 1u ||
            !relay_pure_pattern_ok(program, eq->left) ||
            !eq->schema || !eq->body)
            return false;
        /* An equation without an answer computes nothing. */
        if (relay_pure_empty_is_plain(program) && relay_pure_answers_nothing(eq->body->source))
            continue;
        /* What the right side takes from elsewhere has a value only where a match
         * in it gives one. */
        RelayPureScope scope = {0};
        bool ok = relay_pure_scope_push_names(&scope, eq->left) &&
                  relay_pure_code_ok(program, eq->body, &scope, 0u);
        relay_pure_scope_free(&scope);
        if (!ok) return false;
    }
    return true;
}

typedef struct {
    SymbolId *items;
    size_t len, cap;
    bool oom;
} RelayPureSymbolSet;

static void relay_pure_symbol_set_add(RelayPureSymbolSet *set, SymbolId id) {
    if (set->oom || id == SYMBOL_ID_NONE) return;
    for (size_t i = 0u; i < set->len; ++i)
        if (set->items[i] == id) return;
    if (set->len == set->cap) {
        size_t cap = set->cap ? set->cap * 2u : 16u;
        if (cap > SIZE_MAX / sizeof(SymbolId)) { set->oom = true; return; }
        SymbolId *grown = realloc(set->items, cap * sizeof(SymbolId));
        if (!grown) { set->oom = true; return; }
        set->items = grown;
        set->cap = cap;
    }
    set->items[set->len++] = id;
}

static bool relay_pure_collect_atom_symbols(RelayPureSymbolSet *set, const Atom *atom,
                                            uint32_t depth) {
    if (relay_pure_walk_stops(depth)) return false;
    /* The last element goes on here: a list of pairs is not deep.  The name of
     * the program's own space means that space whatever is registered. */
    while (atom && !set->oom) {
        if (atom->kind == ATOM_SYMBOL && !tm_named(atom, "&self"))
            relay_pure_symbol_set_add(set, atom_symbol_current_id(atom));
        if (atom->kind != ATOM_EXPR || atom->expr.len == 0u)
            return !set->oom;
        CettaExprIndex last = atom->expr.len - 1u;
        /* What the space of a match is, the match asks each time. */
        const bool match = last == 3u && atom->expr.elems[1]->kind == ATOM_SYMBOL &&
                           atom_is_symbol_id(atom->expr.elems[0], g_builtin_syms.match);
        for (CettaExprIndex i = 0u; i < last; ++i)
            if (!(match && i == 1u) &&
                !relay_pure_collect_atom_symbols(set, atom->expr.elems[i], depth + 1u))
                return false;
        atom = atom->expr.elems[last];
    }
    return false;
}

static bool relay_pure_collect_program_symbols(const TmProgram *program,
                                               const CettaPreparedPureProgram *compiled,
                                               const Atom *extra_expr,
                                               bool require_heads,
                                               SymbolId **out_symbols, size_t *out_len) {
    RelayPureSymbolSet set = {0};
    if (extra_expr && !relay_pure_collect_atom_symbols(&set, extra_expr, 0u)) {
        free(set.items);
        return false;
    }
    uint32_t head_count = 0u;
    const SymbolId *heads = cetta_prepared_pure_program_read_heads(compiled, &head_count);
    if (!heads || head_count == 0u) {
        if (require_heads) {
            free(set.items);
            return false;
        }
        /* Without a complete dependency list, allow only an expression that
         * references no head with equations in program. */
        for (size_t i = 0u; i < set.len; ++i) {
            size_t begin, end;
            tm_equation_range(program, set.items[i], &begin, &end);
            if (begin < end) {
                free(set.items);
                return false;
            }
        }
    }
    for (uint32_t i = 0u; i < head_count; ++i) {
        relay_pure_symbol_set_add(&set, heads[i]);
        size_t begin, end;
        tm_equation_range(program, heads[i], &begin, &end);
        for (size_t j = begin; j < end; ++j) {
            const TmEquation *eq = program->equations[program->by_head[j].ordinal];
            if (!relay_pure_collect_atom_symbols(&set, eq->left, 0u) ||
                !relay_pure_collect_atom_symbols(&set, eq->body->source, 0u)) {
                free(set.items);
                return false;
            }
        }
    }
    if (set.oom) {
        free(set.items);
        return false;
    }
    *out_symbols = set.items;
    *out_len = set.len;
    return true;
}

static bool relay_pure_registry_clear(Registry *registry, const SymbolId *symbols, size_t len) {
    if (!registry) return true;
    for (size_t i = 0u; i < len; ++i)
        if (registry_lookup_id(registry, symbols[i])) return false;
    return true;
}

/* A pure call with one answer is run to its end at once, where nobody gets a
 * turn before it is done. Depth first that is what happens anyway, inside a
 * collection or a choice, too: a branch runs to its end, and then the next one
 * starts. A suspended one gets its turn after all of them. When branches take
 * turns, it holds only if there is no other one.
 * Such a call reads the equations of the program and nothing else. A collection
 * keeps the version of all equations, so its answers are as current as after
 * single steps. A case counts its alternatives when they end or give a value,
 * and a first answer cuts the others when it is there. Where a visit may end
 * after a number of steps or dispatches, each is made. */
/* Live work that waits for a declaration goes on after an edit if the edit does
 * not concern the calls it has made, see observations_current. The machine here
 * knows only the names it has called, so it leaves such work to the other one. */
static bool relay_pure_machine_ok(TmMachine *m, TmBranch *b) {
    return cetta_relay_pure_enabled() && m && b && m->query.relay &&
           tm_can_run_closed_value(m, b, true);
}

/* The fast machine asks whether to stop after this many of its calls, or before.
 * Work that counts its steps has them from here. */
enum { RELAY_PURE_CALLS_PER_POLL = 256 };
static bool relay_pure_poll(void *episode) {
    (void)cetta_eval_episode_step(episode, RELAY_PURE_CALLS_PER_POLL);
    return eval_native_interrupted();
}

/* Live work knows the names whose equations it has used, and what each name that
 * it has read stood for: a call that has run here met no name with another
 * meaning (relay_pure_registry_clear). */
static void relay_pure_note_reads(TmMachine *m, TmBranch *b, const SymbolId *symbols, size_t len) {
    if (!m->live) return;
    for (size_t i = 0u; i < len; ++i) {
        size_t first, end;
        tm_equation_range(m->program, symbols[i], &first, &end);
        if (first != end) space_theory_reads_note(&b->seen->rules.fixed, symbols[i]);
        if (!remember_name(m, &b->seen->names, symbols[i], 0u))
            cetta_eval_completion_record(&m->episode.completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
    }
}

static struct RelayPureCache *relay_pure_cache(TmProgram *program) {
    if (!program->pure_cache)
        program->pure_cache = calloc(1, sizeof *program->pure_cache);
    return program->pure_cache;
}

/* Whether every atom of SPACE that a pattern of this head can meet is plain
 * data without a variable. */
static bool relay_space_plain_rows(Space *space, SymbolId head);

/* A question reads a space whose atoms with this head are plain data, by their
 * ids.  Work that keeps what it has read, to go on after an edit, reads with the
 * general machine, which notes the pattern of each read. */
static Space *relay_question_space(void *context, Space *space, Atom *named, SymbolId head) {
    (void)space;
    const TmProgram *program = context;
    struct RelayPureCache *cache = program->pure_cache;
    TmMachine *m = cache ? cache->machine : NULL;
    if (!m || m->program != program || m->transaction || m->retain_reads || m->live ||
        program->mixed.in_term_binders) return NULL;
    Space *found = knowledge_space(m, named);
    if (!found || !relay_space_plain_rows(found, head)) return NULL;
    RelayPureAsked *asked = &cache->asked;
    for (uint32_t i = asked->len; i > 0u; --i)
        if (asked->items[i - 1u] == found) return found;
    if (asked->len == asked->cap) {
        uint32_t cap = asked->cap ? asked->cap * 2u : 4u;
        Space **grown = cap > asked->cap ? realloc(asked->items, cap * sizeof *grown) : NULL;
        if (!grown) return NULL;
        asked->items = grown;
        asked->cap = cap;
    }
    asked->items[asked->len++] = found;
    return found;
}

static bool relay_question_value(void *context, Space *space, Atom *value) {
    (void)space;
    return relay_pure_value_ok(context, value);
}

static const CettaPreparedPureQuestions relay_questions = {
    .space = relay_question_space,
    .order = SPACE_MATCH_SCAN_NEWEST_FIRST,
    .value = relay_question_value,
};

/* A collection around the call depends on the spaces that the call has asked, as
 * on those that a match in it reads. */
static bool relay_pure_note_questions(TmMachine *m, TmBranch *b) {
    RelayPureAsked *asked = &m->program->pure_cache->asked;
    const TmCaptureSet none = {0};
    TmRead *reads = NULL;
    for (uint32_t i = 0u; i < asked->len; ++i)
        if (!prepare_read(m, b->collector, asked->items[i], space_read_token(asked->items[i]),
                          &none, NULL, &reads)) return false;
    publish_read(reads);
    return true;
}

static CettaPreparedPureSourceView relay_pure_source_view(const TmProgram *program) {
    CettaPreparedPureSourceView view = {0};
    view.context = (void *)program;
    view.result_policy = CETTA_CALL_RESULT_BY_VALUE;
    view.head_admitted = relay_pure_head_admitted;
    view.questions = &relay_questions;
    view.scoped_lets = true;
    return view;
}

/* Run a compiled call: its value, no answer, or an interruption. */
static bool relay_pure_execute(CettaPreparedPureProgram *program, Arena *scratch,
                               size_t nursery, TmMachine *machine,
                               CettaCallOutcome *outcome) {
    if (!cetta_prepared_pure_program_returns_optional(program))
        return cetta_prepared_pure_program_execute_closed_controlled(
            program, scratch, nursery, relay_pure_poll, &machine->episode, outcome);
    Atom *value = NULL;
    switch (cetta_prepared_pure_program_execute_closed_optional(
                program, scratch, nursery, relay_pure_poll, &machine->episode, &value)) {
    case CETTA_PREPARED_PURE_OPTIONAL_VALUE:
        *outcome = cetta_call_completed_value(value);
        return true;
    case CETTA_PREPARED_PURE_OPTIONAL_EMPTY:
        *outcome = cetta_call_failure();
        return true;
    case CETTA_PREPARED_PURE_OPTIONAL_INTERRUPTED:
        *outcome = cetta_call_interrupted();
        return true;
    default:
        return false;
    }
}

static bool relay_pure_apply(TmMachine *machine, TmBranch *branch, Atom *call, bool *handled) {
    *handled = false;
    if (!relay_pure_machine_ok(machine, branch)) return true;
    const TmCode *written = branch->code;
    if (!written || written->op != TM_CALL || written->authored || written->shared || !written->head)
        return true;
    if (!call || call->kind != ATOM_EXPR || call->expr.len < 1u || call->expr.len > 65u ||
        call->expr.elems[0]->kind != ATOM_SYMBOL)
        return true;
    TmProgram *program = machine->program;
    if (!program || program->error || !relay_plain_theory(program) ||
        !space_theory_token_matches_live_space(program->token, machine->space))
        return true;

    SymbolId head = atom_symbol_current_id(call->expr.elems[0]);
    uint32_t arity = (uint32_t)(call->expr.len - 1u);
    struct RelayPureCache *cache = relay_pure_cache(program);
    if (!cache) return !tm_capacity_failed();
    cache->machine = machine;
    cache->asked.len = 0u;

    RelayPureCallSlot *slot = NULL;
    for (uint32_t i = 0u; i < RELAY_PURE_CALL_SLOTS; ++i) {
        if (cache->calls[i].state != RELAY_PURE_EMPTY &&
            cache->calls[i].head == head && cache->calls[i].arity == arity) {
            slot = &cache->calls[i];
            break;
        }
    }
    /* Before the operands are looked at: that costs their size, at every step
     * of a recursion. */
    if (slot && (slot->state == RELAY_PURE_REFUSED ||
                 cetta_prepared_retry_skip(&slot->retry, 1u))) return true;
    if (!relay_pure_operands_ok(program, call)) return true;

    bool freshly_compiled = false;
    if (!slot || slot->state == RELAY_PURE_RETRY) {
        bool admitted = slot != NULL;
        for (uint32_t i = 0u; !slot && i < RELAY_PURE_CALL_SLOTS; ++i)
            if (cache->calls[i].state == RELAY_PURE_EMPTY) slot = &cache->calls[i];
        if (!slot) {
            slot = &cache->calls[cache->next_call_evict];
            cache->next_call_evict = (cache->next_call_evict + 1u) % RELAY_PURE_CALL_SLOTS;
            relay_pure_call_slot_clear(slot);
        }
        slot->head = head;
        slot->arity = arity;
        if (!admitted && !relay_pure_head_admitted(program, machine->space, head)) {
            slot->state = RELAY_PURE_REFUSED;
            return true;
        }
        CettaPreparedPureSourceView source_view = relay_pure_source_view(program);
        CettaPreparedPureCompileReport report = {0};
        CettaPreparedPureProgram *compiled = NULL;
        {
            CETTA_SCOPED_SPACE_OBSERVE(relay_pure_closed_compile, machine->space);
            compiled = cetta_prepared_pure_program_compile_closed_result(
                machine->space, call,
                CETTA_GSLT_PURE_CALL_EAGER,
                atom_bool,
                atom_expr,
                cetta_prepared_pure_constructs_expression_always,
                relay_pure_opaque_value,
                relay_pure_register_view,
                relay_pure_expression_view,
                NULL,
                &source_view,
                true,
                true,
                relay_pure_match_semantics(machine->context),
                &report);
        }
        SymbolId *symbols = NULL;
        size_t symbol_len = 0u;
        if (compiled && !relay_pure_collect_program_symbols(program, compiled,
                call->expr.elems[0], true, &symbols, &symbol_len)) {
            cetta_prepared_pure_program_free(compiled);
            compiled = NULL;
        }
        if (!compiled) {
            if (tm_capacity_failed()) return false;
            if (report.status == CETTA_PREPARED_PURE_COMPILE_STABLE_REFUSED) {
                slot->state = RELAY_PURE_REFUSED;
            } else if (space_theory_token_matches_live_space(report.source, machine->space)) {
                slot->state = RELAY_PURE_RETRY;
                cetta_prepared_retry_refused(&slot->retry, CETTA_PREPARED_RETRY_COMPILE, 0u);
            }
            return true;
        }
        slot->state = RELAY_PURE_READY;
        slot->program = compiled;
        slot->symbols = symbols;
        slot->symbol_len = symbol_len;
        freshly_compiled = true;
        if (relay_pure_debug()) {
            fprintf(stderr, "relay-pure: compiled closed %s/%u (%zu symbols)\n",
                    atom_name_cstr(call->expr.elems[0]), arity, symbol_len);
        }
    }

    if (!relay_pure_registry_clear(machine->registry, slot->symbols, slot->symbol_len)) {
        if (freshly_compiled)
            cetta_prepared_pure_program_clear_closed_entry_call(slot->program);
        return true;
    }
    if (!freshly_compiled) {
        if (!cetta_prepared_pure_program_is_current(slot->program) &&
            !cetta_prepared_pure_program_refresh(slot->program, machine->space))
            return true;
        if (!cetta_prepared_pure_program_rebind_closed_entry_call(slot->program, call))
            return true;
    }

    Arena scratch;
    if (!arena_try_init_detached(&scratch)) {
        cetta_prepared_pure_program_clear_closed_entry_call(slot->program);
        return false;
    }
    arena_set_hashcons(&scratch, NULL);
    size_t nursery = RELAY_PURE_CLOSED_NURSERY_BYTES;
    CettaCallOutcome outcome = {0};
    bool ok = relay_pure_execute(slot->program, &scratch, nursery, machine, &outcome);
    Atom *result = NULL;
    bool oom = false;
    if (ok && outcome.kind == CETTA_CALL_VALUE && outcome.term && !atom_is_error(outcome.term)) {
        result = atom_deep_copy(&machine->arena, outcome.term);
        if (!result) oom = true;
    }
    cetta_prepared_pure_program_release_closed_execution(slot->program);
    cetta_prepared_pure_program_clear_closed_entry_call(slot->program);
    arena_free(&scratch);

    if (oom) return false;
    if ((result || (ok && outcome.kind == CETTA_CALL_FAILURE)) &&
        !relay_pure_note_questions(machine, branch)) return false;
    if (result) {
        relay_pure_note_reads(machine, branch, slot->symbols, slot->symbol_len);
        slot->retry = (CettaPreparedRetry){0};
        branch->value = result;
        branch->code = NULL;
        *handled = true;
        if (relay_pure_debug()) {
            fprintf(stderr, "relay-pure: ran closed %s/%u\n",
                    atom_name_cstr(call->expr.elems[0]), arity);
        }
        return true;
    }
    if (ok && outcome.kind == CETTA_CALL_FAILURE) {
        /* The call has no answer: its alternative ends. */
        relay_pure_note_reads(machine, branch, slot->symbols, slot->symbol_len);
        *handled = true;
        return finish_branch(machine, branch, false);
    }
    if (ok && outcome.kind == CETTA_CALL_INTERRUPTED) {
        machine->episode.completion = tm_capacity_failed()
            ? CETTA_EVAL_INCOMPLETE_CAPACITY : CETTA_EVAL_INCOMPLETE_CANCELLED;
        *handled = true;
        return true;
    }
    if (tm_capacity_failed()) return false;
    /* The run declined, or its outcome is an error, which is the evaluator's
     * to give. */
    cetta_prepared_retry_refused(&slot->retry, CETTA_PREPARED_RETRY_EXECUTE,
                                 cetta_prepared_pure_program_run_worth(slot->program));
    return true;
}

/* ---- Sequence iteration (foldl-atom / map-atom / filter-atom) ----------- */

typedef struct {
    TmMachine *machine;
    TmBranch *branch;
    TmScope *outer_scope;
    Arena *scratch;
    VarId params[RELAY_PURE_MAX_PARAMS];
    Atom *param_vals[RELAY_PURE_MAX_PARAMS];
    uint32_t base_param_count;
    uint32_t param_count;
    VarId head_vars[RELAY_PURE_MAX_HEAD_SUBS];
    SymbolId head_syms[RELAY_PURE_MAX_HEAD_SUBS];
    uint32_t head_sub_count;
} RelayPureIterPrep;

static bool relay_pure_iter_has_param(const RelayPureIterPrep *prep, VarId id) {
    for (uint32_t i = 0u; i < prep->param_count; ++i)
        if (var_id_eq(prep->params[i], id)) return true;
    return false;
}

static bool relay_pure_iter_has_head_var(const RelayPureIterPrep *prep, VarId id,
                                         SymbolId *sym_out) {
    for (uint32_t i = 0u; i < prep->head_sub_count; ++i) {
        if (var_id_eq(prep->head_vars[i], id)) {
            if (sym_out) *sym_out = prep->head_syms[i];
            return true;
        }
    }
    return false;
}

static Atom *relay_pure_resolve_outer_var(RelayPureIterPrep *prep, Atom *var_atom) {
    Atom *mapped = scope_variable(prep->scratch, var_atom, prep->outer_scope);
    if (!mapped) return NULL;
    Atom *resolved = bindings_apply_graph(&prep->branch->bindings, prep->scratch, mapped);
    if (!resolved || atom_has_vars(resolved) ||
        !relay_pure_value_ok(prep->machine->program, resolved))
        return NULL;
    return resolved;
}

/* Validate an iteration body and classify free outer variables:
 * - operand variables become extra value-slot parameters (so code-valued
 *   captures stay inert data and share compiled code across values);
 * - call-head variables bound to plain non-special symbols specialize the
 *   call head (covering higher-order sum/map/filter wrappers cleanly). */
static bool relay_pure_scan_iterate_body(RelayPureIterPrep *prep, const TmCode *code,
                                         RelayPureScope *inner_lets, RelayPureScope *all_lets,
                                         uint32_t depth);

/* As relay_pure_spine_ok: the body of a let and the last branch go on here. */
static bool relay_pure_scan_iterate_spine(RelayPureIterPrep *prep, const TmCode *code,
                                          RelayPureScope *inner_lets, RelayPureScope *all_lets,
                                          uint32_t depth) {
again:
    if (!code) return false;
    if (code->contextual || code->names_module || code->authored) return false;
    const TmProgram *program = prep->machine->program;
    switch (code->op) {
    case TM_DATA: {
        Atom *src = code->source;
        if (!src) return false;
        if (src->kind == ATOM_VAR) {
            if (!cetta_frame_identity_is_none(src->var_id.epoch)) return false;
            if (relay_pure_scope_contains(inner_lets, src->var_id)) return true;
            if (relay_pure_iter_has_head_var(prep, src->var_id, NULL)) return false;
            if (relay_pure_iter_has_param(prep, src->var_id)) return true;
            if (prep->param_count >= RELAY_PURE_MAX_PARAMS) return false;
            Atom *val = relay_pure_resolve_outer_var(prep, src);
            if (!val) return false;
            prep->params[prep->param_count] = src->var_id;
            prep->param_vals[prep->param_count] = val;
            prep->param_count++;
            return true;
        }
        if (atom_is_list_form(src))
            return !atom_has_vars(src) && relay_pure_value_ok(program, src);
        if (src->kind == ATOM_SYMBOL) {
            return !relay_pure_symbol_reserved_syntax(src) &&
                   !relay_pure_syntax_tag_id(program, atom_symbol_current_id(src));
        }
        return !atom_has_vars(src) && relay_pure_value_ok(program, src);
    }
    case TM_IF:
        if (code->arity == 3u && code->head && tm_named(code->head->source, "if") &&
            relay_pure_scan_iterate_body(prep, code->children[0], inner_lets, all_lets, depth + 1u) &&
            relay_pure_scan_iterate_body(prep, code->children[1], inner_lets, all_lets, depth + 1u)) {
            code = code->children[2];
            goto again;
        }
        return false;
    case TM_EQUAL:
        return code->arity == 2u && code->head && tm_named(code->head->source, "==") &&
               relay_pure_scan_iterate_body(prep, code->children[0], inner_lets, all_lets, depth + 1u) &&
               relay_pure_scan_iterate_body(prep, code->children[1], inner_lets, all_lets, depth + 1u);
    case TM_LET: {
        if (!relay_pure_let(program, code) ||
            !relay_pure_scan_iterate_body(prep, code->children[2u - code->binding],
                                          inner_lets, all_lets, depth + 1u))
            return false;
        uint32_t count = bindings_frame_schema_len(code->schema);
        for (uint32_t i = 0u; i < count; ++i) {
            VarId name = code->bound_names[i];
            /* A name that stands for a function is replaced in the text. */
            if (!cetta_frame_identity_is_none(name.epoch) ||
                relay_pure_iter_has_head_var(prep, name, NULL) ||
                !relay_pure_scope_push(inner_lets, name) ||
                !relay_pure_scope_push(all_lets, name))
                return false;
        }
        code = code->children[2];
        goto again;
    }
    case TM_LET_STAR:
        if (code->arity != 2u || !code->head || !tm_named(code->head->source, "let*"))
            return false;
        code = code->clause_count ? code->clauses[0] : code->children[1];
        goto again;
    case TM_CALL: {
        if (!code->head) {
            Atom *src = code->source;
            if (!src || src->kind != ATOM_SYMBOL) return false;
            if (relay_pure_symbol_reserved_syntax(src) ||
                relay_pure_syntax_tag_id(program, atom_symbol_current_id(src)))
                return false;
            size_t begin, end;
            tm_equation_range(program, atom_symbol_current_id(src), &begin, &end);
            return begin == end;
        }
        Atom *head_atom = code->head->source;
        if (!head_atom) return false;
        if (head_atom->kind == ATOM_VAR) {
            if (!cetta_frame_identity_is_none(head_atom->var_id.epoch) ||
                relay_pure_scope_contains(inner_lets, head_atom->var_id) ||
                relay_pure_scope_contains(all_lets, head_atom->var_id) ||
                relay_pure_iter_has_param(prep, head_atom->var_id))
                return false;
            SymbolId sym_id = SYMBOL_ID_NONE;
            if (!relay_pure_iter_has_head_var(prep, head_atom->var_id, &sym_id)) {
                if (prep->head_sub_count >= RELAY_PURE_MAX_HEAD_SUBS) return false;
                Atom *val = relay_pure_resolve_outer_var(prep, head_atom);
                if (!val || val->kind != ATOM_SYMBOL) return false;
                if (prep->machine->registry &&
                    registry_lookup_id(prep->machine->registry, atom_symbol_current_id(val)))
                    return false;
                sym_id = atom_symbol_current_id(val);
                prep->head_vars[prep->head_sub_count] = head_atom->var_id;
                prep->head_syms[prep->head_sub_count] = sym_id;
                prep->head_sub_count++;
            }
            /* Never promote a runtime symbol value into a Relay special form
             * or syntax/binder tag (including let*, whose opcode depends on
             * operand shape). */
            Atom probe_head, dummy_arg, probe_call;
            atom_init_symbol(&probe_head, sym_id);
            atom_init_symbol(&dummy_arg, g_builtin_syms.empty);
            if (code->arity > 8u ||
                relay_pure_special_symbol(&probe_head) ||
                relay_pure_syntax_tag_id(program, sym_id))
                return false;
            Atom *probe_elems[9];
            probe_elems[0] = &probe_head;
            for (uint32_t i = 0u; i < code->arity; ++i) probe_elems[i + 1u] = &dummy_arg;
            atom_init_expr_view(&probe_call, probe_elems, code->arity + 1u);
            if (tm_expression_opcode(&probe_call, true) != TM_CALL ||
                relay_overridden(program, code, &probe_head))
                return false;
        } else if (head_atom->kind == ATOM_SYMBOL) {
            if (relay_overridden(program, code, head_atom)) return false;
            if (code->shared && primitive(head_atom) == SYMBOL_ID_NONE) {
                size_t begin, end;
                tm_equation_range(program, atom_symbol_current_id(head_atom), &begin, &end);
                if (begin < end) return false;
            }
        } else {
            return false;
        }
        for (uint32_t i = 0u; i < code->arity; ++i)
            if (!relay_pure_scan_iterate_body(prep, code->children[i], inner_lets, all_lets, depth + 1u))
                return false;
        return true;
    }
    default:
        return false;
    }
}

static bool relay_pure_scan_iterate_body(RelayPureIterPrep *prep, const TmCode *code,
                                         RelayPureScope *inner_lets, RelayPureScope *all_lets,
                                         uint32_t depth) {
    if (relay_pure_walk_stops(depth)) return false;
    const uint32_t saved = inner_lets->len;
    bool ok = relay_pure_scan_iterate_spine(prep, code, inner_lets, all_lets, depth);
    inner_lets->len = saved;
    return ok;
}

static Atom *relay_pure_rewrite_head_var(Arena *arena, Atom *var_atom, void *ctx) {
    const RelayPureIterPrep *prep = (const RelayPureIterPrep *)ctx;
    SymbolId sym_id;
    if (relay_pure_iter_has_head_var(prep, var_atom->var_id, &sym_id))
        return atom_symbol_id(arena, sym_id);
    return var_atom;
}

static bool relay_pure_iter_key_matches(const RelayPureIterSlot *slot, TmOpcode op,
                                        uint32_t param_count, const VarId *params,
                                        uint32_t body_hash, Atom *body_expr) {
    if (slot->state == RELAY_PURE_EMPTY || slot->op != op ||
        slot->param_count != param_count || slot->body_hash != body_hash ||
        !slot->body_key)
        return false;
    for (uint32_t i = 0u; i < param_count; ++i)
        if (!var_id_eq(slot->params[i], params[i])) return false;
    return atom_eq(slot->body_key, body_expr);
}

static bool relay_pure_iter_slot_set_key(RelayPureIterSlot *slot, TmOpcode op,
                                         uint32_t param_count, const VarId *params,
                                         uint32_t body_hash, Atom *body_expr) {
    if (!arena_try_init_detached(&slot->key_arena)) return false;
    arena_set_hashcons(&slot->key_arena, NULL);
    slot->key_arena_ready = true;
    Atom *owned = atom_deep_copy(&slot->key_arena, body_expr);
    if (!owned) {
        arena_free(&slot->key_arena);
        slot->key_arena_ready = false;
        return false;
    }
    slot->op = op;
    slot->param_count = param_count;
    if (param_count) memcpy(slot->params, params, param_count * sizeof(VarId));
    slot->body_hash = body_hash;
    slot->body_key = owned;
    return true;
}

/* The body of an iteration, compiled for any values of its parameters. PREP
 * has the written ones and gets the names that BODY_CODE takes from around it.
 * *OUT is NULL where the body belongs to the general machine. */
static bool relay_pure_body(TmMachine *machine, TmProgram *program, RelayPureIterPrep *prep,
                            TmOpcode op, const TmCode *body_code, RelayPureIterSlot **out) {
    *out = NULL;
    RelayPureScope inner_lets = {0};
    RelayPureScope all_lets = {0};
    bool scanned = relay_pure_scan_iterate_body(prep, body_code, &inner_lets, &all_lets, 0u);
    relay_pure_scope_free(&inner_lets);
    relay_pure_scope_free(&all_lets);
    if (!scanned) return !tm_capacity_failed();

    Atom *body_expr = body_code->source;
    if (prep->head_sub_count > 0u) {
        body_expr = cetta_atom_rewrite_vars(prep->scratch, body_expr,
            relay_pure_rewrite_head_var, prep, false);
        if (!body_expr) {
            return !tm_capacity_failed();
        }
    }
    uint32_t body_hash = atom_hash(body_expr);

    struct RelayPureCache *cache = relay_pure_cache(program);
    if (!cache) {
        return !tm_capacity_failed();
    }
    cache->machine = machine;
    cache->asked.len = 0u;

    RelayPureIterSlot *slot = NULL;
    for (uint32_t i = 0u; i < RELAY_PURE_ITER_SLOTS; ++i) {
        if (relay_pure_iter_key_matches(&cache->iters[i], op,
                prep->param_count, prep->params, body_hash, body_expr)) {
            slot = &cache->iters[i];
            break;
        }
    }
    if (slot && slot->state == RELAY_PURE_REFUSED) {
        return true;
    }

    bool freshly_compiled = false;
    if (!slot) {
        for (uint32_t i = 0u; i < RELAY_PURE_ITER_SLOTS; ++i) {
            if (cache->iters[i].state == RELAY_PURE_EMPTY) {
                slot = &cache->iters[i];
                break;
            }
        }
        if (!slot) {
            slot = &cache->iters[cache->next_iter_evict];
            cache->next_iter_evict = (cache->next_iter_evict + 1u) % RELAY_PURE_ITER_SLOTS;
            relay_pure_iter_slot_clear(slot);
        }
        /* The program has its constants and patterns in the body for as long as
         * it is kept, and the body can end with this call: compile the copy
         * that the slot owns. */
        if (!relay_pure_iter_slot_set_key(slot, op, prep->param_count,
                prep->params, body_hash, body_expr)) {
            return !tm_capacity_failed();
        }
        CettaPreparedPureSourceView source_view = relay_pure_source_view(program);
        CettaPreparedPureProgram *compiled = NULL;
        {
            CETTA_SCOPED_SPACE_OBSERVE(relay_pure_iter_compile, machine->space);
            compiled = cetta_prepared_pure_program_compile_parameters(
                machine->space, slot->body_key,
                prep->params, prep->param_count,
                CETTA_GSLT_PURE_CALL_EAGER,
                atom_bool,
                atom_expr,
                cetta_prepared_pure_constructs_expression_always,
                relay_pure_opaque_value,
                relay_pure_register_view,
                relay_pure_expression_view,
                NULL,
                &source_view,
                true,
                relay_pure_match_semantics(machine->context));
        }
        if (!compiled) {
            bool capacity = tm_capacity_failed();
            if (capacity) relay_pure_iter_slot_clear(slot);
            else slot->state = RELAY_PURE_REFUSED;
            return !capacity;
        }
        SymbolId *symbols = NULL;
        size_t symbol_len = 0u;
        if (!relay_pure_collect_program_symbols(program, compiled, slot->body_key,
                false, &symbols, &symbol_len)) {
            cetta_prepared_pure_program_free(compiled);
            relay_pure_iter_slot_clear(slot);
            return !tm_capacity_failed();
        }
        slot->state = RELAY_PURE_READY;
        slot->program = compiled;
        slot->symbols = symbols;
        slot->symbol_len = symbol_len;
        freshly_compiled = true;
        if (relay_pure_debug()) {
            fprintf(stderr, "relay-pure: compiled iterate op=%d params=%u head_subs=%u\n",
                    (int)op, prep->param_count, prep->head_sub_count);
        }
    }

    if (!relay_pure_registry_clear(machine->registry, slot->symbols, slot->symbol_len)) {
        return true;
    }
    if (!freshly_compiled &&
        !cetta_prepared_pure_program_is_current(slot->program) &&
        !cetta_prepared_pure_program_refresh(slot->program, machine->space)) {
        return true;
    }
    *out = slot;
    return true;
}

static bool relay_pure_iterate(TmMachine *machine, TmBranch *branch, TmContinuation *frame,
                               Atom *sequence, Atom *const *items, CettaExprLen length,
                               bool *handled) {
    *handled = false;
    if (!relay_pure_machine_ok(machine, branch) || !frame || !length) return true;
    TmCode *code = frame->code;
    if (!code || code->authored || code->contextual || !code->local) return true;
    if (!refresh_program(machine)) return false;
    if (machine->error) { *handled = true; return true; }
    TmProgram *program = machine->program;
    if (!program || program->error || !relay_plain_theory(program) ||
        !space_theory_token_matches_live_space(program->token, machine->space))
        return true;

    bool is_fold = code->op == TM_FOLDL;
    bool is_map = code->op == TM_MAP;
    bool is_filter = code->op == TM_FILTER;
    if (!(is_fold && code->arity == 5u) && !((is_map || is_filter) && code->arity == 3u))
        return true;

    RelayPureIterPrep prep = {
        .machine = machine,
        .branch = branch,
        .outer_scope = frame->scope,
    };
    if (is_fold) {
        Atom *acc_var = code->children[2]->source;
        Atom *item_var = code->children[3]->source;
        if (!acc_var || !item_var || acc_var->kind != ATOM_VAR || item_var->kind != ATOM_VAR ||
            !cetta_frame_identity_is_none(acc_var->var_id.epoch) ||
            !cetta_frame_identity_is_none(item_var->var_id.epoch) ||
            var_id_eq(acc_var->var_id, item_var->var_id))
            return true;
        if (!relay_pure_value_ok(program, branch->value)) return true;
        prep.params[0] = acc_var->var_id;
        prep.params[1] = item_var->var_id;
        prep.base_param_count = 2u;
        prep.param_count = 2u;
    } else {
        Atom *item_var = code->children[1]->source;
        if (!item_var || item_var->kind != ATOM_VAR ||
            !cetta_frame_identity_is_none(item_var->var_id.epoch))
            return true;
        prep.params[0] = item_var->var_id;
        prep.base_param_count = 1u;
        prep.param_count = 1u;
    }
    if (!relay_pure_value_ok(program, sequence)) return true;

    Arena prep_arena;
    if (!arena_try_init_detached(&prep_arena)) return false;
    arena_set_hashcons(&prep_arena, NULL);
    prep.scratch = &prep_arena;

    RelayPureIterSlot *slot;
    if (!relay_pure_body(machine, program, &prep, code->op, code->children[code->arity - 1u], &slot) ||
        !slot) {
        arena_free(&prep_arena);
        return !tm_capacity_failed();
    }

    Arena work_arena[2];
    if (!arena_try_init_detached(&work_arena[0])) {
        arena_free(&prep_arena);
        return false;
    }
    if (!arena_try_init_detached(&work_arena[1])) {
        arena_free(&work_arena[0]);
        arena_free(&prep_arena);
        return false;
    }
    arena_set_hashcons(&work_arena[0], NULL);
    arena_set_hashcons(&work_arena[1], NULL);
    ArenaMark work_origin[2] = {
        arena_mark(&work_arena[0]),
        arena_mark(&work_arena[1]),
    };
    unsigned active = 0u;
    size_t compact_threshold = RELAY_PURE_ITER_COMPACT_FLOOR;

    Atom *args[RELAY_PURE_MAX_PARAMS];
    for (uint32_t j = prep.base_param_count; j < prep.param_count; ++j)
        args[j] = prep.param_vals[j];

    bool succeeded = true;
    bool interrupted = false;
    bool oom = false;

    if (is_fold) {
        Atom *acc = branch->value;
        for (CettaExprIndex i = 0u; i < length; ++i) {
            args[0] = acc;
            args[1] = items[i];
            CettaCallOutcome outcome = {0};
            bool ok = cetta_prepared_pure_program_execute_arguments(
                slot->program, &work_arena[active], args, prep.param_count,
                relay_pure_poll, &machine->episode, &outcome, NULL);
            if (!ok || outcome.kind != CETTA_CALL_VALUE || !outcome.term ||
                atom_is_error(outcome.term)) {
                succeeded = false;
                if (ok && outcome.kind == CETTA_CALL_INTERRUPTED) interrupted = true;
                break;
            }
            acc = outcome.term;
            /* Geometric compaction keeps scalar folds in O(1) space while
             * keeping list-prepending folds strictly O(N) via front slack. */
            size_t used = work_arena[active].live_bytes + work_arena[active].external_bytes;
            if (used >= compact_threshold) {
                unsigned next = 1u - active;
                arena_reset(&work_arena[next], work_origin[next]);
                Atom *moved = atom_deep_copy(&work_arena[next], acc);
                if (!moved) { succeeded = false; oom = true; break; }
                arena_reset(&work_arena[active], work_origin[active]);
                active = next;
                acc = moved;
                size_t survived = work_arena[active].live_bytes + work_arena[active].external_bytes;
                if (survived >= compact_threshold / 2u &&
                    compact_threshold <= SIZE_MAX / 2u)
                    compact_threshold *= 2u;
            }
        }
        if (succeeded) {
            Atom *final_acc = atom_deep_copy(&machine->arena, acc);
            if (!final_acc) {
                oom = true;
                succeeded = false;
            } else {
                branch->value = final_acc;
                *handled = true;
            }
        }
    } else {
        if (!cetta_expr_len_mul_fits_size(length, sizeof(Atom *))) {
            succeeded = false;
            oom = true;
        } else {
            Atom **results = malloc((size_t)length * sizeof(Atom *));
            if (!results) {
                succeeded = false;
                oom = true;
            } else {
                CettaExprLen kept = 0u;
                CettaExprLen flushed = 0u;
                for (CettaExprIndex i = 0u; i < length; ++i) {
                    args[0] = items[i];
                    CettaCallOutcome outcome = {0};
                    bool ok = cetta_prepared_pure_program_execute_arguments(
                        slot->program, &work_arena[0], args, prep.param_count,
                        relay_pure_poll, &machine->episode, &outcome, NULL);
                    if (!ok || outcome.kind != CETTA_CALL_VALUE || !outcome.term ||
                        atom_is_error(outcome.term) || outcome.term->kind == ATOM_VAR) {
                        succeeded = false;
                        if (ok && outcome.kind == CETTA_CALL_INTERRUPTED) interrupted = true;
                        break;
                    }
                    if (is_map) {
                        results[kept++] = outcome.term;
                        size_t used = work_arena[0].live_bytes + work_arena[0].external_bytes;
                        if (used >= RELAY_PURE_ITER_COMPACT_FLOOR) {
                            AtomDeepCopySession *flush = atom_deep_copy_session_new(&work_arena[1]);
                            if (!flush) { succeeded = false; oom = true; break; }
                            for (CettaExprLen k = flushed; k < kept; ++k) {
                                results[k] = atom_deep_copy_session_copy(flush, results[k]);
                                if (!results[k]) { succeeded = false; oom = true; break; }
                            }
                            atom_deep_copy_session_free(flush);
                            if (!succeeded) break;
                            arena_reset(&work_arena[0], work_origin[0]);
                            flushed = kept;
                        }
                    } else {
                        Atom *val = outcome.term;
                        bool include = tm_named(val, "True") ||
                            (val->kind == ATOM_GROUNDED &&
                             val->ground.gkind == GV_BOOL && val->ground.bval);
                        if (include) results[kept++] = items[i];
                        arena_reset(&work_arena[0], work_origin[0]);
                    }
                }
                if (succeeded) {
                    Atom **copied = NULL;
                    if (is_map && kept > 0u) {
                        copied = work(machine, (size_t)kept * sizeof(Atom *));
                        AtomDeepCopySession *session = copied
                            ? atom_deep_copy_session_new(&machine->arena) : NULL;
                        if (!copied || !session) {
                            atom_deep_copy_session_free(session);
                            succeeded = false;
                            oom = true;
                        } else {
                            for (CettaExprLen i = 0u; i < kept; ++i) {
                                copied[i] = atom_deep_copy_session_copy(session, results[i]);
                                if (!copied[i]) {
                                    succeeded = false;
                                    oom = true;
                                    break;
                                }
                            }
                            atom_deep_copy_session_free(session);
                        }
                    }
                    if (succeeded) {
                        Atom *built = atom_sequence_like(&machine->arena, sequence,
                            is_map ? copied : results, kept);
                        if (!built) {
                            succeeded = false;
                            oom = true;
                        } else {
                            branch->value = built;
                            *handled = true;
                        }
                    }
                }
                free(results);
            }
        }
    }

    arena_free(&work_arena[1]);
    arena_free(&work_arena[0]);
    arena_free(&prep_arena);

    if (*handled) {
        (void)cetta_eval_episode_step(&machine->episode, length);
        relay_pure_note_reads(machine, branch, slot->symbols, slot->symbol_len);
        oom = oom || !relay_pure_note_questions(machine, branch);
    }
    if (oom) return false;
    if (interrupted) {
        machine->episode.completion = tm_capacity_failed()
            ? CETTA_EVAL_INCOMPLETE_CAPACITY : CETTA_EVAL_INCOMPLETE_CANCELLED;
        *handled = true;
        return true;
    }
    return !tm_capacity_failed();
}
